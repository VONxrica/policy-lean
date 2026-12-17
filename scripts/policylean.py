#!/usr/bin/env python3
"""PolicyLean command line. Needs Python 3.9+ and Lean; no Python packages.

  init     copy policy documents into a work directory and number their segments
  validate check policy.json against the sources, without running Lean
  check    generate Lean, prove, audit, and write report.md, details.md, report.json
  recheck  regenerate everything in a finished work directory and compare
"""

import argparse
import hashlib
import json
import os
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from policylean_lib import SCHEMA, InputError, engine, ir, lean, report, review, text  # noqa: E402
from policylean_lib.solve import Model  # noqa: E402

EXIT = {"VERIFIED": 0, "CONTRADICTION": 10, "AMBIGUOUS": 11, "UNVERIFIED": 12}
BAD_INPUT, MISMATCH = 2, 3
OUTPUTS = ("Policy.lean", "lean.log", "report.json", "report.md", "details.md")
QUESTIONS = 20  # shown by validate without --all
MAX_REPORT = 100_000_000


def write(path, content):
    """Replace `path` as a whole; a link there is replaced, not followed."""
    handle, temporary = tempfile.mkstemp(dir=os.path.dirname(path) or ".")
    with os.fdopen(handle, "w", encoding="utf-8", newline="\n") as stream:
        stream.write(content)
    os.chmod(temporary, 0o644)
    os.replace(temporary, path)


def dump(value):
    return json.dumps(value, ensure_ascii=False, indent=2) + "\n"


def init(args):
    if os.path.exists(os.path.join(args.out, "policy.json")):
        raise InputError("%s already contains policy.json" % args.out)
    documents, segments, contents = [], [], {}
    for spec in args.doc:
        doc_id, _, path = spec.partition("=")
        if not ir.DOC_ID.match(doc_id) or not path:
            raise InputError("--doc expects ID=path with an id of 2-6 capital letters, "
                             "for example PP=privacy.md")
        if doc_id in contents:
            raise InputError("document id %s is used twice" % doc_id)
        try:
            with open(path, "rb") as handle:
                data = handle.read(ir.MAX_BYTES + 1)
            decoded = data.decode("utf-8")
        except (OSError, UnicodeDecodeError) as error:
            raise InputError("cannot read %s as UTF-8 text: %s" % (path, error))
        if len(data) > ir.MAX_BYTES:
            raise InputError("%s is too large" % path)
        contents[doc_id] = data
        documents.append({"id": doc_id, "title": os.path.basename(path),
                          "file": "sources/%s.txt" % doc_id,
                          "sha256": hashlib.sha256(data).hexdigest()})
        segments += text.segment(doc_id, decoded)
    os.makedirs(os.path.join(args.out, "sources"), exist_ok=True)
    for doc_id, data in contents.items():
        write(os.path.join(args.out, "sources", doc_id + ".txt"), data.decode("utf-8"))
    write(os.path.join(args.out, "segments.json"), dump(segments))
    write(os.path.join(args.out, "policy.json"), dump({
        "schema": SCHEMA, "documents": documents, "assumptions": {}, "actors": {}, "actions": {},
        "data": {}, "purposes": {}, "recipients": {}, "conditions": {}, "events": {},
        "facts": [], "rules": [], "set_aside": [], "observations": []}))
    print("%d segments written to %s" % (len(segments), os.path.join(args.out, "segments.json")))
    return 0


def validate(args):
    policy = ir.load(os.path.join(args.dir, "policy.json"))
    print("policy.json is well formed: %d rules" % len(policy.rules))
    rows = engine.coverage(policy)
    for row in rows:
        if row["status"] == "omitted":
            show("%s is not accounted for: %s" % (row["segment"], row["text"]))
        for rest in row["missing"]:
            show("%s, not covered: %s" % (row["segment"], rest))
    complete = sum(r["status"] not in ("omitted", "partial") for r in rows)
    show("%d of %d segments accounted for" % (complete, len(rows)))
    print("\nAssumptions and facts")
    for name, meaning in policy.assumptions.items():
        show("%s  %s" % (name, meaning))
    for fact in policy.facts:
        show("%s  only situations with %s are considered — %s" % (
            fact["id"], readable(report.cond_text(policy, fact["cond"])),
            readable(report.basis_text(fact["basis"]))))
    if not policy.assumptions and not policy.facts:
        show("none")
    print("\nVocabulary")
    for _, key in ir.DIMENSIONS:
        nodes = policy.taxonomies[key]["nodes"]
        for node in nodes.values():
            if node["is_a"]:
                show("%s: “%s” is a kind of “%s” — %s" % (
                    key, node["label"], nodes[node["is_a"]]["label"],
                    readable(report.basis_text(node["basis"]))))
            if node["exhaustive"]:
                show("%s: “%s” has no other members — %s" % (
                    key, node["label"], readable(report.basis_text(node["exhaustive"]))))
    for dimension, names in review.unrelated(policy):
        show("%s treated as unrelated: %s" % (dimension, "; ".join("“%s”" % n for n in names)))
    model = Model(policy)
    found = review.leads(policy, [model] + [v for v, _, _ in engine.variants(policy)],
                         review.near_misses(policy, model))
    shown = found if args.all else found[:QUESTIONS]
    print("\nQuestions to settle: these names are treated as unrelated, so the rules will not be "
          "compared.\nLikeliest to matter first. Connect two names only if the text does.")
    for line in report.lead_lines({r["id"]: r for r in policy.rules}, shown, True):
        show(readable(line))
    if not found:
        show("none")
    if len(shown) < len(found):
        show("%d more: validate --all" % (len(found) - len(shown)))
    print("\nNoticed while reading")
    for item in policy.observations:
        show("%s (%s)" % (item["note"], ", ".join(s["segment"] for s in item["sources"])))
    if not policy.observations:
        show("nothing. Did you see a wrong cross-reference, a missing definition or the like?")
    print("\nLook twice")
    found = review.hints(policy)
    for where, why, quote in found:
        show("%s: %s: “%s”" % (where, why, quote))
    if not found:
        show("nothing")
    print("\nRules")
    for rule in policy.rules:
        show("%s  “%s”" % (rule["id"], rule["source"]["quote"]))
        show("    = " + readable(report.rule_text(policy, rule)))
    print("\nSet aside")
    for item in policy.set_aside:
        show("%s  %s: “%s” (%s)" % (item["source"]["segment"], item["kind"],
                                    item["source"]["quote"], item["reason"]))
    if not policy.set_aside:
        show("nothing")
    return 0


def readable(markdown):
    return markdown.replace("\\", "").replace("**", "")


def show(line):
    """Print text from a policy without letting it control the terminal."""
    indent = len(line) - len(line.lstrip())
    print("  " + " " * indent + report.plain(line))


def check(args):
    for name in OUTPUTS:  # never leave an old verdict next to a new reading
        path = os.path.join(args.dir, name)
        if os.path.lexists(path):
            os.remove(path)
    policy = ir.load(os.path.join(args.dir, "policy.json"))
    source, result, log = engine.verify(policy, replay=args.replay, timeout=args.timeout)
    contents = (source, log, dump(result), report.render(policy, result),
                report.details(policy, result))
    for name, content in zip(OUTPUTS, contents):
        write(os.path.join(args.dir, name), content)
    print(result["status"])
    for reason in result["reasons"]:
        print("  - " + readable(reason))
    if result["rests_on"]:
        print("Rests on: " + "; ".join(result["rests_on"]))
    print(readable(report.extent_line(result["extent"])))
    print("Report: %s (full lists in details.md)" % os.path.join(args.dir, "report.md"))
    return EXIT[result["status"]]


def comparable(result):
    """The report without facts about the machine that produced it."""
    result = json.loads(json.dumps(result))
    result["integrity"].pop("lean")
    result["integrity"].pop("replayed_by_leanchecker")
    return result


def recheck(args):
    policy = ir.load(os.path.join(args.dir, "policy.json"))
    source, result, _ = engine.verify(
        policy, replay=args.replay, timeout=args.timeout, fresh=True)
    differences, notes = [], []
    try:
        with open(os.path.join(args.dir, "Policy.lean"), encoding="utf-8", newline="") as handle:
            if handle.read() != source:
                differences.append("Policy.lean is not what policy.json generates")
        recorded = ir.read_json(os.path.join(args.dir, "report.json"), MAX_REPORT)
        machine = recorded["integrity"]
        if comparable(recorded) != comparable(result):
            differences.append("report.json does not match the result of this run")
        elif not lean.is_pinned(machine["lean"] or ""):
            differences.append("report.json names another Lean version than lean-toolchain")
        elif machine["replayed_by_leanchecker"] not in (True, False):
            differences.append("report.json has an invalid replay entry")
        else:
            for name, content in (("report.md", report.render(policy, recorded)),
                                  ("details.md", report.details(policy, recorded))):
                with open(os.path.join(args.dir, name), encoding="utf-8", newline="") as handle:
                    if handle.read() != content:
                        differences.append("%s does not match report.json" % name)
            if machine["replayed_by_leanchecker"] and not args.replay:
                notes.append("the recorded leanchecker replay was not repeated; use --replay")
    except (OSError, InputError, KeyError, TypeError, ValueError, AttributeError) as error:
        differences.append("the recorded results cannot be read: %s" % error)
    differences += ["this run did not complete: " + p for p in result["integrity"]["problems"]]
    for item in differences:
        print("MISMATCH: " + report.plain(item))
    for item in notes:
        print("Note: " + item)
    print("%s: %s" % ("Not reproduced" if differences else "Reproduced", result["status"]))
    return MISMATCH if differences else 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    sub = commands.add_parser("init")
    sub.add_argument("--doc", action="append", required=True, metavar="ID=PATH")
    sub.add_argument("--out", required=True)
    sub.set_defaults(run=init)
    sub = commands.add_parser("validate")
    sub.add_argument("dir")
    sub.add_argument("--all", action="store_true", help="print every question, not the first %d"
                     % QUESTIONS)
    sub.set_defaults(run=validate)
    for name, function in (("check", check), ("recheck", recheck)):
        sub = commands.add_parser(name)
        sub.add_argument("dir")
        sub.add_argument("--replay", action="store_true",
                         help="also replay the proofs with leanchecker")
        sub.add_argument("--timeout", type=int, default=600, help="seconds per Lean run")
        sub.set_defaults(run=function)
    args = parser.parse_args(argv)
    try:
        return args.run(args)
    except InputError as error:
        for problem in error.problems:
            print("error: " + report.plain(problem), file=sys.stderr)
        return BAD_INPUT
    except OSError as error:
        print("error: %s" % report.plain(str(error)), file=sys.stderr)
        return BAD_INPUT


if __name__ == "__main__":
    sys.exit(main())
