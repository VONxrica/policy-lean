"""Render the JSON report as Markdown a developer can read without Lean."""

import re
import unicodedata

from .ir import DIMENSIONS, EXCLUSIONS, SET_ASIDE
from .review import EXCEPTION_WORD

VERB = {"must": "MUST", "must_not": "MUST NOT", "does": "DOES", "does_not": "DOES NOT",
        "may": "MAY"}
SCOPE = {"some": "at least some kind of: ", "each": "each of: ", "every": "every kind of: "}
MEANING = {
    "VERIFIED": "Every segment of the text was accounted for, and Lean proved that the formalized "
                "rules can all be kept together in every situation. General statements that "
                "other rules limit are the exception: each can be kept in some situations, and "
                "is listed as a note.",
    "CONTRADICTION": "Lean proved that there is a situation in which the formalized rules cannot "
                     "all be kept.",
    "AMBIGUOUS": "The answer depends on how the text is read. No reading was picked silently.",
    "UNVERIFIED": "Something was left out, could not be decided, or would have been vacuous. "
                  "This is not evidence of a contradiction.",
}


def plain(text):
    """Drop control and invisible characters and collapse whitespace."""
    return " ".join("".join(
        " " if unicodedata.category(c) in ("Cc", "Cf", "Zl", "Zp") else c for c in text).split())


def safe(text):
    """Policy text is untrusted: make sure it renders as plain text."""
    # A colon only matters in links and emoji, where no space follows it.
    return re.sub(r"([\\`*_{}\[\]<>|#!~&@$]|:(?=\S))", r"\\\1", plain(text)).replace(
        "www.", "www\\.")


def cond_text(policy, cond):
    kind = cond[0]
    if kind == "always":
        return "always"
    if kind == "fact":
        return "“%s”" % safe(policy.conditions[cond[1]])
    if kind == "since":
        event, lo, hi = safe(policy.events[cond[1]]), cond[2], cond[3]
        start = "" if lo.ticks("nominal") == 0 else "at least %s " % lo.text
        end = "" if hi is None else "%sless than %s " % ("and " if start else "", hi.text)
        return ("%s%safter “%s”" % (start, end, event)) if start or end else "“%s” has happened" % event
    if kind == "not":
        return "not (%s)" % cond_text(policy, cond[1])
    return "(%s)" % (" %s " % kind).join(cond_text(policy, c) for c in cond[1:])


def selection_text(policy, rule, dim, key):
    chosen = rule["select"][dim]
    nodes = policy.taxonomies[key]["nodes"]
    names = ", ".join(safe(nodes[n]["label"]) for n in chosen["names"])
    if chosen["kind"] == "all_except":
        return "anything except: " + names
    if chosen["kind"] == "any":
        if rule["modality"] in EXCLUSIONS or chosen["scope"] == "every":
            return "any whatsoever"
        return "not stated"
    if len(chosen["atoms"]) == 1:
        return names
    if rule["modality"] in EXCLUSIONS:
        return "any kind of: " + names
    return SCOPE[chosen["scope"] or "some"] + names


def rule_text(policy, rule):
    """The formal rule in fixed phrases, for comparison with the text."""
    out = [safe(policy.actors[rule["actor"]]), VERB[rule["modality"]]]
    for dim, key in DIMENSIONS:
        text = selection_text(policy, rule, dim, key)
        if dim == "action":
            out.append("**%s**" % text)
        elif rule["select"][dim]["kind"] != "any" or dim == "data" or text == "any whatsoever" and (
                rule["select"][dim]["scope"]):
            out.append("%s: %s" % (dim, text))
    if rule["unconditional"]:
        out.append("stated generally, so other rules may limit it")
    else:
        out.append("when: " + cond_text(policy, rule["when"]))
    if rule["unless"]:
        out.append("unless: " + " or ".join(cond_text(policy, c) for c in rule["unless"]))
    if rule["overrides"]:
        out.append("takes precedence over " + ", ".join(o["rule"] for o in rule["overrides"]))
    if rule["assumptions"]:
        out.append("assuming " + ", ".join(rule["assumptions"]))
    return " · ".join(out)


def basis_text(basis):
    if "assumption" in basis:
        return "assumption %s" % basis["assumption"]
    return "%s: “%s”" % (basis["segment"], safe(basis["quote"]))


def hours_text(n):
    count, unit = (n / 24, "day") if n >= 24 else (n, "hour")
    return "%g %s%s" % (count, unit, "" if count == 1 else "s")


def names_in(cond):
    if cond[0] in ("fact", "since"):
        return {(cond[0], cond[1])}
    return set().union(*(names_in(c) for c in cond[1:])) if cond[0] != "always" else set()


def situation_text(policy, s, rules):
    """What holds, and which conditions and events of `rules` do not."""
    used = set().union(*(names_in(c) for r in rules for c in [r["when"]] + r["unless"]))
    parts = ["“%s”: yes" % safe(policy.conditions[c]) for c in s["holds"]]
    parts += ["“%s”: %s ago" % (safe(policy.events[e]), hours_text(t))
              for e, t in s["hours_since"].items()]
    parts += ["“%s”: no" % safe(label) for c, label in policy.conditions.items()
              if ("fact", c) in used and c not in s["holds"]]
    parts += ["“%s”: has not happened" % safe(label) for e, label in policy.events.items()
              if ("since", e) in used and e not in s["hours_since"]]
    return "; ".join(parts) or "any in which no listed condition holds"


def extent_text(policy, spans):
    out = []
    for event, (lo, hi) in spans.items():
        until = "with no end" if hi is None else "until %s" % hours_text(hi)
        out.append("from %s %s after “%s”" % (hours_text(lo), until, safe(policy.events[event])))
    return "; ".join(out)


def occurrence_note(policy, c):
    """Conditions and events are independent in the model, not always in life."""
    names = [safe(policy.conditions[n]) for n in c["situation"]["holds"]]
    names += [safe(policy.events[n]) for n in c["situation"]["hours_since"]]
    if len(names) < 2:
        return None
    return ("**Check that this can happen.** It needs all of these together: %s. PolicyLean treats "
            "conditions and events as independent of each other and of any order."
            % "; ".join("“%s”" % n for n in names))


def in_general(detail):
    """The same sentence for places where no situation is shown."""
    for shown, plain in (("that the situation below forbids", "that is forbidden in some situation"),
                         ("in the situation below", "in some situation"),
                         ("In the situation below", "In some situation"),
                         ("not in the one below", "not in all")):
        detail = detail.replace(shown, plain)
    return detail


SHOWN = 15  # questions in report.md; details.md has all of them


def extent_line(e):
    share = lambda n: "%d (%d %%)" % (n, round(100.0 * n / max(1, e["segments"])))
    return ("**What was checked:** %d rules, read from %s of %d passages. Not expressible here and "
            "so **not checked**: %s. Ambiguous: %s. Containing no rule: %s. Not (fully) accounted "
            "for: %s. A passage with several parts can count more than once, and one that only "
            "supports an interpretation is not counted." % (
                e["rules"], share(e["with_rules"]), e["segments"], share(e["unsupported"]),
                share(e["ambiguous"]), share(e["without_rule"]), share(e["left_out"])))


def shorten(text, limit=160):
    text = plain(text)
    return safe(text if len(text) <= limit else text[:limit].rstrip() + " …")


def lead_lines(rules, leads, short):
    """Questions about names that nothing connects. `short` quotes the first
    pair of rules and counts the others; otherwise all pairs are named."""
    out = []
    for n, lead in enumerate(leads, 1):
        pairs = ["%s and %s" % tuple(p) for p in lead["pairs"]]
        if short and len(pairs) > 1:
            pairs[1:] = ["and %d more pairs like it" % (len(pairs) - 1)]
        out.append("%d. Does “%s” have to do with “%s”? (%s) If one is part of the other, %s: %s." % (
            n, safe(lead["names"][0]), safe(lead["names"][1]), lead["dimension"],
            lead["if_related"], "; ".join(pairs)))
        if short:
            out += ["   - %s (%s): “%s”" % (r, rules[r]["source"]["segment"],
                                            shorten(rules[r]["source"]["quote"]))
                    for r in lead["pairs"][0]]
    return out


def render(policy, report):
    """report.md: what a person should read. Everything else is in `details`."""
    rules = {r["id"]: r for r in policy.rules}
    meaning = MEANING[report["status"]]
    if report["status"] == "AMBIGUOUS" and not any(
            c["status"] == "AMBIGUOUS" for c in report["checks"]):
        meaning = "Some wording has no definite reading; see *Unclear or left out*. " + (
            "The rules that could be formalized do not clash." if any(
                c["kind"] == "all rules together" and c["status"] == "VERIFIED"
                for c in report["checks"])
            else "Whether the formalized rules clash was not decided completely; see *Findings*.")
    out = ["# PolicyLean report", "", "**%s** — %s" % (report["status"], meaning), ""]
    out += ["- " + r.splitlines()[0] for r in report["reasons"]]
    out += ["", extent_line(report["extent"])]
    if report["rests_on"]:
        out += ["", "**This rests on:** %s. Assumptions, facts and precedences are "
                "listed below, the rest in `details.md`." % "; ".join(
            report["rests_on"])]
    out += ["", "> PolicyLean checks the logic of a *formal reading* of these documents. It does "
            "not check that the reading is right, that the policy is lawful, or that the service "
            "follows it. `details.md` prints every rule next to its quotation; please compare them.",
            ""]
    for d in report["documents"]:
        out.append("- %s: %s (`%s`, sha256 `%s`)" % (
            d["id"], safe(d["title"]), d["file"], d["sha256"]))

    if report["integrity"]["problems"]:
        out += ["", "No result below was proved, so none is reported."]
    findings = [] if report["integrity"]["problems"] else [
        c for c in report["checks"] if c["kind"] != "all rules together" and (
            c["status"] != "VERIFIED" or "situation" in c)]
    rank = ("CONTRADICTION", "AMBIGUOUS", "UNVERIFIED", "VERIFIED")
    findings.sort(key=lambda c: rank.index(c["status"]))
    out += ["", "## Findings", ""]
    if not findings:
        out.append("Not available." if report["integrity"]["problems"] else "None among the formalized rules.")
    for n, c in enumerate(findings, 1):
        title = c["status"] if c["status"] != "VERIFIED" else "Note"
        out += ["### %d. %s — %s (%s)" % (n, title, ", ".join(c["subject"]) or "facts",
                                          c["kind"]), "", c["detail"], ""]
        involved = c["subject"] + [r for r in c.get("limited_by") or c.get("blocked_by", [])
                                   if r not in c["subject"]]
        for rid in involved + c.get("also_blocked_by", []):
            if rid in rules:
                out.append("- **%s** (%s): “%s”" % (rid, rules[rid]["source"]["segment"],
                                                    safe(rules[rid]["source"]["quote"])))
                out.append("  - Read as: " + rule_text(policy, rules[rid]))
        if "situation" in c:
            mine = [rules[r] for r in involved if r in rules]
            reading = " (%s)" % safe(c["reading"]) if "reading" in c else ""
            out += ["", "Situation%s: %s." % (
                reading, situation_text(policy, c["situation"], mine))]
            if len(c["extent_hours"]) == 1 == len(c["situation"]["hours_since"]):
                out += ["", "With nothing else changed, %s stays excluded, by these or other rules, "
                        "%s (found by search; the situation above is the one proved)." % (
                            c["subject"][0], extent_text(policy, c["extent_hours"]))]
            if c.get("kept_in"):
                out += ["", "It can be %s, for example, here: %s." % (
                    "used" if c["kind"] == "permission" else "kept",
                    situation_text(policy, c["kept_in"], mine))]
            note = occurrence_note(policy, c)
            if note:
                out += ["", note]
        if c.get("assumptions"):
            out += ["", "Relies on assumptions: " + ", ".join(c["assumptions"]) + "."]
        if c["theorems"]:
            statements = {t["name"]: t["statement"] for t in report["theorems"]}
            out += ["", "Proved in `Policy.lean`:", "", "```lean"]
            out += ["theorem %s : %s" % (t, statements[t]) for t in c["theorems"]]
            out += ["```"]
        out.append("")

    if report["observations"]:
        out += ["", "## Noticed while reading", "",
                "Noted by whoever wrote the reading. Not proved, and without effect on the status.",
                ""]
        for item in report["observations"]:
            out.append("- %s" % safe(item["note"]))
            out += ["  - %s: “%s”" % (s["segment"], safe(s["quote"])) for s in item["sources"]]

    if report["leads"]:
        out += ["", "## Questions to settle", "",
                "The reading treats these names as unrelated, so the rules were **not** compared. "
                "Answer from the text. If two belong together, connect them in `policy.json` and "
                "check again. The likeliest to matter come first (a heuristic, not a finding).", ""]
        out += lead_lines(rules, report["leads"][:SHOWN], True)
        if len(report["leads"]) > SHOWN:
            out += ["", "%d more are in `details.md`." % (len(report["leads"]) - SHOWN)]

    unsupported = [(r["segment"], i) for r in report["coverage"] for i in r["set_aside"]
                   if i["kind"] == "unsupported"]
    unclear = [(r["segment"], i) for r in report["coverage"] for i in r["set_aside"]
               if i["kind"] == "ambiguous"]
    gaps = [(r["segment"], m) for r in report["coverage"] for m in (
        r["missing"] if r["status"] != "omitted" else [r["text"]])]
    if unclear or gaps or unsupported:
        out += ["", "## Unclear or left out", ""]
        texts = {r["segment"]: r["text"] for r in report["coverage"]}
        out += ["- %s is ambiguous: “%s” — %s" % (
            s, shorten(i["quote"] or texts[s]), safe(i["reason"])) for s, i in unclear[:40]]
        out += ["- %s is not accounted for: “%s”" % (s, shorten(m)) for s, m in gaps[:40]]
        rest = len(unclear[40:]) + len(gaps[40:])
        if rest:
            out.append("- %d more; see `details.md`" % rest)
        # One of these may be the exception that settles a finding, so such wording comes first.
        unsupported.sort(key=lambda u: not EXCEPTION_WORD.search(u[1]["quote"] or texts[u[0]]))
        out += ["- %s cannot be expressed: “%s” — %s" % (
            s, shorten(i["quote"] or texts[s]), safe(i["reason"])) for s, i in unsupported[:SHOWN]]
        if len(unsupported) > SHOWN:
            out.append("- %d more that cannot be expressed; see `details.md`" % (
                len(unsupported) - SHOWN))

    if policy.assumptions or policy.facts or any(r["overrides"] for r in policy.rules):
        out += ["", "## Interpretation to confirm", ""]
        out += ["- " + i for i in premises(policy)]

    integrity = report["integrity"]
    out += ["", "## Proof integrity", ""]
    out += ["- PROBLEM: " + p.splitlines()[0] for p in integrity["problems"]] or [
        "- Lean accepted all %d theorems." % len(report["theorems"])]
    out += ["- Axioms used: %s." % (", ".join(integrity["axioms"]) or "none"),
            "- Independent replay with leanchecker: %s." % (
                "passed" if integrity["replayed_by_leanchecker"] else "not run"),
            "- Environment: %s; PolicyLean %s." % (safe(integrity["lean"] or "Lean unavailable"),
                                                    report["policylean"]),
            "- Recheck, from a copy of PolicyLean you trust: `python3 "
            "<policy-lean>/scripts/policylean.py recheck <this directory>`.", ""]
    return "\n".join(out)


def premises(policy):
    out = ["%s (assumed): %s" % (k, safe(v)) for k, v in policy.assumptions.items()]
    for f in policy.facts:
        out.append("%s: only situations with %s are considered — %s" % (
            f["id"], cond_text(policy, f["cond"]), basis_text(f["basis"])))
    for r in policy.rules:
        for o in r["overrides"]:
            out.append("%s takes precedence over %s — %s" % (
                r["id"], o["rule"], basis_text(o["basis"])))
    return out


def details(policy, report):
    """details.md: every check, rule, name and passage, for looking things up."""
    rules = {r["id"]: r for r in policy.rules}
    out = ["# Details of the PolicyLean report", "",
           "The result is in `report.md`. This file lists everything behind it."]
    out += ["", "## All checks", "", "| Check | Rules | Status | Theorem | Meaning |",
            "|---|---|---|---|---|"]
    for c in report["checks"]:
        out.append("| %s | %s | %s | %s | %s |" % (
            c["kind"], ", ".join(c["subject"]), c["status"],
            ", ".join("`%s`" % t for t in c["theorems"]) or "—", in_general(c["detail"])))

    out += ["", "## Reading of the text", "", "| Rule | Source | Formal reading |", "|---|---|---|"]
    for r in policy.rules:
        out.append("| %s | %s: “%s” | %s |" % (r["id"], r["source"]["segment"],
                                                safe(r["source"]["quote"]), rule_text(policy, r)))

    out += ["", "## Interpretation to confirm", ""]
    items = premises(policy)
    for _, key in DIMENSIONS:
        for name, node in policy.taxonomies[key]["nodes"].items():
            if node["is_a"]:
                parent = policy.taxonomies[key]["nodes"][node["is_a"]]["label"]
                items.append("“%s” is a kind of “%s” — %s" % (
                    safe(node["label"]), safe(parent), basis_text(node["basis"])))
            if node["exhaustive"]:
                items.append("“%s” has no other members — %s" % (
                    safe(node["label"]), basis_text(node["exhaustive"])))
    for i in policy.set_aside:
        if i["kind"] == "definition":
            items.append("%s is a definition with no effect on the rules: “%s”" % (
                i["source"]["segment"], safe(i["source"]["quote"])))
    for u in report["unrelated"]:
        items.append("Treated as unrelated %s, so rules about one never meet rules about "
                     "another: %s" % (u["dimension"], "; ".join(
                         "“%s”" % safe(n) for n in u["labels"])))
    items.append("“From” is inclusive and “until” exclusive; conditions and events are "
                 "independent of each other; a month is 730 hours, and results that change with "
                 "month length are reported as AMBIGUOUS")
    out += ["- " + i for i in items]
    if report["leads"]:
        out += ["", "## Names that nothing connects", "",
                "Rules that differ in one respect only were **not** compared if nothing says that "
                "the names are related. Likeliest to matter first.", ""]
        out += lead_lines(rules, report["leads"], False)
    silent = len(report["near_misses"]) - sum(len(i["pairs"]) for i in report["leads"])
    if silent:
        out += ["", "%d further pairs differ in one respect only. Connecting them would not make "
                "them clash, because they never apply together, or because a permission meets a "
                "statement about present practice. They are in `report.json` under `near_misses`."
                % silent]
    if report["look_twice"]:
        out += ["", "## Look twice", "",
                "Wording that often goes with a wrong or incomplete reading. These are hints, not "
                "findings.", ""]
        out += ["- %s: %s — “%s”" % (h["where"], safe(h["why"]), safe(h["text"]))
                for h in report["look_twice"]]

    out += ["", "## Coverage of the source", "",
            "| Segment | Status | Used by | Text | Notes |", "|---|---|---|---|---|"]
    for row in report["coverage"]:
        notes = ["%s%s: %s" % (safe(i["kind"]), " (“%s”)" % safe(i["quote"]) if i["quote"] else "",
                               safe(i["reason"])) for i in row["set_aside"]]
        notes += ["not formalized: “%s”" % safe(m) for m in row["missing"]]
        out.append("| %s | %s | %s | %s | %s |" % (
            row["segment"], row["status"],
            ", ".join(safe(u) for u in row["used_by"] if u not in SET_ASIDE) or "—",
            safe(row["text"]), "; ".join(notes) or "—"))

    return "\n".join(out + [""])
