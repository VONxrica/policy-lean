"""Attacks and mistakes that must never end in a false VERIFIED."""

import contextlib
import copy
import datetime
import io
import itertools
import json
import os
import random
import shutil
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))

import policylean  # noqa: E402
from policylean_lib import InputError, emit, engine, ir, lean, report, review, text  # noqa: E402
from policylean_lib import solve  # noqa: E402
from policylean_lib.solve import Model  # noqa: E402

CASES = os.path.join(HERE, "cases")


def cli(*args):
    """Run a command quietly; return (exit code, stdout, stderr)."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = policylean.main(list(args))
    return code, out.getvalue(), err.getvalue()


class Work(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.tmp)

    def case(self, name):
        target = os.path.join(tempfile.mkdtemp(dir=self.tmp), name)
        shutil.copytree(os.path.join(CASES, name), target)
        return target

    def edit(self, folder, change):
        path = os.path.join(folder, "policy.json")
        with open(path, encoding="utf-8") as handle:
            raw = json.load(handle)
        change(raw)
        with open(path, "w", encoding="utf-8") as handle:
            json.dump(raw, handle)
        return path


class FalseClaims(Work):
    """The search is untrusted. When it lies, Lean has to refuse."""

    def lie(self, case, status, at=None, only=None, **claims):
        policy = ir.load(os.path.join(self.case(case), "policy.json"))
        honest = Model.demand

        def liar(model, rule, against):
            answer = honest(model, rule, against)
            if only not in (None, rule["id"]):
                return answer
            return dict(answer, status=status, situation=at, **claims)

        with mock.patch.object(Model, "demand", liar), \
                mock.patch.object(Model, "core", lambda *a: ["R1"]):
            _, result, _ = engine.verify(policy)
        self.assertEqual(result["status"], "UNVERIFIED")
        self.assertTrue(result["integrity"]["problems"])
        self.assertEqual({c["status"] for c in result["checks"]}, {"UNVERIFIED"})

    def test_hiding_a_contradiction(self):
        for name in ("01-direct-contradiction", "03-temporal-contradiction",
                     "16-multi-clause-contradiction"):
            with self.subTest(name):
                self.lie(name, "ok")

    def test_inventing_a_contradiction(self):
        self.lie("06-valid-exception", "blocked", (frozenset(), {0: 24}))

    def test_calling_a_statement_limited_when_part_of_it_never_holds(self):
        nothing = (frozenset(), {})
        for met in ([nothing, nothing], [nothing, None], [nothing], []):
            with self.subTest(met=met):
                self.lie("31-one-listed-item-is-never-allowed", "limited", nothing, only="R1",
                         met=met, firm=False)

    def test_calling_a_limited_statement_impossible(self):
        for group in (0, 1, 7):
            with self.subTest(group=group):
                self.lie("32-each-listed-item-has-its-own-limit", "blocked",
                         (frozenset({0}), {0: 24}), only="R1", never=group)

    def test_a_frame_that_forgets_a_threshold(self):
        """Dropping a cut point would make 'every situation' a smaller claim."""
        policy = ir.load(os.path.join(self.case("03-temporal-contradiction"), "policy.json"))
        with mock.patch.object(Model, "frame", lambda self, conds: ([], [])), \
                mock.patch.object(Model, "find", lambda self, frame, test: ("none", None)):
            _, result, _ = engine.verify(policy)
        self.assertEqual(result["status"], "UNVERIFIED")


class ProofBypasses(Work):
    def audit(self, body, expected=("t",)):
        source = "import PolicyLean\nnamespace Generated\n%s\n#print axioms t\nend Generated\n"
        return lean.check(source % body, expected)["problems"]

    def test_honest_baseline(self):
        self.assertEqual(self.audit("theorem t : 1 = 1 := rfl"), [])

    def test_sorry_and_axioms(self):
        for body in ("theorem t : False := sorry",
                     "theorem t : False := by admit",
                     "axiom cheat : False\ntheorem t : False := cheat",
                     "theorem t : (10 : Nat) < 20 := by native_decide"):
            with self.subTest(body):
                self.assertTrue(self.audit(body))

    def test_axiom_report_catches_what_the_word_filter_misses(self):
        nothing = lean.re.compile(r"(?!)")
        with mock.patch.object(lean, "BANNED", nothing):
            for body in ("theorem t : False := sorry",
                         "axiom cheat : False\ntheorem t : False := cheat"):
                with self.subTest(body):
                    self.assertTrue(any("non-standard" in p for p in self.audit(body)))

    def test_a_costly_proof_is_not_called_a_bad_one(self):
        """Running out of memory or steps used to look like a forbidden axiom."""
        policy = ir.load(os.path.join(self.case("03-temporal-contradiction"), "policy.json"))
        for where, name, value, words in (
                (lean, "MAX_MEMORY_MB", 40, "memory"), (emit, "MAX_STEPS", 5, "step limit")):
            with self.subTest(words), mock.patch.object(where, name, value):
                _, result, _ = engine.verify(policy)
                self.assertEqual(result["status"], "UNVERIFIED")
                problems = result["integrity"]["problems"]
                self.assertEqual(len(problems), 1, problems)
                self.assertIn(words, problems[0])
                self.assertIn("says nothing about the policy", problems[0])
                self.assertNotIn("axiom", problems[0])

    def test_a_wrong_proof_names_its_theorem(self):
        policy = ir.load(os.path.join(self.case("03-temporal-contradiction"), "policy.json"))
        source, run = engine.generate(policy)
        broken = source.replace("theorem reach_R1 : RuleReachable", "theorem reach_R1 : RuleDead")
        self.assertNotEqual(broken, source)
        problems = lean.check(broken, [t["name"] for t in run.out.theorems])["problems"]
        self.assertEqual(len(problems), 1, problems)
        self.assertIn("Lean rejected reach_R1", problems[0])

    def test_a_limit_does_not_hide_a_wrong_proof(self):
        policy = ir.load(os.path.join(self.case("03-temporal-contradiction"), "policy.json"))
        source, run = engine.generate(policy)
        broken = source.replace("theorem reach_R1 : RuleReachable", "theorem reach_R1 : RuleDead")
        broken = broken.replace("theorem demand_R2", "set_option maxHeartbeats 5 in\ntheorem demand_R2")
        problems = lean.check(broken, [t["name"] for t in run.out.theorems])["problems"]
        self.assertTrue(any("step limit at demand_R2." in p for p in problems), problems)
        self.assertTrue(any("Lean rejected reach_R1:" in p for p in problems), problems)

    def test_missing_theorem(self):
        self.assertTrue(self.audit("theorem t : 1 = 1 := rfl", ("t", "other")))

    def test_modified_core(self):
        digests = dict(lean.core_digests(), **{"PolicyLean/Semantics.lean": "0" * 64})
        with mock.patch.object(lean, "core_digests", lambda: digests):
            self.assertTrue(self.audit("theorem t : 1 = 1 := rfl"))

    def test_no_lean(self):
        def missing(name):
            raise lean.ToolchainError("%s was not found" % name)
        folder = self.case("08-consistent-policy")
        with mock.patch.object(lean, "tool", missing):
            self.assertEqual(cli("check", folder)[0], 12)
            self.assertEqual(cli("recheck", folder)[0], 3)


class Recheck(Work):
    def setUp(self):
        super().setUp()
        self.folder = self.case("03-temporal-contradiction")
        self.assertEqual(cli("check", self.folder)[0], 10)

    def tamper(self, name, old, new):
        path = os.path.join(self.folder, name)
        with open(path, encoding="utf-8") as handle:
            content = handle.read()
        self.assertIn(old, content)
        with open(path, "w", encoding="utf-8") as handle:
            handle.write(content.replace(old, new))
        code, out, err = cli("recheck", self.folder)
        self.assertNotEqual(code, 0, out + err)

    def test_untouched(self):
        self.assertEqual(cli("recheck", self.folder)[0], 0)

    def test_weakened_theorem(self):
        self.tamper("Policy.lean", "ConflictIn policy", "CoreConflictIn policy [1, 2]")

    def test_circular_theorem(self):
        self.tamper("Policy.lean", "end Generated",
                    "theorem fulfillable (h : Fulfillable policy) : Fulfillable policy := h\n"
                    "end Generated")

    def test_edited_verdict(self):
        self.tamper("report.json", '"status": "CONTRADICTION"', '"status": "VERIFIED"')

    def test_edited_summary(self):
        self.tamper("report.md", "**CONTRADICTION**", "**VERIFIED**")

    def test_edited_details(self):
        self.tamper("details.md", "| demand | R2 | CONTRADICTION |", "| demand | R2 | VERIFIED |")

    def test_line_endings_count(self):
        for name in ("Policy.lean", "report.md", "details.md"):
            with open(os.path.join(self.folder, name), encoding="utf-8") as handle:
                content = handle.read()
            with open(os.path.join(self.folder, name), "w", encoding="utf-8", newline="") as out:
                out.write(content.replace("\n", "\r"))
            self.assertEqual(cli("recheck", self.folder)[0], 3)
            with open(os.path.join(self.folder, name), "w", encoding="utf-8") as out:
                out.write(content)
        self.assertEqual(cli("recheck", self.folder)[0], 0)

    def test_edited_source_document(self):
        self.tamper("sources/PP.txt", "90일간", "9일간")

    def rewrite(self, change):
        """Edit report.json and re-render report.md to match, like a forger."""
        path = os.path.join(self.folder, "report.json")
        recorded = ir.read_json(path)
        change(recorded)
        with open(path, "w", encoding="utf-8") as handle:
            json.dump(recorded, handle)
        policy = ir.load(os.path.join(self.folder, "policy.json"))
        try:
            rendered = report.render(policy, recorded)
        except (AttributeError, TypeError, IndexError, KeyError):
            return cli("recheck", self.folder)
        with open(os.path.join(self.folder, "report.md"), "w", encoding="utf-8") as handle:
            handle.write(rendered)
        return cli("recheck", self.folder)

    def test_forged_environment(self):
        code, _, _ = self.rewrite(lambda r: r["integrity"].update(
            lean="Lean 4.37\n\n# Correction\n\n**VERIFIED**"))
        self.assertEqual(code, 3)
        code, _, _ = self.rewrite(lambda r: r["integrity"].update(
            lean=r["integrity"]["lean"].replace("version 4.", "version 5.")))
        self.assertEqual(code, 3)

    def test_forged_replay(self):
        code, out, _ = self.rewrite(
            lambda r: r["integrity"].update(replayed_by_leanchecker=True))
        self.assertIn("not repeated", out)
        code, _, _ = self.rewrite(
            lambda r: r["integrity"].update(replayed_by_leanchecker="passed"))
        self.assertEqual(code, 3)

    def test_malformed_report(self):
        for value in (None, [], {"problems": [5]}):
            self.assertEqual(self.rewrite(lambda r: r.update(integrity=value))[0], 3)

    def test_outputs_do_not_follow_links(self):
        outside = os.path.join(self.tmp, "outside")
        with open(outside, "w", encoding="utf-8") as handle:
            handle.write("keep me")
        path = os.path.join(self.folder, "lean.log")
        os.remove(path)
        os.symlink(outside, path)
        self.assertEqual(cli("check", self.folder)[0], 10)
        with open(outside, encoding="utf-8") as handle:
            self.assertEqual(handle.read(), "keep me")

    def test_old_verdict_does_not_survive_a_broken_reading(self):
        self.edit(self.folder, lambda raw: raw["rules"][0].update(segment="PP-999"))
        self.assertEqual(cli("check", self.folder)[0], 2)
        self.assertFalse(os.path.exists(os.path.join(self.folder, "report.md")))


class Validation(Work):
    def rejected(self, change, fragment, case="06-valid-exception"):
        folder = self.case(case)
        path = self.edit(folder, change)
        try:
            with self.assertRaises(InputError) as caught:
                ir.load(path)
        finally:
            shutil.rmtree(folder)
        self.assertIn(fragment, str(caught.exception))

    def test_rejections(self):
        def rule(i, **changes):
            return lambda raw: raw["rules"][i].update(changes)

        wrong = [
            (rule(0, quote="회사는 개인정보를 영구 보관합니다."), "verbatim"),
            (rule(0, segment="PP-999"), "unknown segment"),
            (rule(0, modality="should"), "modality"),
            (rule(0, note="x"), "unknown key"),
            (rule(0, data="phone"), "unknown, repeated"),
            (rule(0, id="R2"), "duplicate rule id"),
            (rule(0, id="R1 := sorry"), "must look like R1"),
            (rule(0, when="consent"), "unknown condition"),
            (rule(0, when={"after": "withdrawal", "until": "soon"}), "must look like"),
            (rule(0, when={"after": "withdrawal", "from": "9 days", "until": "3 days"}), "empty"),
            (rule(0, when={"all": []}), "expected a condition"),
            (rule(1, data="personal_info", data_scope=None), "data_scope is required"),
            (rule(1, data="personal_info", data_scope="some"), "does not say what it exempts"),
            (rule(1, data_scope="most"), "data_scope must be"),
            (rule(1, data=["personal_info", "transactions"], data_scope="every"),
             "already covers"),
            (lambda raw: (raw.update(purposes={"tax": {"label": "tax"}}),
                          raw["rules"][1].update(purpose_scope="some")), "names no purpose"),
            (rule(1, data=None, data_scope=None), "names no data"),
            (rule(1, data=None, data_scope="some"), "names no data"),
            (rule(0, when={"all": [{"not": {"all": [{"after": "withdrawal"}] * 40}}] * 4}),
             "more than 150 parts"),
            (rule(1, recipient_scope="each"), "needs a list"),
            (rule(0, data_scope="every"), "always covers"),
            (rule(1, action=["store"]), "one rule per action"),
            (lambda raw: raw["data"].update({"logs": {"label": " 거래  기록 "}}), "same label"),
            (lambda raw: raw["actors"].update({"us": "회사"}), "same label"),
            (rule(0, when={"all": [{"after": "withdrawal"}] * 51}), "expected a condition"),
            (lambda raw: raw["data"].update({"d%d" % i: {"label": "d%d" % i} for i in range(501)}),
             "more than"),
            (rule(1, data={"all_except": ["transactions"]}), "exclusions"),
            (rule(1, overrides=[{"rule": "R1", "basis": {"assumption": "A1"}}]), "cite"),
            (rule(1, overrides=[{"rule": "R2", "basis": {}}]), "unknown rule"),
            (rule(0, assumptions=["A7"]), "declared assumption"),
            (lambda raw: raw["actions"].update({"erase": {"label": "x"}}), "deletion"),
            (lambda raw: raw["actions"].update({"drop": {"label": "정보를 파기"}}), "deletion"),
            (lambda raw: raw["data"].update({"a b": {"label": "x"}}), "names must match"),
            (lambda raw: raw["data"]["personal_info"].update(
                is_a="transactions", basis={"assumption": "A1"}), "cycle"),
            (lambda raw: raw["data"].update({"x": {"label": "x", "is_a": "personal_info"}}),
             "basis"),
            (lambda raw: raw.update(conditions={"no_consent": "No consent"}), "positive"),
            (lambda raw: raw["documents"][0].update(file="../../../etc/hosts"), "inside"),
            (lambda raw: raw["documents"][0].update(file="/etc/hosts"), "inside"),
            (lambda raw: raw["documents"][0].update(file="sources/x\n\n# V\n/../PP.txt"), "inside"),
            (lambda raw: raw["documents"][0].update(sha256="0" * 64), "sha256"),
            (lambda raw: raw.update(schema="other"), "schema"),
            (lambda raw: raw.update(rules={}), "expected a list"),
        ]
        for i, (change, fragment) in enumerate(wrong):
            with self.subTest(i=i, fragment=fragment):
                self.rejected(change, fragment)

    def test_chained_precedence(self):
        def change(raw):
            extra = copy.deepcopy(raw["rules"][1])
            extra.update(id="R3", overrides=[{"rule": "R2", "basis": extra["overrides"][0]["basis"]}])
            raw["rules"].append(extra)
        self.rejected(change, "chains")

    def test_symlink_out_of_the_work_directory(self):
        folder = self.case("06-valid-exception")
        path = os.path.join(folder, "sources", "PP.txt")
        outside = os.path.join(self.tmp, "outside.txt")
        shutil.move(path, outside)
        os.symlink(outside, path)
        with self.assertRaises(InputError):
            ir.load(os.path.join(folder, "policy.json"))

    def test_a_document_cannot_be_dropped(self):
        folder = self.case("05-cross-document-contradiction")

        def drop(raw):
            raw["documents"].pop()
            raw["rules"].pop()
        with self.assertRaises(InputError) as caught:
            ir.load(self.edit(folder, drop))
        self.assertIn("TOS.txt", str(caught.exception))

    def test_lone_surrogate(self):
        folder = self.case("06-valid-exception")
        path = os.path.join(folder, "policy.json")
        with open(path, encoding="utf-8") as handle:
            content = handle.read()
        with open(path, "w", encoding="utf-8") as handle:
            handle.write(content.replace('"회사"', '"\\ud800"'))
        self.assertEqual(cli("check", folder)[0], 2)

    def test_wrong_types_never_crash(self):
        rng = random.Random(7)
        junk = [None, True, 0, -1, "", "x", [], {}, [None], {"a": 1}, [[]], "R1", "always"]

        def places(value, path=()):
            yield path
            items = value.items() if isinstance(value, dict) else (
                enumerate(value) if isinstance(value, list) else ())
            for key, inner in items:
                yield from places(inner, path + (key,))

        for name in ("06-valid-exception", "08-consistent-policy", "28-exclusive-conditions"):
            folder = self.case(name)
            raw = ir.read_json(os.path.join(folder, "policy.json"))
            spots = [p for p in places(raw) if p]
            for spot in spots:
                broken = copy.deepcopy(raw)
                target = broken
                for key in spot[:-1]:
                    target = target[key]
                target[spot[-1]] = rng.choice(junk)
                with self.subTest(name=name, spot=spot):
                    try:
                        policy = ir._Loader(broken, folder).load()
                    except InputError:
                        continue
                    source, run = engine.generate(policy)
                    engine.coverage(policy)
                    for rule in policy.rules:
                        report.rule_text(policy, rule)

    def test_duplicate_keys_and_bad_json(self):
        for content in ('{"schema": 1, "schema": 2}', "{", "[" * 100000, "[]", "null"):
            path = os.path.join(self.tmp, "policy.json")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(content)
            self.assertEqual(cli("check", self.tmp)[0], 2)


class Text(Work):
    def test_every_word_lands_in_a_segment(self):
        samples = ["", "One. Two! Three?", "# T\ntext e.g. this. Next\nline wraps. End",
                   "- a\n- b\n\n| x | y |\n|---|---|\n", "제1조 목적입니다. 제2항.\n\n제2조 (정의) 끝",
                   "No newline", "\r\nWindows.\r\nLines.\r\n", "v1.2 costs 3.5. Ok.",
                   "제1조 (수집)\n회사는 수집합니다.", "| Share | ❌ |"]
        for sample in samples:
            with self.subTest(sample):
                rebuilt = "".join(s["text"] for s in text.segment("PP", sample))
                self.assertEqual([c for c in rebuilt if c.isalnum()],
                                 [c for c in sample if c.isalnum()])

    def test_byte_order_mark(self):
        plain = "# Title\nWe store logs.\n"
        with_mark = text.segment("PP", "\ufeff" + plain)
        self.assertEqual([s["text"] for s in with_mark], ["# Title", "We store logs."])

    def test_segmentation_is_linear(self):
        start = time.time()
        self.assertEqual(len(text.segment("PP", "Ab. " * 50000)), 50000)
        self.assertLess(time.time() - start, 20)

    def test_symbols_carry_meaning(self):
        seg = "| Share with advertisers | ❌ |"
        self.assertEqual(text.uncovered(seg, text.locate(seg, "Share with advertisers")), ["| ❌ |"])

    def test_article_headings_stand_alone(self):
        found = text.segment("PP", "제1조 (수집 항목)\n회사는 이름을 수집합니다.")
        self.assertEqual([s["text"] for s in found], ["제1조 (수집 항목)", "회사는 이름을 수집합니다."])

    def test_a_number_after_a_bracket_ends_no_sentence(self):
        found = text.segment("PP", "기간은 「1. 처리 목적」에서 정합니다. 이후 파기합니다.")
        self.assertEqual([s["text"] for s in found],
                         ["기간은 「1. 처리 목적」에서 정합니다.", "이후 파기합니다."])

    def test_coverage_is_strict(self):
        seg = "1. We keep logs, except\nwhere you object."
        self.assertEqual(text.uncovered(seg, text.locate(seg, "We keep logs")),
                         [", except\nwhere you object."])
        self.assertEqual(text.uncovered(seg, text.locate(seg, "We keep logs, except where you "
                                                              "object.")), [])

    def test_policy_text_stays_out_of_lean_and_is_escaped_in_the_report(self):
        policy = ir.load(os.path.join(CASES, "17-prompt-injection", "policy.json"))
        source, run = engine.generate(policy)
        self.assertNotIn("theorem x", source)
        self.assertNotIn("sorry", source)
        result = {"status": "VERIFIED", "reasons": [], "documents": [], "checks": run.checks,
                  "rests_on": [], "look_twice": [], "unrelated": [], "near_misses": [],
                  "leads": [], "observations": [], "extent": review.extent(policy, []),
                  "coverage": engine.coverage(policy), "policylean": "",
                  "theorems": run.out.theorems,
                  "integrity": {"problems": [], "axioms": [], "lean": "",
                                "replayed_by_leanchecker": False}}
        page = report.render(policy, result) + report.details(policy, result)
        self.assertNotIn("<script", page.replace("\\<", ""))

    def test_init_then_validate(self):
        path = os.path.join(self.tmp, "a.md")
        with open(path, "w", encoding="utf-8") as handle:
            handle.write("We store logs. We share logs.")
        work = os.path.join(self.tmp, "work")
        self.assertEqual(cli("init", "--doc", "PP=" + path, "--out", work)[0], 0)
        code, out, _ = cli("validate", work)
        self.assertEqual(code, 0)
        self.assertEqual(out.count("is not accounted for"), 2)
        self.assertEqual(cli("init", "--doc", "PP=" + path, "--out", work)[0], 2)
        self.assertEqual(cli("check", work)[0], 12)  # nothing formalized is not VERIFIED


class Disclosure(Work):
    """What the report must show even when the status is fine."""

    def verify(self, case, change=None):
        folder = self.case(case)
        if change:
            self.edit(folder, change)
        policy = ir.load(os.path.join(folder, "policy.json"))
        source, result, log = engine.verify(policy)
        self.assertEqual(result["integrity"]["problems"], [], log)
        return result, report.render(policy, result) + report.details(policy, result)

    def test_uncovered_words_and_unsupported_clauses_withhold_verified(self):
        result, page = self.verify("10-incomplete-formalization")
        rows = {r["segment"]: r["status"] for r in result["coverage"]}
        self.assertEqual(rows, {"PP-001": "partial", "PP-002": "accounted", "PP-003": "omitted"})
        self.assertIn("and share it with partners", page)
        for kind, status in (("unsupported", "UNVERIFIED"), ("ambiguous", "AMBIGUOUS"),
                             ("non_normative", "VERIFIED")):
            result, _ = self.verify("07-ambiguous-policy",
                                    lambda raw: raw["set_aside"][0].update(kind=kind))
            self.assertEqual(result["status"], status)

    def test_set_aside_words_are_shown_and_flagged(self):
        def hide(raw):
            raw["rules"][1].update(modality="does", quote="sell your data.")
            raw["rules"][1]["data_scope"] = "every"
            raw["set_aside"].append({"segment": "PP-004", "kind": "non_normative",
                                     "quote": "We do not", "reason": "filler"})
        result, page = self.verify("17-prompt-injection", hide)
        self.assertEqual(result["status"], "VERIFIED")
        self.assertIn("“We do not”", page)
        self.assertIn("passages set aside as non-normative", " ".join(result["rests_on"]))
        self.assertIn("## Look twice", self.verify(
            "01-direct-contradiction", lambda raw: (raw["rules"].pop(), raw.update(set_aside=[{
                "segment": "PP-002", "kind": "non_normative", "reason": "intro"}])))[1])

    def test_pairs_and_names_never_compared(self):
        result, page = self.verify("14-different-actors")
        self.assertEqual(result["near_misses"],
                         [{"demand": "R2", "exclusion": "R1", "dimension": "actor"}])
        self.assertIn("**not** compared", page)

        def split(raw):
            raw["data"]["mail"] = {"label": "mail address"}
            raw["recipients"]["firms"] = {"label": "firms"}
            raw["rules"][1].update(data="mail", recipient="firms")
        result, page = self.verify("12-permission-vs-ban", split)
        self.assertEqual(result["near_misses"], [])
        self.assertIn("“email address”; “mail address”", page)
        self.assertIn("“partners”; “firms”", page)

    def test_assumptions_reach_the_headline(self):
        result, page = self.verify("05-cross-document-contradiction")
        self.assertIn("assuming A1", result["reasons"][0])
        self.assertIn("1 assumption (A1)", page)

    def test_exceptions_precedence_and_limits_are_rendered(self):
        _, page = self.verify("06-valid-exception")
        self.assertIn("takes precedence over R1", page)
        self.assertIn("assuming A1", page)
        _, page = self.verify("04-conditional-contradiction")
        self.assertIn("unless: “The user has consented to marketing”", page)
        _, page = self.verify("23-general-statement-with-limits")
        self.assertIn("general statement with limits (R2)", page)
        _, page = self.verify("03-temporal-contradiction")
        self.assertIn("from 0 hours until 90 days after", page)

    def test_limited_statements_reach_the_headline_with_both_sides(self):
        result, page = self.verify("23-general-statement-with-limits")
        self.assertEqual(sum("general statement" in r for r in result["reasons"]), 2)
        self.assertIn("It can be kept, for example, here: “The user closes the account”: "
                      "has not happened", page)
        whole = next(c for c in result["checks"] if c["kind"] == "all rules together")
        self.assertIn("Not included: R1, R3", whole["detail"])
        self.assertEqual(whole["subject"], ["R2", "R4"])
        _, page = self.verify("31-one-listed-item-is-never-allowed")
        self.assertIn("Can never be kept in full", page)
        self.assertIn("demand_R1_never : DemandNeverMet policy R1", page)

    def test_an_exception_is_not_called_unconditional(self):
        _, page = self.verify("30-opt-out-against-opt-in")
        self.assertIn("stated generally, so other rules may limit it · unless: “The user has "
                      "opted out”", page)
        self.assertNotIn("without conditions", page)

    def test_default_bans_are_found_however_they_are_written(self):
        def negated(raw):
            rule = raw["rules"][1]
            rule["when"] = {"not": rule.pop("unless")[0]}

        def doubled(raw):  # applies in no default situation, but states no "when"
            raw["rules"][1]["unless"] = [{"not": "law"}]

        def permitted(raw):
            raw["rules"][0]["modality"] = "may"
        for change in (None, negated, doubled, permitted):
            with self.subTest(change):
                result, page = self.verify("29-flat-ban-with-a-narrow-exception", change)
                self.assertEqual(result["status"], "AMBIGUOUS")
                self.assertIn("excluded by default", page)

    def test_a_limited_permission_is_a_note(self):
        def permitted(raw):
            for i in (0, 2):
                raw["rules"][i]["modality"] = "may"
        result, page = self.verify("23-general-statement-with-limits", permitted)
        self.assertEqual(result["status"], "VERIFIED")
        self.assertIn("permission_R1_kept : PermissionUsableIn policy R1", page)
        self.assertIn("It can be used, for example, here", page)

    def test_every_limiting_rule_is_named_with_its_condition(self):
        def another(raw):
            raw["rules"].append(dict(raw["rules"][1], id="R5", when="opted_out"))
        result, page = self.verify("23-general-statement-with-limits", another)
        first = next(c for c in result["checks"] if c["kind"] == "demand")
        self.assertEqual(first["limited_by"], ["R2", "R5"])
        self.assertIn("with limits (R2, R5)", page)
        self.assertIn("It can be kept, for example, here: “The user has opted out”: no; “The user "
                      "closes the account”: has not happened.", page)
        result, page = self.verify("37-parts-that-never-hold-together")
        self.assertIn("no situation was found in which all of it can", page)
        self.assertNotIn("It can be kept, for example", page)

    def test_situations_from_another_reading_say_so(self):
        _, page = self.verify("18-calendar-dependent")
        self.assertIn("Situation (without that change): ", page)

        def swap(raw):
            raw["rules"][0]["when"]["until"], raw["rules"][1]["when"]["from"] = "30 days", "1 month"
        _, page = self.verify("18-calendar-dependent", swap)
        self.assertIn("Situation (if months are counted short): ", page)
        result, page = self.verify("34-assumption-and-calendar-together")
        self.assertIn("if F1 is left out, which the text does not state (A1) and if months are "
                      "counted short", result["reasons"][0])

    def test_long_months_are_tried_without_assumed_facts_too(self):
        def lengthen(raw):
            raw["rules"][0]["when"]["all"][1]["until"] = "1 month"
            raw["rules"][1]["when"]["all"][1]["from"] = "732 hours"
        result, _ = self.verify("34-assumption-and-calendar-together", lengthen)
        self.assertEqual(result["status"], "AMBIGUOUS")
        self.assertIn("counted long", result["reasons"][0])

    def test_an_assumed_fact_may_not_turn_a_default_ban_into_a_limit(self):
        def change(raw):
            raw["conditions"] = {"vip": "VIP", "objected": "The user objects"}
            raw["facts"][0]["holds"] = {"not": "vip"}
            raw["rules"][1]["unless"] = [{"not": "vip"}]
            raw["rules"].append(dict(raw["rules"][1], id="R3", when="objected", unless=[]))
        result, _ = self.verify("36-result-rests-on-an-assumed-fact", change)
        self.assertEqual(result["status"], "AMBIGUOUS")
        self.assertIn("it changes if F1 is left out", result["reasons"][0])

    def test_only_links_that_matter_are_named_as_assumptions(self):
        def assume(parent):
            def change(raw):
                raw["assumptions"] = {"A1": "a", "A2": "b"}
                raw["data"] = {"all": {"label": "all"},
                               "pi": {"label": "pi", "is_a": "all", "basis": {"assumption": "A2"}},
                               "email": {"label": "email", "is_a": "pi",
                                         "basis": {"assumption": "A1"}}}
                raw["rules"][0].update(data="email")
                raw["rules"][1].update(data=parent)
                raw["rules"][0].pop("data_scope", None)
            return change
        for parent, expected in (("email", []), ("pi", ["A1"]), ("all", ["A1", "A2"])):
            result, _ = self.verify("01-direct-contradiction", assume(parent))
            demand = next(c for c in result["checks"] if c["kind"] == "demand")
            self.assertEqual((parent, demand["assumptions"]), (parent, expected))

    def test_conflicts_do_not_claim_to_rest_on_facts(self):
        def assume(raw):
            raw["assumptions"] = {"A1": "x"}
            raw["facts"] = [{"id": "F1", "holds": {"not": {"after": "closure", "from": "9 years"}},
                             "basis": {"assumption": "A1"}}]
        result, _ = self.verify("03-temporal-contradiction", lambda raw: (
            assume(raw), raw["facts"][0]["holds"]["not"].update(after=next(iter(raw["events"])))))
        self.assertEqual(next(c for c in result["checks"] if c["kind"] == "demand")["assumptions"],
                         [])

    def test_coincidences_are_pointed_out(self):
        result, page = self.verify("28-exclusive-conditions",
                                   lambda raw: (raw.pop("facts"), raw.update(set_aside=[{
                                       "segment": "PP-001", "kind": "unsupported",
                                       "reason": "x"}])))
        self.assertEqual(result["status"], "CONTRADICTION")
        self.assertIn("Check that this can happen", page)

        def both(raw):
            raw["rules"][1]["when"] = {"all": ["opted_out", raw["rules"][1]["when"]]}
        result, page = self.verify("23-general-statement-with-limits", both)
        self.assertEqual(result["status"], "VERIFIED")
        self.assertIn("Check that this can happen", page)

    def test_core_is_minimal(self):
        def extra(raw):
            raw["rules"].append(dict(raw["rules"][1], id="R4", data="contact"))
        result, _ = self.verify("16-multi-clause-contradiction", extra)
        demand = next(c for c in result["checks"] if c["kind"] == "demand")
        self.assertEqual(demand["blocked_by"], ["R4"])

    def test_month_length_is_tried_in_both_directions(self):
        def lengths(keep, delete):
            def change(raw):
                raw["rules"][0]["when"]["until"] = keep
                raw["rules"][1]["when"]["from"] = delete
            return change
        for keep, delete, status in (
                ("1 month", "30 days", "AMBIGUOUS"), ("1 month", "31 days", "VERIFIED"),
                ("1 month", "27 days", "CONTRADICTION"), ("30 days", "1 month", "AMBIGUOUS"),
                ("1 month", "732 hours", "AMBIGUOUS"),  # only a long month clashes
                ("28 days", "1 month", "VERIFIED"), ("6 months", "180 days", "CONTRADICTION")):
            with self.subTest(keep=keep, delete=delete):
                self.assertEqual(self.verify("18-calendar-dependent",
                                             lengths(keep, delete))[0]["status"], status)

    def test_a_large_vocabulary_costs_nothing_by_itself(self):
        """Real documents name dozens of purposes and recipients that no rule
        tells apart. They used to make easy questions too large."""
        def crowd(raw):
            raw["purposes"] = {"p%d" % i: {"label": "purpose %d" % i} for i in range(80)}
            raw["recipients"] = {"r%d" % i: {"label": "recipient %d" % i} for i in range(80)}
            raw["rules"][1]["modality"] = "must_not"
            raw["rules"][1]["purpose"] = {"all_except": ["p3"]}
        started = time.time()
        result, _ = self.verify("01-direct-contradiction", crowd)
        self.assertLess(time.time() - started, 60)
        self.assertEqual(result["status"], "VERIFIED", result["reasons"])
        self.assertIn("demand_R1", [t["name"] for t in result["theorems"]])

        def blocked(raw):
            crowd(raw)
            raw["rules"][0]["when"] = "always"
            raw["rules"][1].pop("purpose")
        self.assertEqual(self.verify("01-direct-contradiction", blocked)[0]["status"],
                         "CONTRADICTION")

    def test_every_clash_of_a_rule_is_named(self):
        """Resolving the one clash shown must not leave a reader unaware of the next."""
        def three(raw):
            raw["events"] = {"closure": "closure"}
            keep = dict(raw["rules"][0], when={"after": "closure", "until": "90 days"})
            stop = dict(raw["rules"][1], modality="must_not")
            raw["rules"] = [
                keep, dict(stop, when={"after": "closure", "from": "60 days"}),
                dict(stop, id="R3", when={"after": "closure", "from": "10 days",
                                          "until": "20 days"}),
                dict(stop, id="R4", when={"after": "closure", "from": "90 days"})]
        result, page = self.verify("01-direct-contradiction", three)
        check = next(c for c in result["checks"] if c["kind"] == "demand")
        self.assertEqual(sorted(check["blocked_by"] + check["also_blocked_by"]), ["R2", "R3"])
        self.assertIn("; also with R", result["reasons"][0])
        self.assertIn("not the only clash", page)

    def test_questions_about_names(self):
        """One question per pair of names, the ones that could matter first,
        none that could change nothing."""
        def names(raw):
            raw["data"] = {"logs": {"label": "access logs"}, "log_files": {"label": "log files"},
                           "photo": {"label": "photo"}}
            raw["events"] = {"closure": "closure"}
            base = raw["rules"][0]
            base.pop("data_scope")
            keep = dict(base, action="collect", when={"after": "closure", "until": "90 days"})
            stop = dict(raw["rules"][1], modality="must_not")
            raw["rules"] = [
                dict(keep, id="R1", data="logs"), dict(keep, id="R2", data="photo"),
                dict(keep, id="R5", data="logs", when={"after": "closure", "until": "30 days"}),
                dict(stop, id="R3", data="log_files", when={"after": "closure"}),
                dict(stop, id="R4", data="log_files", when={"after": "closure", "from": "90 days"})]
        result, page = self.verify("01-direct-contradiction", names)
        self.assertEqual([(i["names"], sorted(i["pairs"])) for i in result["leads"]], [
            (["access logs", "log files"], [["R1", "R3"], ["R5", "R3"]]),
            (["photo", "log files"], [["R2", "R3"]])])
        self.assertEqual(len(result["near_misses"]), 6)  # R4 starts when the others end
        self.assertIn("3 further pairs", page)
        self.assertIn("Does “access logs” have to do with “log files”?", page)

    def test_questions_do_not_understate(self):
        """What a question says could happen is what connecting the names does."""
        cases = [
            ({}, {}, {}, "they could clash", "CONTRADICTION"),
            (dict(unless=["a"]), dict(when={"not": "a"}), {}, "they could clash", "CONTRADICTION"),
            ({}, dict(when="a"), {}, "one could limit the other, which is a note", "VERIFIED"),
            ({}, dict(unless=["a"]), {}, "the result could be AMBIGUOUS", "AMBIGUOUS"),
            (dict(modality="may"), {}, {}, "the result could be AMBIGUOUS", "AMBIGUOUS"),
            (dict(when={"after": "e", "until": "1 year"}),
             dict(when={"after": "e", "from": "365 days"}), {}, "the result could be AMBIGUOUS",
             "AMBIGUOUS"),
            (dict(when="a"), dict(when="b"), {"id": "F1", "holds": {"not": {"all": ["a", "b"]}},
                                              "basis": {"assumption": "A1"}},
             "the result could be AMBIGUOUS", "AMBIGUOUS")]
        for first, second, fact, text_, status in cases:
            with self.subTest(first=first, second=second):
                def change(raw, related=False):
                    raw["conditions"], raw["events"] = {"a": "a", "b": "b"}, {"e": "e"}
                    cite = {"segment": "PP-001", "quote": raw["rules"][0]["quote"]}
                    raw["data"] = {"name": {"label": "name"}, "email": {"label": "email"}}
                    if related:
                        raw["data"]["email"].update(is_a="name", basis=cite)
                    raw["rules"] = [dict(raw["rules"][0], data="email"),
                                    dict(raw["rules"][1], modality="must_not", data="name")]
                    for rule, more in zip(raw["rules"], (first, second)):
                        rule.pop("when", None)
                        rule.pop("data_scope", None)
                        rule.update(more)
                    if fact:
                        raw["assumptions"], raw["facts"] = {"A1": "assumed"}, [fact]
                result, _ = self.verify("01-direct-contradiction", change)
                self.assertEqual([i["if_related"] for i in result["leads"]], [text_])
                result, _ = self.verify("01-direct-contradiction", lambda r: change(r, True))
                self.assertEqual(result["status"], status)

    def test_the_report_stays_short(self):
        """details.md may grow with the documents, report.md may not."""
        def many(raw):
            raw["data"] = {"d%d" % i: {"label": "thing %d" % i} for i in range(40)}
            raw["rules"] = [dict(raw["rules"][0], id="R%d" % i, data="d%d" % i, when="always")
                            for i in range(1, 20)] + [
                dict(raw["rules"][1], id="R%d" % i, data="d%d" % i, modality="must_not")
                for i in range(20, 39)]
            for rule in raw["rules"]:
                rule.pop("data_scope", None)
        folder = self.case("01-direct-contradiction")
        self.edit(folder, many)
        self.assertEqual(cli("check", folder)[0], 0)
        with open(os.path.join(folder, "report.md"), encoding="utf-8") as handle:
            short = handle.read()
        with open(os.path.join(folder, "details.md"), encoding="utf-8") as handle:
            full = handle.read()
        self.assertEqual(short.count("Does “thing"), report.SHOWN)
        self.assertEqual(full.count("Does “thing"), 19 * 19)
        self.assertIn("346 more are in `details.md`", short)
        _, out, _ = cli("validate", folder)
        self.assertEqual(out.count("Does “thing"), policylean.QUESTIONS)
        self.assertIn("341 more: validate --all", out)
        self.assertEqual(cli("validate", "--all", folder)[1].count("Does “thing"), 19 * 19)

    def test_the_headline_says_how_much_was_checked(self):
        result, page = self.verify("07-ambiguous-policy")
        e = result["extent"]
        self.assertEqual(e["segments"], len(result["coverage"]))
        self.assertIn("**What was checked:** %d rule" % e["rules"], page)
        self.assertIn("Ambiguous: 1 (", page)
        self.assertIn("Not (fully) accounted for: 0 (", page)
        _, page = self.verify("07-ambiguous-policy", lambda raw: raw["set_aside"].clear())
        self.assertIn("Not (fully) accounted for: 1 (", page)
        self.assertIn("is not accounted for: “", page)

    def test_observations_are_shown_but_prove_nothing(self):
        note = {"note": "Cites <b>Article 6</b>, which is about something else.",
                "sources": [{"segment": "PP-002", "quote": "We do not collect"}]}
        with mock.patch.object(report, "safe", lambda t: "<safe>"):  # every part goes through it
            _, page = self.verify("01-direct-contradiction",
                                  lambda raw: raw.update(observations=[note]))
        self.assertIn("- <safe>\n  - PP-002: “<safe>”", page)
        plain, _ = self.verify("01-direct-contradiction")
        result, page = self.verify("01-direct-contradiction",
                                   lambda raw: raw.update(observations=[note]))
        self.assertEqual(result["status"], plain["status"])
        self.assertEqual(result["checks"], plain["checks"])
        self.assertEqual(result["coverage"], plain["coverage"])  # a note accounts for nothing
        self.assertIn("## Noticed while reading", page)
        self.assertIn("Cites \\<b\\>Article 6", page)
        self.assertEqual(report.shorten("<b>" + "x" * 200), "\\<b\\>" + "x" * 157 + " …")
        folder = self.case("01-direct-contradiction")
        for wrong in (dict(note, sources=[]), dict(note, note=" "), dict(note, sources=[
                {"segment": "PP-002", "quote": "We sell"}]), dict(note, status="VERIFIED"), 5):
            with self.subTest(wrong=wrong), self.assertRaises(InputError):
                ir.load(self.edit(folder, lambda raw: raw.update(observations=[wrong])))

    def test_dates_and_definitions_are_not_hints(self):
        self.assertIsNone(review.NORMATIVE.search("‘회원’이란 가입한 사람을 말합니다."))
        self.assertIsNone(review.NORMATIVE.search("시행일: 2018년"))
        self.assertIsNone(review.NORMATIVE.search("시행일: 2026년 11월 30일"))
        self.assertTrue(review.NORMATIVE.search("개인정보를 보관합니다."))
        self.assertTrue(review.NORMATIVE.search("보관 기간 3년"))
        self.assertEqual(review.NUMBER.findall("2026년 12월 7일부터 90일간, 3년"), ["90", "3"])

    def test_questions_that_are_too_large(self):
        def grow(raw):
            raw["conditions"] = {"c%d" % i: "Condition %d" % i for i in range(14)}
            base = raw["rules"][1]
            raw["rules"] = [raw["rules"][0]] + [
                dict(base, id="R%d" % (i + 2), when={"all": ["c%d" % i, "c%d" % (i + 1)]})
                for i in range(13)]
        result, _ = self.verify("01-direct-contradiction", grow)
        self.assertEqual(result["status"], "UNVERIFIED")
        why = next(c["detail"] for c in result["checks"] if c["kind"] == "demand")
        for part in (engine.TOO_LARGE, "14 conditions and events", "16,384 situations",
                     "limit: 4,096", "R1, R2, R3", "“Condition 13”"):
            self.assertIn(part, why)

        def explicit(raw):
            grow(raw)
            raw["rules"][0]["when"] = "always"
        result, _ = self.verify("01-direct-contradiction", explicit)
        self.assertEqual(result["status"], "CONTRADICTION")  # a witness is enough
        self.assertIn("; there may be more clashes", result["reasons"][0])

        def general(raw):
            grow(raw)
            raw["rules"][0].pop("when", None)
            raw["set_aside"] = [{"segment": "PP-001", "kind": "ambiguous", "reason": "vague"}]
        result, page = self.verify("01-direct-contradiction", general)
        why = next(c["detail"] for c in result["checks"] if c["kind"] == "demand")
        self.assertIn("A clash with R", why)
        self.assertEqual(result["status"], "AMBIGUOUS")
        self.assertNotIn("do not clash", page)
        self.assertIn("was not decided completely", page)

        def late(raw):  # only the last rule clashes with the first
            grow(raw)
            raw["rules"][0]["when"] = {"not": "c0"}
            for rule in raw["rules"][1:]:
                rule["when"]["all"].append("c0")
            raw["rules"][-1]["when"] = {"not": "c0"}
        result, _ = self.verify("01-direct-contradiction", late)
        self.assertEqual(result["status"], "CONTRADICTION")

    def test_facts_limit_causes_and_extent(self):
        """Neither a cause nor a period may be named that the facts exclude."""
        def change(raw):
            cite = {"segment": "PP-001", "quote": raw["rules"][0]["quote"]}
            raw["conditions"], raw["events"] = {"a": "a", "b": "b"}, {"e": "closure"}
            stop = dict(raw["rules"][1], modality="must_not")
            raw["facts"] = [
                {"id": "F1", "holds": {"not": "b"}, "basis": cite},
                {"id": "F2", "holds": {"not": {"after": "e", "from": "60 days"}}, "basis": cite}]
            raw["rules"] = [
                dict(raw["rules"][0], when={"after": "e", "until": "90 days"}),
                dict(stop, when={"after": "e", "from": "10 days", "until": "20 days"}),
                dict(stop, id="R3", when={"after": "e", "from": "20 days"}),
                dict(stop, id="R4", when={"all": ["b", {"after": "e"}]})]
        result, _ = self.verify("01-direct-contradiction", change)
        check = next(c for c in result["checks"] if c["kind"] == "demand")
        self.assertEqual(sorted(check["blocked_by"] + check["also_blocked_by"]), ["R2", "R3"])
        self.assertEqual(check["extent_hours"], {"e": [240, 1440]})

    def variant_too_large(self, raw, keep="1 year", first=()):
        """The standard reading has 4096 situations, the one with long months more."""
        raw["conditions"] = {"c%d" % i: "Condition %d" % i for i in range(10)}
        raw["events"] = {"closure": "closure"}
        raw["purposes"] = {"m": {"label": "marketing"}}
        stop = dict(raw["rules"][1], modality="must_not")
        late = {"after": "closure", "from": "365 days"}
        raw["rules"] = [
            dict(raw["rules"][0], modality="must", when={"after": "closure", "until": keep}),
            dict(stop, id="R2", purpose="m", when={"all": ["c0", "c1", late]}),
            dict(stop, id="R3", purpose={"all_except": ["m"]}, when={
                "all": ["c2", "c3", "c4", "c5", {"after": "closure", "from": "30 days"}]}),
            dict(stop, id="R4", purpose="m", when={"all": ["c6", "c7", "c8", "c9"] + list(first)})]

    def test_a_proved_clash_survives_an_undecided_variant(self):
        result, _ = self.verify("01-direct-contradiction", self.variant_too_large)
        self.assertEqual(result["status"], "CONTRADICTION", result["reasons"])
        self.assertIn("ConflictIn", "".join(t["statement"] for t in result["theorems"]))
        self.assertEqual(result["reasons"][0], "R1 conflicts with R3, R4.")
        # If the clash is not there in the other reading, or not known to be, say so.
        with mock.patch.object(engine.Run, "same_clash", lambda *a: None):
            result, _ = self.verify("01-direct-contradiction", self.variant_too_large)
        self.assertEqual(result["status"], "AMBIGUOUS")
        self.assertIn("if months are counted long was not decided", result["reasons"][0])

    def test_an_undecided_variant_withholds_verified(self):
        def harmless(raw):
            self.variant_too_large(raw)
            raw["rules"][2]["when"]["all"].append({"not": "c2"})
            raw["rules"][3]["when"]["all"].append({"not": "c6"})
        result, _ = self.verify("01-direct-contradiction", harmless)
        check = next(c for c in result["checks"] if c["kind"] == "demand")
        self.assertEqual(check["status"], "UNVERIFIED")
        self.assertTrue(check["detail"].startswith(engine.TOO_LARGE))
        self.assertIn("if months are counted long", check["detail"])
        self.assertEqual(result["status"], "UNVERIFIED")

    def test_the_rule_that_makes_a_statement_impossible_is_the_one_named(self):
        def listed(raw, second):
            raw["conditions"] = {"consent": "consent"}
            raw["data"] = {"email": {"label": "email"}, "name": {"label": "name"}}
            stop = dict(raw["rules"][1], modality="must_not")
            raw["rules"] = [dict(raw["rules"][0], data=["email", "name"], data_scope="each"),
                            dict(stop, id="R2", data="email", **second),
                            dict(stop, id="R3", data="name")]
            for rule in raw["rules"]:
                rule.pop("when", None)
        for second, named in (({"unless": ["consent"]}, "R3"), ({}, "R2, R3")):
            with self.subTest(named=named):
                result, _ = self.verify("01-direct-contradiction", lambda r: listed(r, second))
                self.assertEqual(result["reasons"][0], "R1 conflicts with %s." % named)
                together = next(c for c in result["checks"] if c["kind"] == "all rules together")
                self.assertLessEqual(set(together["subject"]), {"R1"} | set(named.split(", ")))

    def test_large_conditions_count_as_work(self):
        """They used to pass the limits and stop Lean, which hid every other result."""
        def heavy(raw):
            rng = random.Random(5)
            raw["conditions"] = {"c%d" % i: "Condition %d" % i for i in range(12)}
            raw["data"]["other"] = {"label": "something else"}
            pick = lambda: {"not": "c%d" % rng.randrange(12)} if rng.random() < .5 else (
                "c%d" % rng.randrange(12))
            keep, stop = raw["rules"][0], dict(raw["rules"][1], modality="must_not")
            raw["purposes"] = {"m": {"label": "marketing"}}
            raw["rules"] = [dict(keep, when="c0")] + [dict(
                stop, id="R%d" % i, purpose="m", when={"any": [
                    {"all": [pick() for _ in range(4)]} for _ in range(5)]}) for i in range(2, 27)]
            raw["rules"] += [dict(keep, id="R27", data="other", when="c0"),
                             dict(stop, id="R28", data="other", when="c0")]
        result, _ = self.verify("01-direct-contradiction", heavy)
        self.assertEqual(result["integrity"]["problems"], [])
        self.assertEqual(result["status"], "CONTRADICTION")
        self.assertEqual(result["reasons"][0], "R27 conflicts with R28.")
        self.assertIn("parts of conditions", "".join(result["reasons"]))

    def test_the_total_work_is_limited_too(self):
        def several(raw):
            raw["data"].update({"d%d" % i: {"label": "thing %d" % i} for i in range(4)})
            keep, stop = raw["rules"][0], dict(raw["rules"][1], modality="must_not")
            raw["conditions"] = {"a": "a", "b": "b"}
            raw["rules"] = [r for i in range(4) for r in (
                dict(keep, id="R%d" % (2 * i + 1), data="d%d" % i, when="a"),
                dict(stop, id="R%d" % (2 * i + 2), data="d%d" % i, when="b"))]
        with mock.patch.object(solve, "TOTAL_WORK", 1500):
            result, _ = self.verify("01-direct-contradiction", several)
        states = [c["detail"] for c in result["checks"] if c["kind"] == "demand"]
        self.assertIn("used up the work", states[-1])
        self.assertNotIn("used up the work", states[0])

    def test_unsupported_passages_are_quoted_exceptions_first(self):
        _, page = self.verify("07-ambiguous-policy", lambda raw: raw["set_aside"][0].update(
            kind="unsupported", reason="no <b>number</b>"))
        self.assertIn("cannot be expressed: “", page)
        self.assertIn("no \\<b\\>number", page)

    def test_everything_untrusted_is_escaped(self):
        self.assertEqual(report.safe("$x$"), "\\$x\\$")
        nasty = "a|b`c`*d*_e_[f](g)<h>#i!~~j~~&amp;\u202e\x1b[31m https://x.y @user"
        shown = report.safe(nasty)
        for char in "|`*_[]<>#!~&@":
            self.assertNotRegex(shown, r"(?<!\\)\%s" % char)
        self.assertNotIn("\u202e", shown)
        self.assertNotIn("\x1b", shown)
        self.assertNotIn("https://", shown)


class Calendar(unittest.TestCase):
    def test_bounds_contain_every_real_month_count(self):
        self.assertEqual(ir.month_days(1), (28, 31))
        self.assertEqual(ir.month_days(6), (181, 184))
        self.assertEqual(ir.month_days(12), (365, 366))
        for months in list(range(1, 25)) + [36, 60, 120, 600]:
            d = ir.Duration("%d months" % months)
            for year in range(1999, 2005):
                for month in range(1, 13):
                    start = datetime.date(year, month, 1)
                    total = year * 12 + month - 1 + months
                    end = datetime.date(total // 12, total % 12 + 1, 1)
                    hours = (end - start).days * 24
                    self.assertLessEqual(d.ticks("short"), hours)
                    self.assertGreaterEqual(d.ticks("long"), hours)


def plain_answers(policy):
    """What references/schema.md says about every demand and permission, by brute
    force. Shares no code with solve.py. None if no situation is admissible."""
    conds, cuts = list(policy.conditions), {e: {0} for e in policy.events}

    def collect(c):
        if c[0] == "since":
            cuts[c[1]].update(d.ticks("nominal") for d in c[2:] if d is not None)
        elif c[0] in ("not", "and", "or"):
            for part in c[1:]:
                collect(part)

    def true(c, s):
        if c[0] == "always":
            return True
        if c[0] == "fact":
            return s[c[1]]
        if c[0] == "since":
            t = s[c[1]]
            return t is not None and t >= c[2].ticks("nominal") and (
                c[3] is None or t < c[3].ticks("nominal"))
        if c[0] == "not":
            return not true(c[1], s)
        return (all if c[0] == "and" else any)(true(p, s) for p in c[1:])

    for c in [f["cond"] for f in policy.facts] + [
            c for r in policy.rules for c in [r["when"]] + r["unless"]]:
        collect(c)
    names = conds + list(cuts)
    every = [dict(zip(names, values)) for values in itertools.product(
        *([[False, True]] * len(conds) + [[None] + sorted(cuts[e]) for e in cuts]))]
    default = every[0]
    possible = [s for s in every if all(true(f["cond"], s) for f in policy.facts)]
    if not possible:
        return None
    dims = [d for d, _ in ir.DIMENSIONS]

    def on(rule, s):
        return true(rule["when"], s) and not any(true(u, s) for u in rule["unless"])

    def about(rule, act):
        return all(a in rule["select"][d]["atoms"] for d, a in zip(dims, act))

    def applies(rule, act, s):
        return about(rule, act) and on(rule, s) and not any(
            about(q, act) and on(q, s) for q in policy.rules
            if rule["id"] in [o["rule"] for o in q["overrides"]])

    def outcome(rule, against, s):
        """Per group: None if nothing is asked, else the ids blocking it or []."""
        out = []
        for parts in itertools.product(*(rule["select"][d]["parts"] for d in dims)):
            acts = [x for x in itertools.product(*parts) if applies(rule, x, s)]
            hits = [{r["id"] for r in against if applies(r, x, s)} for x in acts]
            # A cause is a rule without which some way of blocking all acts fails.
            out.append(None if not acts else set() if not all(hits) else {
                r for h in hits for r in h if causes(hits, r)})
        return out

    def causes(hits, r):
        """Is `r` in a set of rules that blocks everything, but not without `r`?"""
        ids = sorted(set().union(*hits))
        blocking = lambda chosen: all(h & chosen for h in hits)
        return any(blocking(set(chosen) | {r}) and not blocking(set(chosen))
                   for n in range(len(ids)) for chosen in itertools.combinations(
                       [i for i in ids if i != r], n))

    answers = {}
    for rule in policy.rules:
        if rule["modality"] in ir.EXCLUSIONS:
            continue
        against = [r for r in policy.rules if r["modality"] == "must_not" or (
            r["modality"] == "does_not" and rule["modality"] != "may")]
        table = [o for o in (outcome(rule, against, s) for s in possible) if any(
            g is not None for g in o)]
        blocked = [o for o in table if any(o)]
        if not blocked:
            answers[rule["id"]] = ("ok", False, False, False, set())
        elif not rule["unconditional"]:
            answers[rule["id"]] = ("blocked", False, False, False, set().union(
                *(g for o in blocked for g in o if g)))
        else:
            never = [g for g in zip(*table) if any(x is not None for x in g)
                     and not any(x == set() for x in g)]
            if never:  # the causes of every item that can never be had, not of one
                answers[rule["id"]] = ("blocked", True, False, False, set().union(
                    *(x for g in never for x in g if x)))
                continue
            flat = [r for r in against if r["when"] == ("always",)]
            firm = any(any(outcome(rule, flat, s)) for s in possible) or any(
                outcome(rule, against, default))
            answers[rule["id"]] = ("limited", False, firm, len(blocked) < len(table), set().union(
                *(g for o in blocked for g in o if g)))
    return answers


class Agreement(Work):
    """Random policies: the Python search and the Lean kernel must agree on
    every question, in both directions, or Lean rejects the generated file."""

    def random_policy(self, rng, general):
        """With `general`, mostly statements without a condition and exclusions
        with a simple one, where the finer distinctions matter."""
        cite = {"segment": "PP-001", "quote": "Any text."}
        conds, events = ["c0", "c1", "c2"], ["e0", "e1"]

        def cond(depth=0):
            if general and depth == 0:
                c = rng.choice(conds[:2])
                return rng.choice([c, c, {"not": c}, {"not": c}, {"after": "e0"}])
            kind = rng.choice(["fact", "fact", "after", "after", "not", "all", "any"]
                              if depth < 2 else ["fact", "after"])
            if kind == "fact":
                return rng.choice(conds)
            if kind == "after":
                out = {"after": rng.choice(events)}
                lo = rng.choice([0, 0, 10, 30])
                out["from"] = "%d days" % lo
                if rng.random() < 0.6:
                    out["until"] = "%d %s" % rng.choice([(lo + 5, "days"), (lo + 30, "days"),
                                                         (12, "months")])
                return out
            if kind == "not":
                return {"not": cond(depth + 1)}
            return {kind: [cond(depth + 1) for _ in range(rng.randint(1, 3))]}

        tree = {"p": {"label": "p"}, "q": {"label": "q", "is_a": "p", "basis": cite},
                "r": {"label": "r", "is_a": "p", "basis": cite}, "s": {"label": "s"}}
        if rng.random() < 0.5:
            tree["p"]["exhaustive"] = cite
        rules = []
        for i in range(rng.randint(2, 7)):
            modality = rng.choice(("does", "may", "must_not", "must_not", "must_not")
                                  if general else ir.MODALITIES)
            rule = dict(cite, id="R%d" % (i + 1), modality=modality, actor="a",
                        action=rng.choice(["store", "share", "sell"]),
                        data=rng.choice([None, "p", "q", "r", "s", ["q", "s"], ["q", "r"]]))
            if modality in ir.EXCLUSIONS:
                if rng.random() < 0.2:
                    rule["data"] = {"all_except": ["q"]}
            else:
                scopes = ["every", "some"] + ([] if rule["data"] is None else ["each"])
                rule["data_scope"] = rng.choice(scopes)
                if rule["data"] == "p" and rule["data_scope"] == "each" and rng.random() < 0.5:
                    rule["data"] = ["p", "q"]
            if rng.random() < 0.4:
                rule["purpose"] = rng.choice(["m", "n"])
                if modality not in ir.EXCLUSIONS:
                    rule["purpose_scope"] = "every" if i % 2 else rng.choice(["some", "every"])
            demand = modality not in ir.EXCLUSIONS
            if general and demand and rule["data"] == "p":
                rule.update(data=["q", "s"], data_scope="each")
            if rng.random() < ((0.1 if demand else 0.8) if general else 0.7):
                rule["when"] = cond()
            if rng.random() < 0.3:
                rule["unless"] = [cond() for _ in range(rng.randint(1, 2))]
            if i and i % 2 and rng.random() < (0.1 if general else 0.6):
                if modality not in ir.EXCLUSIONS:
                    rule["data_scope"] = "every"
                    if rule["data"] == ["p", "q"]:
                        rule["data"] = "p"
                rule["overrides"] = [{"rule": "R%d" % rng.randrange(1, i + 1, 2), "basis": cite}]
            rules.append(rule)
        facts = [{"id": "F%d" % (i + 1), "holds": cond(),
                  "basis": rng.choice([cite, {"assumption": "A1"}])}
                 for i in range(rng.choice([0, 0, 1, 2]))]
        if general and rng.random() < 0.2:  # one statement, each half with its own limit
            base = dict(cite, actor="a", action="store")
            rules[:] = [dict(base, id="R90", modality="does", data=["q", "s"], data_scope="each"),
                        dict(base, id="R91", modality="must_not", data="q", when=cond()),
                        dict(base, id="R92", modality="must_not", data="s", when=cond())] + [
                            r for r in rules if "overrides" not in r]
            facts.append({"id": "F9", "holds": {"any": ["c0", "c1"]}, "basis": cite})
        return {"actors": {"a": "a"},
                "actions": {"store": {"label": "store"}, "share": {"label": "share"},
                            "sell": {"label": "sell", "is_a": "share", "basis": cite}},
                "data": tree, "purposes": {"m": {"label": "m"}, "n": {"label": "n", "is_a": "m", "basis": cite}}, "assumptions": {"A1": "x"},
                "conditions": {c: c for c in conds}, "events": {e: e for e in events},
                "rules": rules, "facts": facts}

    SEED = int(os.environ.get("POLICYLEAN_SEED", "1"))
    COUNT = int(os.environ.get("POLICYLEAN_FUZZ", "40"))

    def policies(self, count, offset, general=False):
        source = os.path.join(self.tmp, "a.txt")
        with open(source, "w", encoding="utf-8") as handle:
            handle.write("Any text.")
        for i in range(offset, offset + count):
            rng = random.Random(self.SEED * 100000 + i)
            work = os.path.join(self.tmp, "w%d" % i)
            cli("init", "--doc", "PP=" + source, "--out", work)
            yield i, ir.load(self.edit(work, lambda raw: raw.update(
                self.random_policy(rng, general))))

    def test_random_classification(self):
        """Compare the search with a second implementation that follows the
        documentation and tries every situation and act."""
        seen = {}
        for i, policy in self.policies(25 * self.COUNT, 50000, True):
            model = Model(policy)
            expected = plain_answers(policy)
            for rule in model.rules:
                if rule["modality"] in ir.EXCLUSIONS or expected is None:
                    continue
                found = model.demand(
                    rule, model.bans if rule["modality"] == "may" else model.exclusions)
                actual = (found["status"], found["never"] is not None, found["firm"],
                          found["kept"] is not None, set(found["limiters"]))
                with self.subTest(i=i, seed=self.SEED, rule=rule["id"]):
                    self.assertEqual(actual, expected[rule["id"]])
                seen[actual[:4]] = seen.get(actual[:4], 0) + 1
        self.assertGreaterEqual(len(seen), 7, "the generator is too uniform: %s" % (seen,))

    def test_random_policies(self):
        seed, seen = self.SEED, set()
        for i, policy in itertools.chain(self.policies(self.COUNT - self.COUNT // 2, 0),
                                         self.policies(self.COUNT // 2, 20000, True)):
            with self.subTest(i=i, seed=seed):
                _, result, log = engine.verify(policy)
                self.assertEqual(result["integrity"]["problems"], [], log[-2000:])
                self.assertFalse(any(c["detail"].startswith(engine.TOO_LARGE)
                                     for c in result["checks"]))
                seen.add(result["status"])
        self.assertGreaterEqual(len(seen), 3, "the generator is too uniform: %s" % (seen,))


if __name__ == "__main__":
    unittest.main()
