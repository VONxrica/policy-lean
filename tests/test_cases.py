"""Run every case in tests/cases through Lean and compare with the expected
result, which was written down before the case was first run. Cases from
23 on were added after red-team findings and say what the finding demanded."""

import json
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))

from policylean_lib import engine, ir, report  # noqa: E402

CASES = os.path.join(HERE, "cases")
REPLAY = os.environ.get("POLICYLEAN_REPLAY") == "1"


class Cases(unittest.TestCase):
    maxDiff = None


def make(name):
    def test(self):
        folder = os.path.join(CASES, name)
        with open(os.path.join(folder, "expected.json"), encoding="utf-8") as handle:
            expected = json.load(handle)
        policy = ir.load(os.path.join(folder, "policy.json"))
        source, result, log = engine.verify(policy, replay=REPLAY)
        self.assertEqual(result["integrity"]["problems"], [], log)
        self.assertEqual(result["status"], expected["status"], result["reasons"])
        actual = {}
        for check in result["checks"]:
            key = check["kind"]
            if key != "all rules together":
                key += " " + ",".join(check["subject"])
            actual[key] = check["status"]
            if key == "all rules together" and "scope" in check:
                self.assertEqual(check["scope"], expected.get("scope"))
        self.assertEqual({k: actual.get(k) for k in expected["checks"]}, expected["checks"])
        self.assertTrue(all(t["axioms"] is not None for t in result["theorems"]))
        for check in result["checks"]:
            self.assertTrue(check["theorems"], "a status without a theorem: %s" % check)
        self.assertIn(result["status"], report.render(policy, result))
        self.assertIn("## Coverage of the source", report.details(policy, result))
    return test


for _name in sorted(os.listdir(CASES)):
    if os.path.isdir(os.path.join(CASES, _name)):
        setattr(Cases, "test_" + _name.replace("-", "_"), make(_name))


if __name__ == "__main__":
    unittest.main()
