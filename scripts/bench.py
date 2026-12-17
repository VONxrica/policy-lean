#!/usr/bin/env python3
"""Time and memory of `check` on synthetic policies of fixed shape (no real text).

Usage: python3 scripts/bench.py [NAME ...]

The policies are generated from fixed seeds, so every machine gets the same ones. Statuses
and sizes must be equal everywhere; seconds and megabytes are those of your machine.
"""
import json
import os
import random
import resource
import subprocess
import sys
import tempfile
import time
from pathlib import Path

CLI = Path(__file__).resolve().parent / "policylean.py"


def dense(things, conditions, bans):
    """One statement about things x things acts against bans that each cover a random half."""
    rng = random.Random(1)
    data, purposes = (["%s%d" % (k, i) for i in range(things)] for k in "dp")
    rules = [dict(modality="does", data=data, data_scope="some", purpose=purposes,
                  purpose_scope="some", when="always")]
    for i in range(bans):
        some = [[x for x in names if rng.random() < .5] or names[:1] for names in (data, purposes)]
        if data[-1] in some[0] and purposes[-1] in some[1]:
            some[0] = [x for x in some[0] if x != data[-1]] or data[:1]
        rules.append(dict(modality="must_not", data=some[0], purpose=some[1],
                          when="c%d" % (i % conditions)))
    return dict(data={x: {"label": x} for x in data}, purposes={x: {"label": x} for x in purposes},
                conditions={"c%d" % i: "c%d" % i for i in range(conditions)}), rules


def wide(kinds, purposes, rules):
    """A document in which short rules meet long lists: the shape of the real ones."""
    rng = random.Random(3)
    data = ["d%d" % i for i in range(kinds)]
    goals = ["p%d" % i for i in range(purposes)]
    link = {"segment": "PP-001", "quote": "Rule 0."}
    out = []
    for i in range(rules):
        c, what = "c%d" % rng.randrange(8), [rng.choice(data)]
        if i % 4 == 0:
            rule = dict(modality="must_not", data=what,
                        when={"all": [c, {"after": "e%d" % (i % 2), "from": "%d days" % rng.choice((0, 30, 90))}]})
        else:
            rule = dict(modality=rng.choice(("does", "may", "must")), data=what,
                        when={"all": [{"not": c}, {"not": {"after": "e%d" % (i % 2)}}]})
            if i % 3 == 0:
                rule.update(purpose=rng.choice(goals))
        out.append(rule)
    return dict(data=dict({"all": {"label": "all"}}, **{x: {"label": x, "is_a": "all", "basis": link} for x in data}),
                purposes={x: {"label": x} for x in goals},
                conditions={"c%d" % i: "c%d" % i for i in range(8)}, events={"e0": "e0", "e1": "e1"}), out


CASES = {
    "small": (wide, 5, 5, 10),
    "medium": (wide, 60, 40, 80),
    "large": (wide, 120, 80, 220),
    "dense": (dense, 10, 8, 20),
    "just-over": (dense, 20, 8, 35),
    "over-limit": (dense, 40, 10, 60),
}


def write(work, vocabulary, rules):
    text = "\n\n".join("Rule %d." % i for i in range(len(rules) + 1)) + "\n"
    source = work.parent / "source.txt"
    source.write_text(text, encoding="utf-8")
    subprocess.run([sys.executable, str(CLI), "init", "--doc", "PP=%s" % source, "--out", str(work)],
                   check=True, stdout=subprocess.DEVNULL)
    path = work / "policy.json"
    policy = json.loads(path.read_text(encoding="utf-8"))
    policy.update(vocabulary, actors={"s": "service"}, actions={"store": {"label": "store"}})
    policy["rules"] = [dict(rule, id="R%d" % (i + 1), segment="PP-%03d" % (i + 2), quote="Rule %d." % (i + 1),
                            actor="s", action="store") for i, rule in enumerate(rules)]
    policy["set_aside"] = [{"segment": "PP-001", "kind": "non_normative", "reason": "filler"}]
    path.write_text(json.dumps(policy), encoding="utf-8")


def one(name):
    shape, *size = CASES[name]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "work"
        write(work, *shape(*size))
        start = time.time()
        run = subprocess.run([sys.executable, str(CLI), "check", str(work)],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
        seconds = time.time() - start
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        mb = peak // (1 << 20 if sys.platform == "darwin" else 1 << 10)
        report = work / "report.json"
        if not report.exists():
            sys.exit("%s: no report\n%s" % (name, run.stdout))
        result = json.loads(report.read_text(encoding="utf-8"))
        undecided = sum(c["status"] == "UNVERIFIED" for c in result["checks"])
        print("%-12s %5d %8d %10d   %-14s %7.1f %7d"
              % (name, len(json.loads((work / "policy.json").read_text(encoding="utf-8"))["rules"]), len(result["checks"]), undecided, result["status"], seconds, mb), flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--one"]:
        one(sys.argv[2])
    else:
        unknown = [n for n in sys.argv[1:] if n not in CASES]
        if unknown:
            sys.exit("unknown: %s (choose from %s)" % (", ".join(unknown), ", ".join(CASES)))
        subprocess.run(["lake", "build"], cwd=str(CLI.parent.parent / "lean"), check=True, stdout=subprocess.DEVNULL,
                       env=dict(os.environ, PATH=os.environ["PATH"] + os.pathsep + str(Path.home() / ".elan" / "bin")))
        print("%-12s %5s %8s %10s   %-14s %7s %7s" % ("case", "rules", "checks", "undecided", "status", "seconds", "MB"))
        for name in sys.argv[1:] or CASES:  # a process each: the peak is that of all children so far
            subprocess.run([sys.executable, os.path.abspath(__file__), "--one", name], check=True)
