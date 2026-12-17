"""Run Lean and decide whether its output can be believed."""

import hashlib
import os
import re
import shutil
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CORE = os.path.join(ROOT, "lean")
CORE_FILES = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "PolicyLean.lean",
              "PolicyLean/Semantics.lean", "PolicyLean/Decision.lean")
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Second line of defence; `#print axioms` below is the one that matters.
BANNED = re.compile(
    r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|opaque|extern|implemented_by|partial"
    r"|run_cmd|run_tac|run_elab|initialize|elab|macro|macro_rules|syntax|notation|csimp"
    r"|reduceBool|ofReduceBool|trustCompiler)\b|skipKernelTC|#eval|\+native")
VERSION = re.compile(r"Lean \(version ([0-9]+\.[0-9]+\.[0-9]+(?:-[\w.]+)?), [\w.-]+, "
                     r"commit [0-9a-f]+, \w+\)\Z")
# Steps stop a proof at the same point on every machine, so they are the limit
# that decides (set in the generated file, see emit.py). Memory depends on the
# machine; this limit is above what the steps allow and only protects the user.
MAX_MEMORY_MB = 6144
TOO_COSTLY = ("This is a limit of the tool and says nothing about the policy. Check fewer "
              "documents at a time, or see \"When Lean stops early\" in references/verification.md.")
ERROR_LINE = re.compile(r"^Policy\.lean:(\d+):\d+: error(?:\([\w.]+\))?: (.*(?:\n(?!Policy\.lean:|').*)*)", re.M)
AXIOM_LINE = re.compile(
    r"'Generated\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


class ToolchainError(Exception):
    pass


def tool(name):
    found = shutil.which(name)
    if found:
        return found
    home = os.environ.get("ELAN_HOME") or os.path.join(os.path.expanduser("~"), ".elan")
    path = os.path.join(home, "bin", name)
    if os.access(path, os.X_OK):
        return path
    raise ToolchainError(
        "%s was not found. Install elan (https://github.com/leanprover/elan); it fetches the "
        "version pinned in lean/lean-toolchain." % name)


def run(args, timeout, extra_env=None, cwd=CORE):
    keep = ("PATH", "HOME", "ELAN_HOME", "TMPDIR", "LANG", "LC_ALL")
    env = {k: os.environ[k] for k in keep if k in os.environ}
    env.update(extra_env or {})
    try:
        done = subprocess.run(args, cwd=cwd, env=env, timeout=timeout, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    except subprocess.TimeoutExpired:
        raise ToolchainError("%s exceeded %d seconds" % (os.path.basename(args[0]), timeout))
    except OSError as error:
        raise ToolchainError("cannot run %s: %s" % (args[0], error))
    return done.returncode, done.stdout.decode("utf-8", "replace")


def strip_comments(source):
    """Remove (nested) block comments and line comments."""
    out, depth, i = [], 0, 0
    while i < len(source):
        pair = source[i:i + 2]
        if pair == "/-":
            depth, i = depth + 1, i + 2
        elif pair == "-/" and depth:
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif pair == "--":
            while i < len(source) and source[i] != "\n":
                i += 1
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def core_digests():
    out = {}
    for name in CORE_FILES:
        with open(os.path.join(CORE, name), "rb") as handle:
            out[name] = hashlib.sha256(handle.read()).hexdigest()
    return out


def core_problems():
    """Differences between the Lean core on disk and the released one."""
    with open(os.path.join(CORE, "SHA256SUMS"), encoding="utf-8") as handle:
        pinned = dict(reversed(line.split()) for line in handle if line.strip())
    actual = core_digests()
    problems = ["lean/%s differs from the released version" % n
                for n in CORE_FILES if pinned.get(n) != actual[n]]
    for name in CORE_FILES:
        if name.endswith(".lean"):
            with open(os.path.join(CORE, name), encoding="utf-8") as handle:
                word = BANNED.search(strip_comments(handle.read()))
            if word:
                problems.append("lean/%s contains %r" % (name, word.group(0)))
    return problems


def build_core(work, timeout, fresh):
    """Compile the Lean core and return the library path. `fresh` builds from
    the sources in a new directory, ignoring anything compiled earlier."""
    place = CORE
    if fresh or not os.access(CORE, os.W_OK):
        place = os.path.join(work, "core")
        for name in CORE_FILES:
            target = os.path.join(place, name)
            os.makedirs(os.path.dirname(target), exist_ok=True)
            shutil.copyfile(os.path.join(CORE, name), target)
    code, output = run([tool("lake"), "build", "--rehash"], timeout, cwd=place)
    if code:
        raise ToolchainError("building the Lean core failed:\n" + output[-3000:])
    return os.path.join(place, ".lake", "build", "lib", "lean")


def pinned_version():
    with open(os.path.join(CORE, "lean-toolchain"), encoding="utf-8") as handle:
        return handle.read().strip().rpartition(":v")[2]


def is_pinned(text):
    version = VERSION.match(text)
    return bool(version) and version.group(1) == pinned_version()


def failures(source, code, output):
    """Say why Lean did not accept the generated file, and at which theorem."""
    lines, where = source.split("\n"), {"memory": [], "steps": [], "other": []}
    first = ""
    for number, message in ERROR_LINE.findall(output):
        if re.search(r"unknown (identifier|constant)", message, re.I) and (
                where["memory"] or where["steps"] or where["other"]):
            continue  # uses a theorem that failed and has its own error
        kind = ("memory" if "excessive memory" in message else
                "steps" if "deterministic) timeout" in message
                or "deterministic timeout" in message else "other")
        above = (re.match(r"(?:theorem|def) (\w+)", line)
                 for line in reversed(lines[:int(number)]))
        name = next((m.group(1) for m in above if m), "line " + number)
        if name not in where[kind]:
            where[kind].append(name)
        if kind == "other" and not first:
            first = " ".join(message.split())[:200]
    out = []
    if where["memory"]:
        out.append("Lean ran out of memory (limit %d MB) at %s. %s" % (
            MAX_MEMORY_MB, ", ".join(where["memory"]), TOO_COSTLY))
    if where["steps"]:
        out.append("Lean reached its step limit at %s. %s" % (
            ", ".join(where["steps"]), TOO_COSTLY))
    broken = where["memory"] or any("def %s " % n in source for n in where["steps"])
    if where["other"] and broken:  # what uses a missing definition fails too
        out[-1] += " It also reported errors at %s, perhaps only as a consequence." % (
            ", ".join(where["other"]))
    elif where["other"]:
        out.append("Lean rejected %s: %s (see lean.log). This is a fault in PolicyLean, not a "
                   "finding about the policy; please report it." % (
                       ", ".join(where["other"]), first))
    if not out and ("excessive memory" in output or "out of memory" in output or code in (-9, 137)):
        out.append("Lean was stopped, most likely because memory ran out. " + TOO_COSTLY)
    return out or ["Lean rejected the generated file with exit code %d (see lean.log)" % code]


def check(source, expected, replay=False, timeout=600, fresh=False):
    """Compile `source` and audit it. Returns a dict; `problems` is empty only
    if every expected theorem was accepted on standard axioms alone."""
    result = {"problems": core_problems(), "axioms": {}, "version": None, "log": "",
              "replayed": False}
    word = BANNED.search(strip_comments(source))
    if word:
        result["problems"].append("generated file contains %r" % word.group(0))
    lean = tool("lean")
    with tempfile.TemporaryDirectory(prefix="policylean-") as work:
        library = build_core(work, timeout, fresh)
        result["version"] = (run([lean, "--version"], 60)[1].strip().splitlines() or [""])[-1]
        if not is_pinned(result["version"]):
            result["problems"].append("Lean %s is required, found: %s" % (
                pinned_version(), result["version"][:80]))
        work = os.path.realpath(work)
        path = os.path.join(work, "Policy.lean")
        with open(path, "w", encoding="utf-8") as handle:
            handle.write(source)
        code, output = run(
            [lean, "-DElab.async=false", "-M", str(MAX_MEMORY_MB), "-R", work,
             "-o", os.path.join(work, "Policy.olean"), path],
            timeout, {"LEAN_PATH": library})
        output = output.replace(work + os.sep, "")
        result["log"] = output
        if code or re.search(r"\berror\b", output):
            # What follows from the failure is not worth a line of its own.
            result["problems"] += failures(source, code, output)
            return result
        if replay:
            binaries = os.path.join(
                run([lean, "--print-prefix"], 60)[1].strip().splitlines()[-1], "bin")
            code, log = run(
                [os.path.join(binaries, "leanchecker"), "PolicyLean.Semantics",
                 "PolicyLean.Decision", "Policy"], timeout,
                {"LEAN_PATH": library + os.pathsep + work,
                 "PATH": binaries + os.pathsep + os.environ.get("PATH", "")})
            result["log"] += "\nleanchecker: exit %d\n%s" % (code, log)
            result["replayed"] = code == 0
            if code:
                result["problems"].append("leanchecker rejected the compiled file")
    for name, axioms in AXIOM_LINE.findall(output):
        result["axioms"][name] = sorted(a.strip() for a in axioms.split(",") if a.strip())
    silent = [n for n in expected if n not in result["axioms"]]
    if silent:
        result["problems"].append("no axiom report for " + ", ".join(silent))
    for name in expected:
        if name in result["axioms"] and not (
                set(result["axioms"][name]) <= STANDARD_AXIOMS):
            result["problems"].append("theorem %s depends on non-standard axioms %s" % (
                name, ", ".join(result["axioms"][name])))
    return result

