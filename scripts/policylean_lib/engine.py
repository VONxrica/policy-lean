"""Turn a validated policy into questions, theorems and statuses."""

from . import SCHEMA, VERSION, lean
from .emit import Emitter, act, frame, optional, situation
from .ir import DIMENSIONS, EXCLUSIONS
from .report import in_general, safe
from .review import extent, hints, leads, near_misses, rests_on, unrelated
from .solve import MAX_SITUATIONS, MAX_WORK, Model
from .text import uncovered

VERIFIED, CONTRADICTION = "VERIFIED", "CONTRADICTION"
AMBIGUOUS, UNVERIFIED = "AMBIGUOUS", "UNVERIFIED"
TOO_LARGE = "Not decided"  # every explanation of an open question starts like this


def durations(policy):
    """event -> [has fixed-length durations, has calendar durations]"""
    out = {}

    def walk(cond):
        if cond[0] == "since":
            seen = out.setdefault(cond[1], [False, False])
            for d in cond[2:]:
                if d is not None:
                    seen[0] |= d.hours > 0
                    seen[1] |= d.months > 0
        elif cond[0] in ("not", "and", "or"):
            for part in cond[1:]:
                walk(part)

    for rule in policy.rules:
        for cond in [rule["when"]] + rule["unless"]:
            walk(cond)
    for fact in policy.facts:
        walk(fact["cond"])
    return out


def variants(policy):
    out = []
    assumed = [f for f in policy.facts if "assumption" in f["basis"]]
    text = "if %s %s left out, which the text does not state (%s)" % (
        ", ".join(f["id"] for f in assumed), "is" if len(assumed) == 1 else "are",
        ", ".join(sorted({f["basis"]["assumption"] for f in assumed})))
    if assumed:
        out.append(("text", text, "nominal", True))
    if any(fixed and calendar for fixed, calendar in durations(policy).values()):
        for length in ("short", "long"):
            label = "if months are counted " + length
            out.append((length, label, length, False))
            if assumed:
                out.append(("text_" + length, "%s and %s" % (text, label), length, True))
    return [(Model(policy, "policy_" + tag, calendar, text), tag, label)
            for tag, label, calendar, text in out]


def describe_situation(policy, s):
    """JSON description of a situation, by name."""
    conds, events = list(policy.conditions), list(policy.events)
    return {"holds": [conds[c] for c in sorted(s[0])],
            "hours_since": {events[e]: t for e, t in sorted(s[1].items()) if t is not None}}


class Run:
    def __init__(self, policy):
        self.policy = policy
        self.model = Model(policy)
        self.variants = variants(policy)
        self.out = Emitter(policy)
        self.checks = []

    def check(self, kind, subject, status, theorems, detail, **extra):
        item = {"kind": kind, "subject": subject, "status": status, "theorems": theorems,
                "detail": detail}
        item.update(extra)
        self.checks.append(item)
        return item

    def too_large(self, rules, model=None):
        """Say what made a question too large, so that the reader can act."""
        model = model or self.model
        rules = [model.by_id[r["id"]] for r in rules]
        frame = model.whole_frame(model.conditions(rules) if rules else [
            c for _, c in model.facts])
        count = model.count(frame)
        cost = model.cost(rules[0], rules[1:]) if rules else 1
        if count <= MAX_SITUATIONS and count * cost <= MAX_WORK:
            if rules and rules[0]["id"] in model.spent:
                return TOO_LARGE + (": the questions before this one used up the work allowed for "
                                    "one policy.")
            return TOO_LARGE + (": no situation was found that also satisfies all facts, and "
                                "there are too many to try all of them.")
        conds, events = list(self.policy.conditions.values()), list(self.policy.events.values())
        names = ["“%s”" % safe(conds[c]) for c in frame[0]]
        names += ["“%s” (%d time limits)" % (safe(events[e]), len(cuts)) if len(cuts) != 1 else
                  "“%s” (1 time limit)" % safe(events[e]) for e, cuts in frame[1]]
        text = TOO_LARGE + ": %s conditions and events meet in this question, which makes %s " \
            "situations" % (len(names), format(count, ","))
        if count <= MAX_SITUATIONS:
            text += ", each with %s acts, %d rules and %d parts of conditions (an estimated %s " \
                "steps; limit: %s)" % (format(rules[0]["size"], ","), len(rules),
                                       model.parts_seen(rules), format(count * cost, ","),
                                       format(MAX_WORK, ","))
        else:
            text += " (limit: %s)" % format(MAX_SITUATIONS, ",")
        if len(rules) > 1:
            text += ". They come from %s" % ", ".join(r["id"] for r in rules[:12])
            text += " and %d more rules" % (len(rules) - 12) if len(rules) > 12 else ""
        return text + ". Involved: %s." % "; ".join(names)

    def build(self):
        out, model = self.out, self.model
        # Answers first: which general statements are limited by other rules is
        # part of the definitions.
        self.answers = {}
        for variant in [model] + [v for v, _, _ in self.variants]:
            for rule in variant.rules:
                if rule["modality"] not in EXCLUSIONS:
                    against = variant.bans if rule["modality"] == "may" else variant.exclusions
                    answer = variant.demand(rule, against)
                    if answer["status"] == "unknown" and variant is not model:
                        answer = self.same_clash(variant, rule, against) or answer
                    self.answers[variant.name, rule["id"]] = answer
                    if answer["status"] == "limited":
                        variant.general.add(rule["id"])
        out.vocabulary()
        out.add("")
        out.model(model)
        for variant, tag, _ in self.variants:
            out.model(variant, "_" + tag)
        start = model.any_situation()
        if start["status"] == "none":
            out.theorem("no_situation", "NoSituation policy",
                        "noSituation_of_check %s" % frame(start["frame"]))
            self.check("facts", [f for f, _ in model.facts], UNVERIFIED, ["no_situation"],
                       "The facts contradict each other, so no situation is left to check. "
                       "Any result would be vacuous.")
            return out.finish()
        if start["status"] == "unknown":
            self.check("facts", [f for f, _ in model.facts], UNVERIFIED, [],
                       self.too_large([]))
            return out.finish()
        out.theorem("has_situation", "HasSituation policy",
                    "hasSituation_of_check %s" % situation(start["situation"]))
        self.reachability()
        for kind, modalities in (("demand", ("must", "does")), ("permission", ("may",))):
            for rule in model.rules:
                if rule["modality"] in modalities:
                    self.question(rule, kind)
        self.whole()
        return out.finish()

    def same_clash(self, variant, rule, against):
        """The clash of the standard reading, if it is one in this variant too."""
        found = self.answers[self.model.name, rule["id"]]
        at = found["situation"]
        if found["status"] == "blocked" and found["never"] is None and variant.admissible(at) and (
                variant.blocked_group(rule, against, at) is not None):
            return dict(found, frame=None, sampled=at)
        return None

    def reachability(self):
        out, model = self.out, self.model
        self.dead = set()
        for rule in model.rules:
            rid, name = rule["id"], "reach_" + rule["id"]
            found = model.reachable(rule)
            if found["status"] == "found":
                out.theorem(name, "RuleReachable policy %s" % rid, "reachable_of_check %s %s" % (
                    situation(found["situation"]), act(found["act"])))
                self.check("rule applies", [rid], VERIFIED, [name], "Applies in some situation.")
            elif found["status"] == "none":
                self.dead.add(rid)
                out.theorem(name, "RuleDead policy %s" % rid,
                            "dead_of_check %s" % frame(found["frame"]))
                self.check("rule applies", [rid], UNVERIFIED, [name],
                           "Never applies: its conditions cannot be met, or it is always "
                           "overridden. Nothing verified about it would mean anything.")
            else:
                self.check("rule applies", [rid], UNVERIFIED, [], self.too_large([rule] + [
                    q for q in model.rules if rid in q["overrides"] and model.overlap(rule, q)]))
        for rule, source in zip(model.rules, self.policy.rules):
            rid = rule["id"]
            for i, (compiled, cond) in enumerate(zip(rule["unless"], source["unless"])):
                name = "exception_%s_%d" % (rid, i + 1)
                lean_cond = out.cond(cond, model)
                found = model.exception(rule, compiled)
                self.branch("exception applies", [rid], name, found,
                            "ExceptionReachable policy %s %s" % (rid, lean_cond),
                            lambda f: "exceptionReachable_of_check " + situation(f["situation"]),
                            "ExceptionDead policy %s %s" % (rid, lean_cond),
                            "exceptionDead_of_check", "Exception %d of %s" % (i + 1, rid))
            for target in rule["overrides"]:
                found = model.override(rule, model.by_id[target])
                self.branch("exception applies", [rid, target],
                            "override_%s_%s" % (rid, target), found,
                            "OverrideReachable policy %s %s" % (rid, target),
                            lambda f: "overrideReachable_of_check %s %s" % (
                                situation(f["situation"]), act(f["act"])),
                            "OverrideDead policy %s %s" % (rid, target),
                            "overrideDead_of_check", "The precedence of %s over %s" % (rid, target))

    def branch(self, kind, subject, name, found, yes, proof, no, no_proof, label):
        if found["status"] == "found":
            self.out.theorem(name, yes, proof(found))
            self.check(kind, subject, VERIFIED, [name], label + " can apply.")
        elif found["status"] == "none":
            self.out.theorem(name, no, "%s %s" % (no_proof, frame(found["frame"])))
            self.check(kind, subject, UNVERIFIED, [name],
                       label + " can never apply, so it protects nothing.")
        else:
            self.check(kind, subject, UNVERIFIED, [], self.too_large(
                [self.model.by_id[r] for r in subject]))

    def question(self, rule, kind):
        """Can this demand always be met (this permission always be used)?"""
        rid, out = rule["id"], self.out
        good, bad, good_proof, bad_proof, some, some_proof, here, here_proof = {
            "demand": ("DemandPerformable", "DemandBlockedIn", "performable_of_check",
                       "blocked_of_check", "GeneralDemandMet", "met_of_check",
                       "DemandKeptIn", "kept_of_check"),
            "permission": ("PermissionUsable", "PermissionVoidIn", "usable_of_check",
                           "void_of_check", "GeneralPermissionUsable",
                           "somewhereUsable_of_check", "PermissionUsableIn",
                           "usableIn_of_check")}[kind]
        theorems, answers = [], []
        for model, tag, label in [(self.model, "", "")] + self.variants:
            suffix = "_" + tag if tag else ""
            found = self.answers[model.name, rid]
            answers.append((found, model, label))
            subject = "%s %s%s" % (model.name, rid, suffix)
            name = "%s_%s%s" % (kind, rid, suffix)
            if found["status"] == "ok":
                out.theorem(name, "%s %s" % (good, subject),
                            "%s %s" % (good_proof, frame(found["frame"])))
                theorems.append(name)
            if found["status"] in ("blocked", "limited"):
                at = situation(found["situation"])
                out.theorem(name, "%s %s %s" % (bad, subject, at), "%s %s" % (bad_proof, at))
                theorems.append(name)
            if found["status"] == "limited":
                out.theorem(name + "_met", "%s %s" % (some, subject), "%s %s %s" % (
                    some_proof, frame(found["frame"]), optional(found["met"])))
                theorems.append(name + "_met")
            if found["kept"]:
                at = situation(found["kept"])
                out.theorem(name + "_kept", "%s %s %s" % (here, subject, at), "%s %s %s" % (
                    here_proof, at, act(model.first_act(model.by_id[rid], found["kept"]))))
                theorems.append(name + "_kept")
            if found["status"] == "blocked" and found["never"] is not None and kind == "demand":
                out.theorem(name + "_never", "DemandNeverMet %s" % subject,
                            "neverMet_of_check %d %s %s" % (
                                found["never"], situation(found["situation"]),
                                frame(found["frame"])))
                theorems.append(name + "_never")
        nominal = answers[0][0]
        against = self.model.exclusions if kind == "demand" else self.model.bans
        opposing = [r["id"] for r in against if self.model.overlap(rule, r)]

        def verdict(found):
            return found["status"], found["firm"], found["kept"] is None

        undecided = [a for a in answers if a[0]["status"] == "unknown"]
        other = [a for a in answers[1:] if a not in undecided and verdict(a[0]) != verdict(nominal)]
        extra = {"opposing": opposing}
        shown = next((a for a in [answers[0]] + other if a[0]["situation"] is not None), None)
        if shown:
            found, model, label = shown
            rules = model.exclusions if kind == "demand" else model.bans
            mine = model.by_id[rid]
            extra["situation"] = describe_situation(self.policy, found["situation"])
            extra["blocked_by"] = model.core(mine, rules, found["situation"], found["never"])
            events = list(self.policy.events)
            extra["extent_hours"] = {events[e]: list(span) for e, span in sorted(
                model.extent(mine, rules, found["situation"], found["frame"]).items())}
            if other:
                extra["reading"] = label or "without that change"
            if mine["unconditional"] and found["limiters"]:
                extra["limited_by"] = found["limiters"]
            else:
                extra["also_blocked_by"] = [
                    r for r in found["limiters"] if r not in extra["blocked_by"]]
            extra["assumptions"] = self.assumptions_of(
                [rid] + (extra.get("limited_by") or extra["blocked_by"]))
            if found["kept"]:
                extra["kept_in"] = describe_situation(self.policy, found["kept"])
        by = ", ".join(extra.get("limited_by") or extra.get("blocked_by", []))
        used = "used" if kind == "permission" else "kept"
        if nominal["status"] == "unknown":
            status, detail = UNVERIFIED, self.too_large(self.around(rule))
            if nominal["sampled"]:
                detail += (" A clash with %s was found on the way, but not whether the statement "
                           "holds elsewhere." % ", ".join(
                               self.model.core(rule, against, nominal["sampled"])))
            if shown:
                detail += " It clashes with %s %s." % (by, shown[2])
        elif other:
            status = AMBIGUOUS
            # Name the simplest changes of reading that make a difference.
            single = [a[2] for a in other if " and " not in a[2]] or [a[2] for a in other]
            detail = "The answer depends on interpretation: it changes %s." % (
                ", or ".join(single))
        elif nominal["status"] == "blocked" and kind == "demand":
            status = CONTRADICTION
            detail = "Cannot be met in the situation below without breaking %s." % by
            if nominal["never"] is not None:
                detail = ("Can never be kept in full: at least one thing it states is excluded "
                          "wherever the statement applies (%s)." % by)
        elif nominal["status"] == "blocked":
            status = AMBIGUOUS
            detail = ("Permits something that the situation below forbids (%s). The text does "
                      "not say which one prevails." % by)
        elif nominal["status"] == "limited" and rule["modality"] == "must":
            status = AMBIGUOUS
            detail = ("A duty stated generally meets a limit (%s) and cannot be kept in the "
                      "situation below. The text does not say whether the duty is meant to have "
                      "that limit." % by)
        elif nominal["status"] == "limited" and nominal["firm"]:
            status = AMBIGUOUS
            detail = ("States generally what is excluded by default, not only in special cases "
                      "(%s). The text does not say whether the one limits the other or contradicts "
                      "it." % by)
        elif nominal["status"] == "limited" and nominal["kept"] is None:
            status = AMBIGUOUS
            detail = ("Read as a general statement with limits (%s): each part of it can be %s in "
                      "some situation, but no situation was found in which all of it can." % (
                          by, used))
        elif nominal["status"] == "limited":
            status = VERIFIED
            detail = ("Read as a general statement with limits (%s): it can be %s in some "
                      "situations, not in the one below." % (by, used))
        elif rid in self.dead:
            status, detail = UNVERIFIED, "Holds only because the rule never applies."
        elif not opposing:
            status, detail = VERIFIED, "No formalized rule opposes it."
        else:
            status = VERIFIED
            detail = "Compatible with %s in every situation." % ", ".join(opposing)
        if extra.get("also_blocked_by"):
            detail += " That is not the only clash: %s can stop it too." % ", ".join(
                extra["also_blocked_by"])
        if nominal["status"] == "blocked" and nominal["sampled"]:
            detail += (" This question was too large to search completely, so there may be more "
                       "clashes.")
            extra["incomplete"] = True
        if undecided and nominal["status"] != "unknown":
            # What was proved stays visible, but it is proved for one reading only.
            why = self.too_large(self.around(rule), undecided[0][1])
            labels = ", or ".join(a[2] for a in undecided)
            if status == VERIFIED:
                status, detail = UNVERIFIED, "%s Open %s; otherwise: %s" % (why, labels, detail)
            else:
                status = AMBIGUOUS
                detail += " Whether that is so %s was not decided. %s" % (labels, why)
        if kind == "permission" and status == VERIFIED:
            unused = [r["id"] for r in self.model.exclusions
                      if r["modality"] == "does_not" and self.model.overlap(rule, r)]
            if unused:
                detail += (" %s says it is not done at present, which a permission allows."
                           % ", ".join(unused))
        self.check(kind, [rid], status, theorems, detail, **extra)

    def around(self, rule):
        return [rule] + [r for r in self.model.relevant(rule) if r is not rule]

    def assumptions_of(self, rule_ids):
        """Assumptions that connect the named rules: their own, and those behind
        a link between a name one of them uses and a name below it that another
        one uses (or a closed list one of them depends on)."""
        rules = [r for r in self.policy.rules if r["id"] in rule_ids]
        used = {a for r in rules for a in r["assumptions"]}
        for dim, key in DIMENSIONS:
            nodes = self.policy.taxonomies[key]["nodes"]
            named = {n for r in rules for n in r["select"][dim]["names"]}
            for name in named:
                path, links = name, []
                while path is not None:
                    links.append(nodes[path]["basis"])
                    if nodes[path]["exhaustive"]:
                        used.update(a for k, a in nodes[path]["exhaustive"].items()
                                    if k == "assumption")
                    path = nodes[path]["is_a"]
                    if path in named:
                        used.update(b["assumption"] for b in links if "assumption" in b)
        # Facts only remove situations, so no conflict ever rests on one.
        return sorted(used, key=lambda a: int(a[1:]))

    def whole(self):
        out, model = self.out, self.model
        checks = {c["subject"][0]: c["status"] for c in self.checks if c["kind"] == "demand"}
        unsettled = AMBIGUOUS in checks.values() and CONTRADICTION not in checks.values()
        caveat = " This depends on how the text is read; see the rules marked AMBIGUOUS."
        strict = model.strict_demands()
        answers = {r["id"]: self.answers[model.name, r["id"]] for r in strict}
        blocked = sorted((r for r in strict if answers[r["id"]]["status"] == "blocked"),
                         key=lambda r: checks[r["id"]] != CONTRADICTION)
        everyone = [r["id"] for r in model.rules]
        if blocked:
            first = blocked[0]
            where = answers[first["id"]]["situation"]
            at = situation(where)
            core = [first["id"]] + model.core(first, model.exclusions, where,
                                              answers[first["id"]]["never"])
            ids = "[%s]" % ", ".join(r[1:] for r in core)
            out.theorem("conflict", "ConflictIn policy %s" % at,
                        "conflict_of_check %s %s" % (ids, at))
            out.theorem("conflict_core", "CoreConflictIn policy %s %s" % (ids, at),
                        "core_of_check %s %s" % (ids, at))
            theorems = ["conflict", "conflict_core"]
            more = "" if len(blocked) == 1 else " This is one clash of several; see the others."
            seen = model.somewhere([(frozenset(), {})])
            scope = "undetermined"
            if seen is not None:
                out.theorem("satisfiable_somewhere", "SatisfiableSomewhere policy",
                            "somewhere_of_check %s" % situation(seen))
                theorems.append("satisfiable_somewhere")
                scope = "some situations"
            else:
                for index, rule in enumerate(strict):
                    always = model.always_blocked(rule)
                    if always is not None:
                        out.theorem("never_satisfiable", "NeverSatisfiable policy",
                                    "never_of_check %d %s rfl %s" % (
                                        index, rule["id"], frame(always)))
                        theorems.append("never_satisfiable")
                        scope = "every situation"
                        break
            detail = {
                "some situations": "In the situation below these rules cannot all be kept. In "
                                   "some other situation all rules can%s." % (
                                       ", apart from the general statements" if model.general
                                       else ""),
                "every situation": "In the situation below these rules cannot all be kept, and "
                                   "there is no situation in which all rules can.",
                "undetermined": "In the situation below these rules cannot all be kept. Whether "
                                "all rules can be kept elsewhere was not determined."}[scope]
            detail += more
            if unsettled:
                self.check("all rules together", core, AMBIGUOUS, theorems, detail + caveat)
                return
            self.check("all rules together", core, CONTRADICTION, theorems, detail, scope=scope,
                       situation=describe_situation(self.policy, where))
        elif not model.rules:
            self.check("all rules together", [], UNVERIFIED, [], "No rule was formalized.")
        elif any(self.answers[model.name, r["id"]]["status"] == "unknown" for r in model.demands):
            self.check("all rules together", everyone, UNVERIFIED, [], TOO_LARGE + (
                ", because the question about %s is open." % ", ".join(
                    r["id"] for r in model.demands
                    if self.answers[model.name, r["id"]]["status"] == "unknown")))
        else:
            parts = ["demand_" + r["id"] for r in strict] + ["trivial"]
            out.theorem("fulfillable", "Fulfillable policy", "fulfillable_of_each [%s] rfl %s" % (
                ", ".join(r["id"] for r in strict),
                "⟨%s⟩" % ", ".join(parts) if strict else "trivial"), finish="")
            open_variants = [r["id"] for r in model.demands if any(
                self.answers[v.name, r["id"]]["status"] == "unknown" for v, _, _ in self.variants)]
            if open_variants and not unsettled:
                caveat = " For %s this was decided for the first reading only; see there." % (
                    ", ".join(open_variants))
            limited = [r for r in everyone if r in model.general]
            rest = [r for r in everyone if r not in limited]
            detail = "In every admissible situation some behaviour keeps all these rules."
            if limited:
                detail += (" Not included: %s, general %s that other rules limit."
                           % (", ".join(limited),
                              "statements" if len(limited) > 1 else "statement"))
            self.check("all rules together", rest,
                       AMBIGUOUS if unsettled else UNVERIFIED if open_variants else VERIFIED,
                       ["fulfillable"], detail + (caveat if unsettled or open_variants else ""))


def coverage(policy):
    """What the reading did with every segment of the source."""
    aside = {}
    for item in policy.set_aside:
        aside.setdefault(item["source"]["segment"], []).append(
            {"kind": item["kind"], "reason": item["reason"],
             "quote": None if item["whole"] else item["source"]["quote"]})
    rows = []
    for seg in policy.segments.values():
        spans = [s for claim in seg["claims"] for s in claim["spans"]]
        rest = uncovered(seg["text"], spans)
        owners = sorted({c["owner"] for c in seg["claims"]})
        kinds = {i["kind"] for i in aside.get(seg["id"], [])}
        status = ("omitted" if not owners else "partial" if rest else
                  "ambiguous" if "ambiguous" in kinds else
                  "unsupported" if "unsupported" in kinds else "accounted")
        rows.append({"segment": seg["id"], "text": " ".join(seg["text"].split()),
                     "used_by": owners, "missing": rest if owners else [], "status": status,
                     "set_aside": aside.get(seg["id"], [])})
    return rows


def some_of(names):
    """A long list is no headline; details.md has all of it."""
    if len(names) <= 12:
        return ", ".join(names)
    return "%s and %d more" % (", ".join(names[:10]), len(names) - 10)


def overall(checks, rows, problems):
    """One status for the whole document set, with the reasons for it."""
    reasons = []
    if problems:
        return UNVERIFIED, ["Proof integrity: " + p for p in problems]
    kinds = [(r["segment"], i["kind"]) for r in rows for i in r["set_aside"]]
    conflicts = [c for c in checks if c["kind"] == "demand" and c["status"] == CONTRADICTION]
    ambiguous = [c for c in checks if c["status"] == AMBIGUOUS]
    open_checks = [c for c in checks if c["status"] == UNVERIFIED]
    notes = ["%s: %s" % (", ".join(c["subject"]), in_general(c["detail"]))
             for c in checks if c["status"] == VERIFIED and "situation" in c]
    for c in conflicts:
        reasons.append("%s conflicts with %s%s%s." % (
            c["subject"][0], ", ".join(c.get("limited_by") or c["blocked_by"]),
            ", assuming " + ", ".join(c["assumptions"]) if c["assumptions"] else "",
            "; also with " + ", ".join(c["also_blocked_by"]) if c.get("also_blocked_by") else
            "; there may be more clashes" if c.get("incomplete") else ""))
    for c in ambiguous:
        if c["kind"] == "all rules together":
            continue  # repeats the rule behind it
        reasons.append("%s: %s" % (", ".join(c["subject"]), in_general(c["detail"])))
    unclear = [s for s, k in kinds if k == "ambiguous"]
    if unclear:
        reasons.append("Ambiguous wording in %s." % some_of(unclear))
    for c in open_checks:
        reasons.append("%s: %s" % (", ".join(c["subject"]) or c["kind"], c["detail"]))
    unsupported = [s for s, k in kinds if k == "unsupported"]
    if unsupported:
        reasons.append("Not expressible in this version: %s. They may contain exceptions to the "
                       "rules above." % some_of(unsupported))
    gaps = [r["segment"] for r in rows if r["status"] in ("omitted", "partial")]
    if gaps:
        reasons.append("Not (fully) formalized: %s." % some_of(gaps))
    if not conflicts and any(
            c["kind"] == "all rules together" and c["status"] == VERIFIED for c in checks):
        reasons.append("Apart from that, the formalized rules can all be kept together (proved).")
    if conflicts or ambiguous or open_checks or unclear or unsupported or gaps:
        reasons += notes
    if conflicts:
        return CONTRADICTION, reasons
    if ambiguous or unclear:
        return AMBIGUOUS, reasons
    if open_checks or unsupported or gaps:
        return UNVERIFIED, reasons
    return VERIFIED, ["Every segment is accounted for and every check was proved."] + notes


def generate(policy):
    """Lean source, theorems and provisional checks. Deterministic."""
    run = Run(policy)
    source = run.build()
    return source, run


def verify(policy, replay=False, timeout=600, fresh=False):
    source, run = generate(policy)
    expected = [t["name"] for t in run.out.theorems]
    try:
        result = lean.check(source, expected, replay=replay, timeout=timeout, fresh=fresh)
    except lean.ToolchainError as error:
        result = {"problems": ["Lean did not run: %s" % error], "axioms": {}, "version": None,
                  "log": str(error), "replayed": False}
    checks, rows = run.checks, coverage(policy)
    if result["problems"]:
        checks = [{"kind": c["kind"], "subject": c["subject"], "status": UNVERIFIED,
                   "theorems": [], "detail": "Not proved: see proof integrity."} for c in checks]
    status, reasons = overall(checks, rows, result["problems"])
    pairs = near_misses(policy, run.model)
    axioms = sorted({a for used in result["axioms"].values() for a in used})
    report = {
        "schema": SCHEMA, "policylean": VERSION, "status": status, "reasons": reasons,
        "documents": policy.documents, "checks": checks, "coverage": rows,
        "extent": extent(policy, rows), "rests_on": rests_on(policy),
        "observations": policy.observations,
        "leads": leads(policy, [run.model] + [v for v, _, _ in run.variants], pairs),
        "look_twice": [{"where": w, "why": y, "text": q} for w, y, q in hints(policy)],
        "unrelated": [{"dimension": d, "labels": names} for d, names in unrelated(policy)],
        "near_misses": [{"demand": d, "exclusion": e, "dimension": k}
                        for d, e, k in pairs],
        "theorems": [dict(t, axioms=result["axioms"].get(t["name"])) for t in run.out.theorems],
        "integrity": {"problems": result["problems"], "axioms": axioms,
                      "lean": result["version"], "replayed_by_leanchecker": result["replayed"],
                      "core_sha256": lean.core_digests()},
    }
    return source, report, result["log"]
