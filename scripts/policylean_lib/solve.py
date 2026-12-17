"""Search for the answer to each question. Nothing here is trusted: every
answer becomes a Lean theorem, and a wrong answer is one Lean rejects."""

from itertools import combinations, product

from .ir import DEMANDS, DIMENSIONS, EXCLUSIONS

MAX_SITUATIONS = 4096
# Work is an estimate of the kernel's steps: per situation, one for every act and rule
# that can matter, and more for every such rule and every part of its conditions. The
# weights were measured; MAX_WORK stays below MAX_STEPS in emit.py and about 2 GB.
PER_RULE, PER_PART = 60, 8
MAX_WORK = 4_000_000  # for one question
TOTAL_WORK = 40_000_000  # for all questions about one model


class Model:
    """The policy under one calendar and one choice of facts."""

    def __init__(self, policy, name="policy", calendar="nominal", text_only=False):
        self.policy, self.name, self.calendar = policy, name, calendar
        self.cond_ids = {n: i for i, n in enumerate(policy.conditions)}
        self.event_ids = {n: i for i, n in enumerate(policy.events)}
        self.actor_ids = {n: i for i, n in enumerate(policy.actors)}
        self.facts = [(f["id"], self.compile(f["cond"])) for f in policy.facts
                      if not (text_only and "assumption" in f["basis"])]
        self.rules = [self.compile_rule(r) for r in policy.rules]
        self.by_id = {r["id"]: r for r in self.rules}
        self.demands = [r for r in self.rules if r["modality"] in DEMANDS]
        self.exclusions = [r for r in self.rules if r["modality"] in EXCLUSIONS]
        self.bans = [r for r in self.rules if r["modality"] == "must_not"]
        for rule in self.rules:
            self.shrink(rule)
        self.general = set()  # unconditional statements that other rules limit
        self.work = TOTAL_WORK
        self.spent = set()  # rules whose question was dropped for lack of work left

    def compile(self, cond):
        kind = cond[0]
        if kind == "fact":
            return ("fact", self.cond_ids[cond[1]])
        if kind == "since":
            hi = cond[3].ticks(self.calendar) if cond[3] else None
            return ("since", self.event_ids[cond[1]], cond[2].ticks(self.calendar), hi)
        return (kind,) + tuple(self.compile(c) for c in cond[1:])

    def compile_rule(self, rule):
        out = {"id": rule["id"], "modality": rule["modality"],
               "unconditional": rule["unconditional"],
               "actor": self.actor_ids[rule["actor"]], "cond": self.compile(rule["when"]),
               "unless": [self.compile(c) for c in rule["unless"]],
               "overrides": [o["rule"] for o in rule["overrides"]]}
        out["parts"] = [rule["select"][dim]["parts"] for dim, _ in DIMENSIONS]
        out["sets"] = {dim: set(rule["select"][dim]["atoms"]) for dim, _ in DIMENSIONS}
        return out

    def shrink(self, rule):
        """Keep one atom for all that no rule relevant to `rule` tells apart
        (`shrunk` in Decision.lean proves that this changes no answer), and
        count the acts that are left to compare."""
        others = self.relevant(rule)
        rule["size"], parts = 1, []
        for (dim, _), chosen in zip(DIMENSIONS, rule["parts"]):
            small = []
            for part in chosen:
                seen = {}
                for atom in part:
                    seen.setdefault(tuple(atom in r["sets"][dim] for r in others), atom)
                small.append(list(seen.values()))
            parts.append(small)
            rule["size"] *= sum(len(p) for p in small)
        rule["parts"] = parts
        rule["cost"] = self.cost(rule, others)

    def parts_seen(self, rules):
        return sum(map(self.parts_of, self.conditions(rules) + [c for _, c in self.facts]))

    def cost(self, rule, others):
        """Estimated steps per situation when `others` can matter to `rule`."""
        rules = 1 + len(others)
        return rule["size"] * rules + PER_RULE * rules + PER_PART * self.parts_seen([rule] + others)

    @staticmethod
    def parts_of(cond):
        return 1 + sum(Model.parts_of(c) for c in cond[1:]) if cond[0] in (
            "not", "and", "or") else 1

    def relevant(self, rule):
        """The rules that can exclude or outrank something `rule` covers."""
        return [r for r in self.rules if (r["modality"] in EXCLUSIONS or r["overrides"])
                and self.overlap(rule, r)]

    # -- semantics (mirrors lean/PolicyLean/Semantics.lean) ---------------

    @staticmethod
    def evaluate(cond, situation):
        holds, clocks = situation
        kind = cond[0]
        if kind == "always":
            return True
        if kind == "fact":
            return cond[1] in holds
        if kind == "since":
            elapsed = clocks.get(cond[1])
            return (elapsed is not None and cond[2] <= elapsed
                    and (cond[3] is None or elapsed < cond[3]))
        if kind == "not":
            return not Model.evaluate(cond[1], situation)
        values = (Model.evaluate(c, situation) for c in cond[1:])
        return all(values) if kind == "and" else any(values)

    def admissible(self, situation):
        return all(self.evaluate(c, situation) for _, c in self.facts)

    def triggered(self, rule, situation):
        return (self.evaluate(rule["cond"], situation)
                and not any(self.evaluate(c, situation) for c in rule["unless"]))

    @staticmethod
    def covers(rule, act):
        return rule["actor"] == act[0] and all(
            act[i + 1] in rule["sets"][dim] for i, (dim, _) in enumerate(DIMENSIONS))

    def in_force(self, rule, act, situation):
        return (self.covers(rule, act) and self.triggered(rule, situation)
                and not any(rule["id"] in q["overrides"] and self.covers(q, act)
                            and self.triggered(q, situation) for q in self.rules))

    @staticmethod
    def groups(rule):
        """One group of acts for every choice of parts."""
        for choice in product(*rule["parts"]):
            yield [(rule["actor"],) + atoms for atoms in product(*choice)]

    def group_states(self, rule, against, situation):
        """Per group, the acts the rule is in force for and whether any of them
        is free of exclusions. Nothing if the rule is not triggered."""
        if not self.triggered(rule, situation):
            return
        over = [q for q in self.rules if q["overrides"] and self.overlap(rule, q)
                and self.triggered(q, situation)]
        active = [r for r in against if self.overlap(rule, r) and self.triggered(r, situation)]

        def applies(r, act):
            return self.covers(r, act) and not any(
                r["id"] in q["overrides"] and self.covers(q, act) for q in over)

        for group in self.groups(rule):
            live = [x for x in group if applies(rule, x)]
            yield live, any(not any(applies(r, x) for r in active) for x in live)

    def blocked_group(self, rule, against, situation):
        """The acts of a demanded group that are all excluded, or None."""
        if not any(self.overlap(rule, r) and self.triggered(r, situation) for r in against):
            return None
        for live, free in self.group_states(rule, against, situation):
            if live and not free:
                return live
        return None

    def first_act(self, rule, situation):
        """Some act the rule is in force for, or None."""
        if self.triggered(rule, situation):
            for group in self.groups(rule):
                for act in group:
                    if self.in_force(rule, act, situation):
                        return act
        return None

    # -- frames ------------------------------------------------------------

    @staticmethod
    def overlap(a, b):
        return a["actor"] == b["actor"] and all(a["sets"][d] & b["sets"][d] for d, _ in DIMENSIONS)

    @staticmethod
    def variables(cond, conds, clocks):
        if cond[0] == "fact":
            conds.add(cond[1])
        elif cond[0] == "since":
            clocks.setdefault(cond[1], set()).update(
                t for t in cond[2:] if t is not None and t > 0)
        else:
            for part in cond[1:]:
                Model.variables(part, conds, clocks)

    def frame(self, conditions):
        frame = self.whole_frame(conditions)
        return frame if self.count(frame) <= MAX_SITUATIONS else None

    def whole_frame(self, conditions):
        """Conditions and thresholds to enumerate, closed under connected facts."""
        conds, clocks = set(), {}
        for cond in conditions:
            self.variables(cond, conds, clocks)
        pending, changed = [c for _, c in self.facts], True
        while changed:
            changed = False
            for fact in list(pending):
                c, k = set(), {}
                self.variables(fact, c, k)
                if c & conds or set(k) & set(clocks):
                    self.variables(fact, conds, clocks)
                    pending.remove(fact)
                    changed = True
        return sorted(conds), [(e, sorted(clocks[e])) for e in sorted(clocks)]

    @staticmethod
    def conditions(rules):
        return [r["cond"] for r in rules] + [c for r in rules for c in r["unless"]]

    @staticmethod
    def count(frame):
        size = 2 ** len(frame[0])
        for _, cuts in frame[1]:
            size *= len(cuts) + 2
        return size

    def rule_frame(self, rule):
        """Frame for a question about one rule, or None if it costs too much.
        The limits count steps, not seconds, so results are reproducible."""
        return self.afford(rule, self.relevant(rule))

    def afford(self, rule, others):
        frame = self.frame(self.conditions([rule] + others))
        if frame is None:
            return None
        work = self.count(frame) * self.cost(rule, others)
        if work > MAX_WORK:
            return None
        if work > self.work:
            self.spent.add(rule["id"])
            return None
        self.work -= work
        return frame

    @staticmethod
    def situations(frame):
        """One situation per region, the simplest first. Inside a time window
        a point one day in reads better than its edge, so prefer that."""
        conds, clocks = frame
        options = []
        for event, cuts in clocks:
            points = []
            for lo, hi in zip([0] + cuts, cuts + [None]):
                points.append(lo + 24 if hi is None or lo + 24 < hi else lo)
            options.append([(event, None)] + [(event, p) for p in points])
        times = sorted(product(*options), key=lambda t: sum(v is not None for _, v in t))
        for size in range(len(conds) + 1):
            for chosen in combinations(conds, size):
                for clock in times:
                    yield frozenset(chosen), dict(clock)

    def complete(self, situation):
        """Extend a situation so that facts outside its frame hold too."""
        if self.admissible(situation):
            return situation
        conds, clocks = set(situation[0]), situation[1]
        rest = self.frame([c for _, c in self.facts])
        if rest is None:
            return None
        fixed = self._frame_names
        for extra in self.situations(rest):
            times = {e: t for e, t in extra[1].items() if e not in fixed[1]}
            times.update(clocks)
            merged = (frozenset(conds | {c for c in extra[0] if c not in fixed[0]}), times)
            if self.admissible(merged):
                return merged
        return None

    def find(self, frame, test):
        """(status, situation): 'found', 'none' (exhaustive) or 'unknown'."""
        if frame is None:
            return "unknown", None
        missed = False
        for situation in self.local_situations(frame):
            if test(situation):
                full = self.complete(situation)
                if full is not None:
                    return "found", full
                missed = True
        return ("unknown" if missed else "none"), None

    def local_situations(self, frame):
        """The situations of a frame that satisfy the facts inside it."""
        self._frame_names = (set(frame[0]), {e for e, _ in frame[1]})
        local = [c for _, c in self.facts if self._inside(c)]
        for situation in self.situations(frame):
            if all(self.evaluate(c, situation) for c in local):
                yield situation

    def _inside(self, fact):
        conds, clocks = set(), {}
        self.variables(fact, conds, clocks)
        return conds <= self._frame_names[0] and set(clocks) <= self._frame_names[1]

    # -- questions ---------------------------------------------------------

    def demand(self, rule, against):
        """Can the demand (or permission) be met?

        ok       in every situation
        blocked  there is a situation in which it cannot. For a general
                 statement: group number `never` can be delivered in none
        limited  a general statement that other rules limit, but each thing it
                 asks for can be delivered in some situation; see `census`
        """
        frame = self.rule_frame(rule)
        answer = {"frame": frame, "situation": None, "never": None, "met": None, "kept": None,
                  "firm": False, "limiters": [],  # limiters: see `blockers`
                  "sampled": None}  # a clash found without searching everything
        if frame is None:
            at = self.sample(rule, against)
            if at is None or rule["unconditional"]:
                return dict(answer, status="unknown", sampled=at)
            return dict(answer, status="blocked", situation=at, sampled=at)
        status, at = self.find(frame, lambda s: self.blocked_group(rule, against, s) is not None)
        if status != "found":
            return dict(answer, status="ok" if status == "none" else "unknown")
        answer["situation"] = at
        if not rule["unconditional"]:
            return dict(answer, status="blocked", limiters=self.blockers(rule, against, frame))
        return dict(answer, **self.census(rule, against, frame))

    def essential(self, acts, against, situation):
        """The exclusions that some minimal way of blocking all these acts needs.
        One that only blocks acts which others block anyway is not a cause."""
        hits = [frozenset(r["id"] for r in against if self.in_force(r, x, situation))
                for x in acts]
        return set().union(*(h for h in hits if not any(other < h for other in hits)))

    def blockers(self, rule, against, frame):
        """Every exclusion that helps to block the demand in some situation, so
        that nobody resolves the one clash shown and misses the next."""
        found = set()
        for situation in self.local_situations(frame):
            for live, free in self.group_states(rule, against, situation):
                if live and not free:
                    new = self.essential(live, against, situation) - found
                    if new and self.complete(situation) is not None:
                        found |= new
        return [r["id"] for r in against if r["id"] in found]

    def census(self, rule, against, frame):
        """How far other rules limit a general statement.

        met       per group, a situation in which it can be delivered, or None
                  for a group that is never asked for
        kept      a situation in which everything asked for can be delivered
                  together, or None if there is none
        firm      the limit is the default and not a special case
        limiters  the exclusions that help to block a group somewhere
        """
        size = sum(1 for _ in self.groups(rule))
        met, wanted, limiters = [None] * size, [None] * size, [set() for _ in range(size)]
        kept, best = None, 0
        for situation in self.local_situations(frame):
            full = None
            states = list(self.group_states(rule, against, situation))
            alive = sum(bool(live) for live, _ in states)
            whole = all(free or not live for live, free in states) and alive > best
            for i, (live, free) in enumerate(states):
                new = set() if free or not live else (
                    self.essential(live, against, situation) - limiters[i])
                if live and (whole or new or wanted[i] is None or free and met[i] is None):
                    full = full or self.complete(situation)
                    if full is None:
                        return {"status": "unknown"}
                    wanted[i] = wanted[i] or full
                    limiters[i].update(new)
                    if free:
                        met[i] = met[i] or full
            if whole:
                kept, best = full, alive

        def names(groups):
            return [r["id"] for r in against if any(r["id"] in g for g in groups)]

        never = [i for i in range(size) if wanted[i] and not met[i]]
        if never:
            return {"status": "blocked", "never": never[0], "situation": wanted[never[0]],
                    "limiters": names([limiters[i] for i in never])}
        out = {"status": "limited", "met": met, "kept": kept, "limiters": names(limiters)}
        # A ban without a condition is not a later limit on the statement, even
        # if it has exceptions; nor is one that applies when nothing is special.
        flat = [r for r in against if r["cond"] == ("always",)]
        status, at = self.find(frame, lambda s: self.blocked_group(rule, flat, s) is not None)
        if status == "unknown":
            return {"status": "unknown"}
        if status == "found":
            return dict(out, firm=True, situation=at)
        nothing = (frozenset(), {})
        if self.blocked_group(rule, against, nothing) is not None:
            out["firm"] = True
            if self.admissible(nothing):
                out["situation"] = nothing
        return out

    def sample(self, rule, against):
        """Look for a conflict with one opposing rule at a time. Finding none
        proves nothing; a conflict found this way is still checked by Lean."""
        if rule["cost"] * 2 > MAX_WORK:
            return None
        for other in against:
            if not self.overlap(rule, other) or self.work < MAX_SITUATIONS:
                continue
            frame = self.frame(self.conditions([rule, other]))
            if frame is not None and self.count(frame) * rule["cost"] <= MAX_WORK:
                self.work -= self.count(frame) * rule["cost"]
                status, at = self.find(
                    frame, lambda s: self.blocked_group(rule, against, s) is not None)
                if status == "found":
                    return at
        return None

    def extent(self, rule, against, situation, frame):
        """For each clock, the longest stretch around the situation in which
        the demand stays blocked: {event: (from, until or None)} in hours."""
        out = {}
        for event, cuts in (frame[1] if frame else []):
            now = situation[1].get(event)
            if now is None:
                continue
            edges = [0] + cuts + [None]
            regions = list(zip(edges, edges[1:]))
            here = next(i for i, (lo, hi) in enumerate(regions)
                        if lo <= now and (hi is None or now < hi))

            def blocked(i):
                probe = (situation[0], dict(situation[1]))
                probe[1][event] = regions[i][0]
                return self.admissible(probe) and (
                    self.blocked_group(rule, against, probe) is not None)

            first = last = here
            while first > 0 and blocked(first - 1):
                first -= 1
            while last + 1 < len(regions) and blocked(last + 1):
                last += 1
            out[event] = (regions[first][0], regions[last][1])
        return out

    def core(self, rule, against, situation, group=None):
        """A minimal set of exclusions that together block the demand: the given
        group of it, or the first one that is blocked."""
        if group is None:
            acts = self.blocked_group(rule, against, situation)
        else:
            acts = list(self.group_states(rule, against, situation))[group][0]
        chosen = [r for r in against if any(self.in_force(r, x, situation) for x in acts)]
        for r in list(chosen):
            rest = [q for q in chosen if q is not r]
            if all(any(self.in_force(q, x, situation) for q in rest) for x in acts):
                chosen = rest
        return [r["id"] for r in chosen]

    def reachable(self, rule):
        # Only its own conditions and the rules that outrank it matter here.
        frame = self.afford(rule, [
            q for q in self.rules if rule["id"] in q["overrides"] and self.overlap(rule, q)])
        status, at = self.find(frame, lambda s: self.first_act(rule, s) is not None)
        return {"status": status, "frame": frame, "situation": at,
                "act": self.first_act(rule, at) if at else None}

    def exception(self, rule, cond):
        frame = self.frame([rule["cond"], cond])
        status, at = self.find(
            frame, lambda s: self.evaluate(rule["cond"], s) and self.evaluate(cond, s))
        return {"status": status, "frame": frame, "situation": at}

    def override(self, over, under):
        frame = self.frame([over["cond"], under["cond"]] + over["unless"] + under["unless"])
        if not self.overlap(over, under):
            return {"status": "none", "frame": ([], []), "situation": None, "act": None}
        status, at = self.find(
            frame, lambda s: self.triggered(over, s) and self.triggered(under, s))
        act = (over["actor"],) + tuple(
            min(over["sets"][d] & under["sets"][d]) for d, _ in DIMENSIONS)
        return {"status": status, "frame": frame, "situation": at, "act": act}

    def any_situation(self):
        frame = self.frame([c for _, c in self.facts])
        status, at = self.find(frame, lambda s: True)
        return {"status": status, "frame": frame, "situation": at}

    def strict_demands(self):
        return [d for d in self.demands if d["id"] not in self.general]

    def somewhere(self, candidates):
        """A situation in which the whole policy can be kept."""
        everything = self.frame(self.conditions(self.rules) + [c for _, c in self.facts])
        tries, strict = list(candidates), self.strict_demands()
        if everything is not None and (
                self.count(everything) * sum(d["cost"] for d in strict) <= 2 * MAX_WORK):
            tries += list(self.situations(everything))
        for s in tries:
            if self.admissible(s) and all(
                    self.blocked_group(d, self.exclusions, s) is None for d in strict):
                return s
        return None

    def always_blocked(self, rule):
        frame = self.rule_frame(rule)
        status, _ = self.find(
            frame, lambda s: self.blocked_group(rule, self.exclusions, s) is None)
        return frame if status == "none" else None
