"""Hints for the human who compares the reading with the text. Nothing here
affects a status: these are the places where a wrong reading tends to hide."""

import re
import unicodedata

from .ir import DIMENSIONS, EXCLUSIONS, SET_ASIDE

NORMATIVE = re.compile(
    r"\b(must|shall|will|never|may|cannot|only|always|collect|share|sell|store|retain|keep|"
    r"delete|disclose|process|use|\d+\s*(?:day|week|month|year)s?)\b|"
    r"않습니다|(?<!말)(?<!의미)(?<!뜻)(?<!칭)(?<!이라 )(?<!라 )합니다|됩니다|수 있|수 없|하여야|"
    r"(?<!\d)(?<!월)(?<!월 )\d{1,3}\s*(?:일|개월|년)", re.I)
EXCEPTION = re.compile(
    r"\b(except|unless|however|notwithstanding|but|other than|save|despite|regardless|only|"
    r"exempt\w*|exception\w*|if|instead)\b|다만|단,|제외|불구|예외|경우|한하여|외에", re.I)
EXCEPTION_WORD = re.compile(
    r"\b(except|unless|other than|notwithstanding)\b|다만|제외|예외", re.I)
NUMBER = re.compile(
    r"(?<![\d.])(?<!월)(?<!월 )(\d{1,3})[\s-]*(?:hour|day|week|month|year|시간|일|주|개월|년)(?!\s*\d+\s*[월일])", re.I)
BASIC_ACTIONS = {"collect", "store", "use", "share"}


def durations_of(cond):
    if cond[0] == "since":
        return {d.text.split()[0] for d in cond[2:] if d is not None}
    if cond[0] in ("not", "and", "or"):
        return set().union(*(durations_of(c) for c in cond[1:]))
    return set()


def hints(policy):
    """Sentences worth a second look, in document order of the rules."""
    out = []
    used = {}
    for seg in policy.segments.values():
        for claim in seg["claims"]:
            used.setdefault(seg["id"], set()).add(claim["owner"])
    for item in policy.set_aside:
        if item["kind"] in ("non_normative", "definition"):
            word = NORMATIVE.search(item["source"]["quote"])
            if word:
                out.append((item["source"]["segment"], "set aside as %s although it says “%s”" % (
                    item["kind"], word.group(0)), item["source"]["quote"]))
    rule_ids = {r["id"] for r in policy.rules}
    aside = {i["source"]["segment"] for i in policy.set_aside}
    for seg_id, owners in used.items():
        if not owners & rule_ids and seg_id not in aside and not any(
                o.startswith("F") for o in owners):
            word = re.search(r"\b(must|never|not|may|will|shall)\b|않습니다|수 있|하여야",
                             policy.segments[seg_id]["text"], re.I)
            if word:
                out.append((seg_id, "used only as a definition although it says “%s”"
                            % word.group(0), policy.segments[seg_id]["text"]))
    overridden = {o["rule"] for r in policy.rules for o in r["overrides"]}
    for rule in policy.rules:
        quote, rid = rule["source"]["quote"], rule["id"]
        for link in rule["overrides"]:
            if not EXCEPTION.search(link["basis"]["quote"]):
                out.append((rid, "takes precedence over %s, but the cited wording contains no "
                                 "word of exception" % link["rule"], link["basis"]["quote"]))
        word = EXCEPTION_WORD.search(quote)
        if word and not rule["unless"] and not rule["overrides"] and rid not in overridden and (
                rule["when"][0] == "always") and not any(
                    rule["select"][d]["kind"] == "all_except" for d, _ in DIMENSIONS):
            out.append((rid, "says “%s”, but the rule has no exception" % word.group(0), quote))
        have = set().union(durations_of(rule["when"]), *(durations_of(c) for c in rule["unless"]))
        same = [r for r in policy.rules if r["source"]["segment"] == rule["source"]["segment"]]
        for other in same:
            have |= durations_of(other["when"]).union(*(durations_of(c) for c in other["unless"]))
        for number in NUMBER.findall(quote):
            if number not in have:
                out.append((rid, "mentions the duration %s, but no rule from this sentence uses "
                                 "it" % number, quote))
    return out


def root(nodes, name):
    while nodes[name]["is_a"]:
        name = nodes[name]["is_a"]
    return name


def near_misses(policy, model):
    """Demand/exclusion pairs that differ in one dimension only and are not
    obviously meant to: the likeliest place for a missing is_a."""
    out = []
    rules = {r["id"]: r for r in policy.rules}
    for d in model.rules:
        if d["modality"] in EXCLUSIONS:
            continue
        for e in model.exclusions:
            apart = [k for k, _ in DIMENSIONS if not d["sets"][k] & e["sets"][k]]
            if d["actor"] != e["actor"]:
                apart.append("actor")
            if len(apart) != 1:
                continue
            a, b = rules[d["id"]], rules[e["id"]]
            if apart[0] != "actor" and b["select"][apart[0]]["kind"] == "all_except":
                continue  # the exclusion itself exempts what the demand names
            if a["source"]["segment"] == b["source"]["segment"]:
                continue  # the two halves of one "only" sentence
            if apart[0] == "action":
                tax = policy.taxonomies["actions"]["nodes"]
                roots = {root(tax, n) for r in (a, b) for n in r["select"]["action"]["names"]}
                if len(roots) > 1 and roots <= BASIC_ACTIONS:
                    continue  # collecting is not storing, and so on
            elif apart[0] != "actor":
                tax = policy.taxonomies[dict(DIMENSIONS)[apart[0]]]["nodes"]
                parents = {tax[n]["is_a"] for r in (a, b)
                           for n in r["select"][apart[0]]["names"]}
                if len(parents) == 1 and None not in parents:
                    continue  # the text itself lists them side by side
            out.append((d["id"], e["id"], apart[0]))
    return out


GENERIC = {"information", "data", "personal", "other", "any", "the", "and", "for", "your", "user",
           "service", "services", "정보", "기록", "내역", "개인", "회사", "서비스", "이용", "관련",
           "제공", "회원", "address", "number", "주소", "번호", "일시", "내용", "항목"}
CLASH = {4: "one takes precedence over the other, and that has no effect while they are unrelated",
         3: "they could clash",
         2: "the result could be AMBIGUOUS",
         1: "one could limit the other, which is a note"}


def words(label):
    """What two labels for related things tend to share."""
    label = unicodedata.normalize("NFKC", label).casefold()
    out = {w[:-1] if len(w) > 4 and w.endswith("s") else w
           for w in re.findall(r"[^\W\d_가-힣]{3,}", label)}
    for run in re.findall(r"[가-힣]+", label):
        out.update(run[i:i + 2] for i in range(len(run) - 1))
    return out - GENERIC


def closeness(a, b):
    a, b = words(a), words(b)
    return len(a & b) / min(len(a), len(b)) if a and b else 0.0


def consequence(models, demand, exclusion):
    """What a missing link between two rules would change: a key of CLASH, or 0
    if the two could not clash anyway."""
    demand, exclusion = demand["id"], exclusion["id"]
    levels = {level(m, m.by_id[demand], m.by_id[exclusion]) for m in models}
    return levels.pop() if len(levels) == 1 else 2  # depends on the reading


def level(model, demand, exclusion):
    if demand["modality"] == "may" and exclusion["modality"] != "must_not":
        return 0
    if exclusion["id"] in demand["overrides"] or demand["id"] in exclusion["overrides"]:
        return 4
    frame = model.frame(model.conditions([demand, exclusion]))
    status, _ = model.find(frame, lambda s: (
        model.triggered(demand, s) and model.triggered(exclusion, s)))
    if status == "none":
        return 0
    nothing = (frozenset(), {})
    if not demand["unconditional"]:
        return 2 if demand["modality"] == "may" else 3
    status, _ = model.find(frame, lambda s: (
        model.triggered(demand, s) and not model.triggered(exclusion, s)))
    if status == "none":  # excluded wherever it applies
        return 2 if demand["modality"] == "may" else 3
    if demand["modality"] == "must" or exclusion["cond"] == ("always",) or (
            model.triggered(exclusion, nothing)):
        return 2
    return 1


def leads(policy, models, pairs):
    """The pairs of `near_misses` as questions about two names, the ones most
    likely to matter first. A question that would change nothing is left out."""
    rules, found = {r["id"]: r for r in policy.rules}, {}
    for demand, exclusion, dim in pairs:
        level = consequence(models, models[0].by_id[demand], models[0].by_id[exclusion])
        if not level:
            continue
        a, b = rules[demand], rules[exclusion]
        if dim == "actor":
            names = [(policy.actors[a["actor"]], policy.actors[b["actor"]])]
        else:
            nodes = policy.taxonomies[dict(DIMENSIONS)[dim]]["nodes"]
            names = [(nodes[x]["label"], nodes[y]["label"])
                     for x in a["select"][dim]["names"] for y in b["select"][dim]["names"]]
        first, second = max(names, key=lambda n: closeness(*n))  # the first of equals
        crosses = a["source"]["segment"].split("-")[0] != b["source"]["segment"].split("-")[0]
        wide = dim != "actor" and any(nodes[x]["is_a"] == n for n in (
            a["select"][dim]["names"] + b["select"][dim]["names"]) for x in nodes)
        # Shared words, a category on one side, and two documents make a missed
        # link likelier; different acts or actors are usually meant.
        score = (2 * min(level, 3) + 4 * closeness(first, second) + 1.5 * wide + crosses
                 - 3 * (dim in ("actor", "action")))
        item = found.setdefault((dim, first, second), {
            "dimension": dim, "names": [first, second], "pairs": [], "level": 0, "score": -9.0})
        if score > item["score"]:  # the pair that says most comes first
            item["pairs"].insert(0, [demand, exclusion])
            item["score"], item["level"] = score, level
        else:
            item["pairs"].append([demand, exclusion])
    ordered = sorted(found.values(), key=lambda i: -i["score"])
    return [{"dimension": i["dimension"], "names": i["names"], "pairs": i["pairs"],
             "if_related": CLASH[i["level"]]} for i in ordered]


def extent(policy, rows):
    """How much of the text the proofs are about, in segments."""
    ruled = {r["source"]["segment"] for r in policy.rules}
    aside = {}
    for item in policy.set_aside:
        aside.setdefault(item["kind"], set()).add(item["source"]["segment"])
    open_parts = aside.get("ambiguous", set()) | aside.get("unsupported", set())
    return {"segments": len(policy.segments), "rules": len(policy.rules),
            "with_rules": len(ruled), "without_rule": len(
                (aside.get("non_normative", set()) | aside.get("definition", set()))
                - ruled - open_parts),
            "left_out": sum(r["status"] in ("omitted", "partial") for r in rows),
            **{kind: len(aside.get(kind, ())) for kind in SET_ASIDE}}


def unrelated(policy):
    """Per dimension, the names that nothing connects. Complete, unlike the
    pairs above: rules about different groups are never compared."""
    out = []
    if len(policy.actors) > 1:
        out.append(("actors", list(policy.actors.values())))
    for _, key in DIMENSIONS:
        nodes = policy.taxonomies[key]["nodes"]
        roots = [n["label"] for n in nodes.values() if n["is_a"] is None]
        if len(roots) > 1:
            out.append((key, roots))
    return out


def rests_on(policy):
    """What a reader has to accept for the status to mean anything."""
    kinds = [i["kind"] for i in policy.set_aside]
    parts = [
        (len(policy.assumptions), "assumption", " (%s)" % ", ".join(policy.assumptions)),
        (len(policy.facts), "fact restricting the situations",
         " (%s)" % ", ".join(f["id"] for f in policy.facts)),
        (sum(len(r["overrides"]) for r in policy.rules), "precedence between rules", ""),
        (kinds.count("non_normative"), "passage set aside as non-normative", ""),
        (kinds.count("definition"), "passage set aside as a definition without effect", ""),
        (len(hints(policy)), "passage to look at twice", ""),
    ]
    plural = {"fact restricting the situations": "facts restricting the situations",
              "precedence between rules": "precedences between rules",
              "passage set aside as non-normative": "passages set aside as non-normative",
              "passage set aside as a definition without effect":
                  "passages set aside as definitions without effect",
              "passage to look at twice": "passages to look at twice"}
    return ["%d %s%s" % (n, what if n == 1 else plural.get(what, what + "s"), more)
            for n, what, more in parts if n]
