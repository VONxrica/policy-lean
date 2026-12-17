"""Load and validate the structured reading (policy.json).

Everything here is untrusted: it was written by a language model that read an
untrusted document. Unknown keys, dangling references and quotes that do not
occur in the source are errors, never warnings."""

import hashlib
import json
import os
import re
import unicodedata
from functools import lru_cache
from itertools import accumulate

from . import SCHEMA, InputError
from .text import locate, segment

NAME = re.compile(r"[a-z][a-z0-9_]{0,39}\Z")
DOC_ID = re.compile(r"[A-Z]{2,6}\Z")
RULE_ID = re.compile(r"R[1-9][0-9]{0,3}\Z")
FACT_ID = re.compile(r"F[1-9][0-9]{0,3}\Z")
ASSUMPTION_ID = re.compile(r"A[1-9][0-9]{0,3}\Z")
DURATION = re.compile(r"(0|[1-9][0-9]{0,5}) (hour|day|week|month|year)s?\Z")

DEMANDS = ("must", "does")
EXCLUSIONS = ("must_not", "does_not")
MODALITIES = DEMANDS + EXCLUSIONS + ("may",)
DIMENSIONS = (("action", "actions"), ("data", "data"),
              ("purpose", "purposes"), ("recipient", "recipients"))
SET_ASIDE = ("ambiguous", "unsupported", "non_normative", "definition")
SCOPES = ("some", "each", "every")
MAX_BYTES = 2_000_000
MAX_ENTRIES = 500  # per section
MAX_DEPTH = 20  # of categories and conditions
MAX_PARTS = 50  # of one all/any
MAX_NODES = 150  # of one condition

# Deleting is the end of storing. If it were a separate action, "delete at
# once" and "keep for 90 days" would never be compared, so it is rejected.
DELETION = re.compile(
    r"delet|eras(?:e|ure|ing)|destr(?:oy|uct)|purg|dispos|\bremov|\bwipe|삭제|파기|폐기|말소", re.I)
NEGATED_NAME = re.compile(r"(?:no|not|non|without|un|never|lacks?|missing)_")


@lru_cache(maxsize=None)
def month_days(count):
    """Fewest and most days that `count` consecutive calendar months can have."""
    lengths = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    cycle = []  # the Gregorian calendar repeats every 400 years
    for year in range(400):
        leap = year % 4 == 0 and (year % 100 != 0 or year == 0)
        cycle += [29 if leap and i == 1 else n for i, n in enumerate(lengths)]
    before = [0] + list(accumulate(cycle))
    whole, rest = divmod(count, 4800)

    def upto(i):
        return before[i] if i <= 4800 else before[4800] + before[i - 4800]

    spans = [upto(i + rest) - before[i] for i in range(4800)]
    return whole * before[4800] + min(spans), whole * before[4800] + max(spans)


class Duration:
    """Hours, or calendar months. A month has no fixed length in days."""

    def __init__(self, text):
        amount, unit = DURATION.match(text).groups()
        n = int(amount)
        self.text = text
        self.hours = n * {"hour": 1, "day": 24, "week": 168}.get(unit, 0)
        self.months = n * {"month": 1, "year": 12}.get(unit, 0)

    def ticks(self, calendar):
        if not self.months:
            return self.hours
        if calendar == "nominal":
            return self.months * 730  # 8760 h / 12
        return 24 * month_days(self.months)[calendar == "long"]


class Policy:
    """A validated reading with references resolved. See references/schema.md."""


def _no_duplicates(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise InputError("duplicate JSON key %r" % key)
        out[key] = value
    return out


def _storable(value):
    """Reject lone surrogates, which JSON allows but files cannot hold."""
    if isinstance(value, str):
        value.encode("utf-8")
    elif isinstance(value, dict):
        for key, inner in value.items():
            _storable(key)
            _storable(inner)
    elif isinstance(value, list):
        for inner in value:
            _storable(inner)


def read_json(path, limit=MAX_BYTES):
    if os.path.getsize(path) > limit:
        raise InputError("%s is larger than %d bytes" % (path, limit))
    try:
        with open(path, encoding="utf-8") as handle:
            value = json.load(handle, object_pairs_hook=_no_duplicates)
        _storable(value)
        return value
    except (ValueError, RecursionError) as error:
        raise InputError("%s is not valid JSON: %s" % (os.path.basename(path), error))


class _Loader:
    def __init__(self, raw, base):
        self.raw, self.base, self.problems = raw, base, []

    def bad(self, where, message):
        self.problems.append("%s: %s" % (where, message))

    def obj(self, value, where, required, optional=()):
        if not isinstance(value, dict):
            self.bad(where, "expected an object")
            return None
        for key in value:
            if key not in required and key not in optional:
                self.bad(where, "unknown key %r" % key)
        missing = [k for k in required if k not in value]
        for key in missing:
            self.bad(where, "missing key %r" % key)
        return None if missing else value

    def string(self, value, where):
        if isinstance(value, str) and value.strip() and len(value) <= 4000:
            return value
        self.bad(where, "expected a non-empty string")
        return None

    def mapping(self, key):
        value = self.raw.get(key, {})
        if not isinstance(value, dict):
            self.bad(key, "expected an object")
            return {}
        if len(value) > MAX_ENTRIES:
            self.bad(key, "more than %d entries" % MAX_ENTRIES)
            return {}
        return value

    def listing(self, key):
        value = self.raw.get(key, [])
        if not isinstance(value, list):
            self.bad(key, "expected a list")
            return []
        if len(value) > MAX_ENTRIES and key != "set_aside":
            self.bad(key, "more than %d entries" % MAX_ENTRIES)
            return []
        return value

    def distinct(self, key, labels):
        """Two names for one thing would never be compared with each other."""
        seen = {}
        for name, label in labels.items():
            plain = " ".join(unicodedata.normalize("NFKC", label).casefold().split())
            if plain in seen:
                self.bad("%s.%s" % (key, name), "has the same label as %r; use one name for one "
                                                "thing, or labels that show the difference"
                         % seen[plain])
            seen.setdefault(plain, name)

    # -- sources ---------------------------------------------------------

    def documents(self):
        docs, segments = [], {}
        root = os.path.realpath(self.base)
        for i, item in enumerate(self.listing("documents")):
            where = "documents[%d]" % i
            item = self.obj(item, where, ("id", "title", "file", "sha256"))
            if not item:
                continue
            doc_id, name = item["id"], item["file"]
            if not isinstance(doc_id, str) or not DOC_ID.match(doc_id):
                self.bad(where, "id must be 2-6 capital letters")
                continue
            if any(d["id"] == doc_id for d in docs):
                self.bad(where, "duplicate document id %s" % doc_id)
                continue
            self.string(item["title"], where + ".title")
            if name != "sources/%s.txt" % doc_id:
                self.bad(where, "file must be sources/%s.txt, the copy made by init, inside the "
                                "work directory" % doc_id)
                continue
            path = os.path.realpath(os.path.join(root, name))
            if not path.startswith(root + os.sep) or not os.path.isfile(path):
                self.bad(where, "file must be an existing file inside the work directory")
                continue
            if os.path.getsize(path) > MAX_BYTES:
                self.bad(where, "file is larger than %d bytes" % MAX_BYTES)
                continue
            with open(path, "rb") as handle:
                data = handle.read()
            if hashlib.sha256(data).hexdigest() != item["sha256"]:
                self.bad(where, "sha256 does not match %s: the source changed after it was "
                                "segmented; run init again" % name)
                continue
            try:
                text = data.decode("utf-8")
            except UnicodeDecodeError:
                self.bad(where, "file is not UTF-8")
                continue
            docs.append(dict(item))
            for seg in segment(doc_id, text):
                segments[seg["id"]] = dict(seg, document=doc_id, claims=[])
        folder = os.path.join(root, "sources")
        listed = {d["id"] + ".txt" for d in docs}
        for name in sorted(os.listdir(folder)) if os.path.isdir(folder) else []:
            if name.endswith(".txt") and name not in listed and not self.problems:
                self.bad("documents", "sources/%s was segmented but is not listed; every "
                                      "document given to init has to be accounted for" % name)
        if not docs and not self.problems:
            self.bad("documents", "at least one document is required")
        return docs, segments

    def cite(self, item, where, owner, quote_required=True):
        """Check a {segment, quote} citation and record what it covers, unless
        `owner` is None."""
        seg_id, quote = item.get("segment"), item.get("quote")
        seg = self.segments.get(seg_id) if isinstance(seg_id, str) else None
        if seg is None:
            self.bad(where, "unknown segment %r" % (seg_id,))
            return None
        if quote is None and not quote_required:
            spans, quote = [(0, len(seg["text"]))], seg["text"]
        elif not isinstance(quote, str) or not locate(seg["text"], quote):
            self.bad(where, "quote does not occur verbatim in %s" % seg_id)
            return None
        else:
            spans = locate(seg["text"], quote)
        if owner is not None:
            seg["claims"].append({"owner": owner, "spans": spans})
        return {"segment": seg_id, "quote": " ".join(quote.split())}

    def basis(self, item, where, owner):
        """Either a citation or a reference to a declared assumption."""
        if isinstance(item, dict) and set(item) == {"assumption"}:
            ref = item["assumption"]
            if not isinstance(ref, str) or ref not in self.assumptions:
                self.bad(where, "unknown assumption %r" % (ref,))
                return None
            return {"assumption": ref}
        item = self.obj(item, where, ("segment", "quote"))
        return self.cite(item, where, owner) if item else None

    # -- vocabulary ------------------------------------------------------

    def labels(self, key):
        out = {}
        for name, label in self.mapping(key).items():
            where = "%s.%s" % (key, name)
            if not NAME.match(name):
                self.bad(where, "names must match [a-z][a-z0-9_]*")
            elif self.string(label, where):
                out[name] = label
                if key == "conditions" and NEGATED_NAME.match(name):
                    self.bad(where, "name the positive condition and negate it with "
                                    '{"not": ...}, otherwise both can hold at once')
        self.distinct(key, out)
        return out

    def taxonomy(self, key):
        """Nodes with parents; returns ids, labels, and the atoms of each node."""
        nodes = {}
        for name, item in self.mapping(key).items():
            where = "%s.%s" % (key, name)
            if not NAME.match(name) or name == "any":
                self.bad(where, "names must match [a-z][a-z0-9_]* and not be 'any'")
                continue
            item = self.obj(item, where, ("label",), ("is_a", "basis", "exhaustive"))
            if not item or not self.string(item["label"], where + ".label"):
                continue
            node = {"label": item["label"], "is_a": item.get("is_a"), "basis": None,
                    "exhaustive": None}
            if (node["is_a"] is None) != ("basis" not in item):
                self.bad(where, "is_a and basis go together: say why this is a subcategory")
            elif node["is_a"] is not None:
                node["basis"] = self.basis(item["basis"], where + ".basis", "%s.%s" % (key, name))
            if "exhaustive" in item:
                node["exhaustive"] = self.basis(
                    item["exhaustive"], where + ".exhaustive", "%s.%s" % (key, name))
            if key == "actions" and DELETION.search(name + " " + item["label"]):
                self.bad(where, "deletion is not an action: write it as must_not store from "
                                "the time of deletion, so it is compared with retention rules")
            nodes[name] = node
        for name, node in nodes.items():
            seen, parent = {name}, node["is_a"]
            while parent is not None:
                if not isinstance(parent, str) or parent not in nodes:
                    self.bad("%s.%s" % (key, name), "unknown parent %r" % (parent,))
                    break
                if parent in seen:
                    self.bad("%s.%s" % (key, name), "is_a forms a cycle")
                    break
                seen.add(parent)
                parent = nodes[parent]["is_a"]
            if len(seen) > MAX_DEPTH:
                self.bad("%s.%s" % (key, name), "is_a is nested too deeply")
        self.distinct(key, {n: node["label"] for n, node in nodes.items()})
        if self.problems:
            return {"nodes": nodes, "children": {}, "atoms": {}, "names": []}
        children = {n: [c for c in nodes if nodes[c]["is_a"] == n] for n in nodes}
        # Atom index -> description. The unnamed remainder of a category comes
        # first: no rule singles it out, so it is the likeliest act to be free.
        names = ["anything else" if nodes else "anything"]
        atoms = {}

        def visit(name):
            own = []
            if not children[name] or not nodes[name]["exhaustive"]:
                names.append(name if not children[name] else "other " + name)
                own.append(len(names) - 1)
            for child in children[name]:
                own += visit(child)
            atoms[name] = own
            return own

        for name in nodes:
            if nodes[name]["is_a"] is None:
                visit(name)
        atoms["any"] = list(range(len(names)))
        for name, node in nodes.items():
            if node["exhaustive"] and not children[name]:
                self.bad("%s.%s" % (key, name), "exhaustive needs at least one subcategory")
        return {"nodes": nodes, "children": children, "atoms": atoms, "names": names}

    # -- conditions ------------------------------------------------------

    def cond(self, value, where, depth=0):
        """Normalise to tuples: always / fact / since / not / and / or."""
        self.nodes = 1 if depth == 0 else self.nodes + 1
        if depth > MAX_DEPTH or self.nodes > MAX_NODES:
            if self.nodes <= MAX_NODES + 1:
                self.bad(where, "condition is nested too deeply or has more than %d parts"
                         % MAX_NODES)
            return ("always",)
        if value is None or value == "always":
            return ("always",)
        if isinstance(value, str):
            if value not in self.conditions:
                self.bad(where, "unknown condition %r" % value)
            return ("fact", value)
        if isinstance(value, dict) and len(value) == 1:
            (key, inner), = value.items()
            if key == "not":
                return ("not", self.cond(inner, where + ".not", depth + 1))
            if key in ("all", "any") and isinstance(inner, list) and (
                    0 < len(inner) <= MAX_PARTS):
                parts = [self.cond(v, "%s.%s[%d]" % (where, key, i), depth + 1)
                         for i, v in enumerate(inner)]
                out = parts[-1]
                for part in reversed(parts[:-1]):
                    out = ("and" if key == "all" else "or", part, out)
                return out
        if isinstance(value, dict) and "after" in value:
            item = self.obj(value, where, ("after",), ("from", "until"))
            event = value["after"]
            if not isinstance(event, str) or event not in self.events:
                self.bad(where, "unknown event %r" % (event,))
                return ("always",)
            bounds = []
            for key in ("from", "until"):
                text = item.get(key) if item else None
                if text is None and key == "from":
                    text = "0 hours"
                if text is not None and not (isinstance(text, str) and DURATION.match(text)):
                    self.bad(where, '%s must look like "90 days" (hours, days, weeks, months, '
                                    "years)" % key)
                    text = None
                bounds.append(Duration(text) if text else None)
            lo, hi = bounds[0] or Duration("0 hours"), bounds[1]
            if hi and lo.ticks("nominal") >= hi.ticks("nominal"):
                self.bad(where, "the window is empty: from must come before until")
            return ("since", event, lo, hi)
        self.bad(where, "expected a condition name, {not}, {all}, {any} or {after, from, until}")
        return ("always",)

    # -- rules -----------------------------------------------------------

    def selection(self, rule, dim, key, where, demand):
        """Resolve one dimension of a rule to parts, each a list of atoms."""
        tax, value = self.taxonomies[key], rule.get(dim)
        scope = rule.get(dim + "_scope") if dim != "action" else None
        if scope is not None and scope not in SCOPES:
            self.bad(where, "%s_scope must be one of %s" % (dim, ", ".join(SCOPES)))
            return None
        if scope is not None and not demand:
            self.bad(where, "%s_scope: an exclusion always covers everything listed" % dim)

        def known(name):
            return isinstance(name, str) and name in tax["atoms"] and name != "any"

        def result(kind, names, atoms):
            if not demand or scope in (None, "some"):
                parts = [atoms]
            elif scope == "each" and names:
                parts = [tax["atoms"][n] for n in names]
            else:
                parts = [[a] for a in atoms]
            return {"kind": kind, "names": names, "atoms": atoms, "parts": parts, "scope": scope}

        if value is None:
            if scope == "each":
                self.bad(where, "%s_scope 'each' needs a list of names" % dim)
            return result("any", [], tax["atoms"].get("any", []))
        if isinstance(value, dict):
            names = value.get("all_except")
            if set(value) != {"all_except"} or not isinstance(names, list) or not names:
                self.bad(where, '%s: expected a name, a list, null or {"all_except": [...]}' % dim)
                return None
            if demand:
                self.bad(where, "%s: all_except is only available for exclusions" % dim)
            kind = "all_except"
        else:
            names = value if isinstance(value, list) else [value]
            kind = "only"
            if isinstance(value, list) and demand and dim == "action":
                self.bad(where, "action: write one rule per action")
        wrong = [n for n in names if not known(n)]
        if wrong or not names or len(set(map(str, names))) != len(names):
            self.bad(where, "%s: unknown, repeated or missing name in %r" % (dim, value))
            return None
        atoms = []
        if scope == "every" and sum(len(tax["atoms"][n]) for n in names) > len(
                set().union(*(tax["atoms"][n] for n in names))):
            self.bad(where, "%s: with scope 'every' a category already covers its members; list "
                            "only the category" % dim)
        for name in names:
            atoms += [a for a in tax["atoms"][name] if a not in atoms]
        if kind == "all_except":
            atoms = [a for a in tax["atoms"]["any"] if a not in atoms]
        if demand and dim != "action" and scope is None and len(atoms) > 1:
            self.bad(where, "%s_scope is required here: 'some' (at least one kind of it), 'each' "
                            "(something of each name listed) or 'every' (all kinds)" % dim)
        return result(kind, names, atoms)

    def rule(self, item, index):
        where = "rules[%d]" % index
        item = self.obj(item, where, ("id", "segment", "quote", "modality", "actor", "action"),
                        ("data", "data_scope", "purpose", "purpose_scope", "recipient",
                         "recipient_scope", "when", "unless", "overrides", "assumptions"))
        if not item:
            return None
        rid = item["id"]
        if not isinstance(rid, str) or not RULE_ID.match(rid):
            self.bad(where, "id must look like R1")
            return None
        where = rid
        if rid in self.rules:
            self.bad(where, "duplicate rule id")
            return None
        if item["modality"] not in MODALITIES:
            self.bad(where, "modality must be one of " + ", ".join(MODALITIES))
            return None
        if not isinstance(item["actor"], str) or item["actor"] not in self.actors:
            self.bad(where, "unknown actor %r" % (item["actor"],))
        if item["action"] is None:
            self.bad(where, "action is required")
            return None
        demand = item["modality"] not in EXCLUSIONS
        chosen = {dim: self.selection(item, dim, key, where, demand) for dim, key in DIMENSIONS}
        source = self.cite(item, where, rid)
        unless = item.get("unless", [])
        if not isinstance(unless, list):
            self.bad(where, "unless must be a list of conditions")
            unless = []
        used = item.get("assumptions", [])
        if not isinstance(used, list) or any(
                not isinstance(a, str) or a not in self.assumptions for a in used):
            self.bad(where, "assumptions must list declared assumption ids")
            used = []
        overrides = item.get("overrides", [])
        if not isinstance(overrides, list):
            self.bad(where, "overrides must be a list")
            overrides = []
        if overrides and demand and any(
                chosen[d] and chosen[d]["kind"] != "any" and any(
                    len(part) > 1 for part in chosen[d]["parts"])
                for d in ("data", "purpose", "recipient")):
            self.bad(where, "an exception for only 'some' of a category does not say what it "
                            "exempts: use scope 'every' if it exempts all of it, otherwise set "
                            "it aside as ambiguous")
        for dim, key in DIMENSIONS[1:] if overrides and demand else ():
            pick = chosen[dim]
            if pick and pick["kind"] == "any" and len(pick["atoms"]) > 1 and (
                    pick["scope"] == "some" or dim == "data" and pick["scope"] is None):
                self.bad(where, "an exception that names no %s exempts all of it: say so with "
                                "%s_scope 'every', or name what it exempts" % (dim, dim))
        return {
            "id": rid, "number": int(rid[1:]), "modality": item["modality"],
            "actor": item["actor"], "select": chosen,
            "unconditional": demand and item.get("when") is None,
            "when": self.cond(item.get("when"), where + ".when"),
            "unless": [self.cond(c, "%s.unless[%d]" % (where, i)) for i, c in enumerate(unless)],
            "raw_overrides": overrides, "overrides": [], "assumptions": used, "source": source,
        }

    def link_overrides(self):
        for rid, rule in self.rules.items():
            for i, item in enumerate(rule.pop("raw_overrides")):
                where = "%s.overrides[%d]" % (rid, i)
                item = self.obj(item, where, ("rule", "basis"))
                if not item:
                    continue
                target = item["rule"]
                if not isinstance(target, str) or target not in self.rules or target == rid:
                    self.bad(where, "unknown rule %r" % (target,))
                    continue
                if not isinstance(item["basis"], dict) or "assumption" in item["basis"]:
                    self.bad(where, "precedence must be stated by the text: cite the wording "
                                    "that creates the exception")
                    continue
                basis = self.basis(item["basis"], where + ".basis", rid)
                rule["overrides"].append({"rule": target, "basis": basis})
        for rid, rule in self.rules.items():
            for link in rule["overrides"]:
                if self.rules[link["rule"]]["overrides"]:
                    self.bad(rid, "overrides %s, which overrides another rule; chains of "
                                  "precedence are not supported" % link["rule"])

    def load(self):
        raw = self.obj(self.raw, "policy", ("schema", "documents", "actors", "actions", "rules"),
                       ("data", "purposes", "recipients", "conditions", "events", "facts",
                        "assumptions", "set_aside", "observations"))
        if not raw:
            raise InputError(self.problems)
        if raw["schema"] != SCHEMA:
            raise InputError("schema must be %r" % SCHEMA)
        docs, self.segments = self.documents()
        self.assumptions = {}
        for key, value in self.mapping("assumptions").items():
            if not ASSUMPTION_ID.match(key):
                self.bad("assumptions", "id %r must look like A1" % key)
            elif self.string(value, "assumptions." + key):
                self.assumptions[key] = value
        self.actors = self.labels("actors")
        self.conditions, self.events = self.labels("conditions"), self.labels("events")
        self.taxonomies = {key: self.taxonomy(key) for _, key in DIMENSIONS}
        if self.problems:  # later checks would only repeat these
            raise InputError(self.problems)
        facts = []
        for i, item in enumerate(self.listing("facts")):
            where = "facts[%d]" % i
            item = self.obj(item, where, ("id", "holds", "basis"))
            if not item:
                continue
            if not isinstance(item["id"], str) or not FACT_ID.match(item["id"]) or any(
                    f["id"] == item["id"] for f in facts):
                self.bad(where, "id must look like F1 and be unique")
                continue
            facts.append({"id": item["id"], "cond": self.cond(item["holds"], where + ".holds"),
                          "basis": self.basis(item["basis"], where + ".basis", item["id"])})
        self.rules = {}
        for i, item in enumerate(self.listing("rules")):
            rule = self.rule(item, i)
            if rule:
                self.rules[rule["id"]] = rule
        self.link_overrides()
        aside = []
        for i, item in enumerate(self.listing("set_aside")):
            where = "set_aside[%d]" % i
            item = self.obj(item, where, ("segment", "kind", "reason"), ("quote",))
            if not item:
                continue
            if item["kind"] not in SET_ASIDE:
                self.bad(where, "kind must be one of " + ", ".join(SET_ASIDE))
                continue
            self.string(item["reason"], where + ".reason")
            source = self.cite(item, where, item["kind"], quote_required=False)
            aside.append({"kind": item["kind"], "reason": item["reason"], "source": source,
                          "whole": "quote" not in item})
        noticed = []
        for i, item in enumerate(self.listing("observations")):
            where = "observations[%d]" % i
            item = self.obj(item, where, ("note", "sources"))
            if not item:
                continue
            self.string(item["note"], where + ".note")
            sources = item["sources"]
            if not isinstance(sources, list) or not 0 < len(sources) <= MAX_PARTS:
                self.bad(where, "sources must list the passages the note is about")
                continue
            cited = [self.obj(s, "%s.sources[%d]" % (where, n), ("segment", "quote"))
                     for n, s in enumerate(sources)]
            noticed.append({"note": item["note"], "sources": [
                self.cite(s, "%s.sources[%d]" % (where, n), None)
                for n, s in enumerate(cited) if s]})
        if self.problems:
            raise InputError(self.problems)
        policy = Policy()
        policy.documents, policy.segments = docs, self.segments
        policy.assumptions, policy.actors = self.assumptions, self.actors
        policy.conditions, policy.events = self.conditions, self.events
        policy.taxonomies, policy.facts = self.taxonomies, facts
        policy.rules, policy.set_aside = list(self.rules.values()), aside
        policy.observations = noticed
        return policy


def load(path):
    raw = read_json(path)
    return _Loader(raw, os.path.dirname(os.path.abspath(path))).load()
