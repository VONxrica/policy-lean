# policy.json

`init` creates this file with the documents filled in. Unknown keys, unknown
names and quotes that do not occur in the source are errors. Empty sections may
be left out.

```json
{
  "schema": "policy-lean/v0.1",
  "documents": [ …written by init, do not change… ],

  "assumptions": { "A1": "Selling data is one way of sharing it." },

  "actors":     { "service": "We (Acme)" },
  "actions":    { "share": {"label": "share"},
                  "sell":  {"label": "sell", "is_a": "share", "basis": {"assumption": "A1"}} },
  "data":       { "personal_info": {"label": "personal information"},
                  "email": {"label": "email address", "is_a": "personal_info",
                            "basis": {"segment": "PP-002", "quote": "such as your email address"}} },
  "purposes":   { "marketing": {"label": "marketing"} },
  "recipients": { "advertisers": {"label": "advertisers"} },
  "conditions": { "consent": "The user has consented to marketing" },
  "events":     { "closure": "The user closes the account" },

  "facts": [ {"id": "F1", "holds": {"any": ["adult", "guardian_consent"]},
              "basis": {"segment": "TOS-003", "quote": "…"}} ],

  "rules": [ {
    "id": "R1",
    "segment": "PP-004",
    "quote": "We delete your personal information within 30 days after you close your account",
    "modality": "must_not",
    "actor": "service",
    "action": "store",
    "data": "personal_info",
    "when": {"after": "closure", "from": "30 days"}
  } ],

  "set_aside": [ {"segment": "PP-001", "kind": "non_normative", "reason": "Title"} ],

  "observations": [ {"note": "Cites Article 6 for notices, but notices are in Article 7.",
                     "sources": [{"segment": "TOS-041", "quote": "under Article 6"}]} ]
}
```

## Names

Lower case letters, digits and `_`, starting with a letter. Rules are `R1`,
facts `F1`, assumptions `A1`. Labels are free text in the document's language.

## Categories: actions, data, purposes, recipients

- `is_a` puts an entry below another one. It needs a `basis`: a citation
  (`segment` + verbatim `quote`) or a declared `assumption`.
- A category always has unnamed other members, so "we collect personal
  information" and "we never collect email addresses" are compatible. If the text
  gives a closed list ("personal information *means* A and B"), add
  `"exhaustive": <basis>` to the category.
- Two entries without a common branch are unrelated and never compared. `validate`
  and the report ask about those whose rules could clash (*Questions to settle*), the
  likeliest first.
- Labels within a section must differ. One thing gets one name.

## Rules

| Key | |
|---|---|
| `segment`, `quote` | The words this rule comes from. Verbatim; whitespace may differ. Quote the smallest span that carries the rule, so that the rest shows up as uncovered. |
| `modality` | `must`, `does` (demand) · `must_not`, `does_not` (exclude) · `may` |
| `actor`, `action` | One name each |
| `data`, `purpose`, `recipient` | A name or a list; omit when the text names none |
| `data_scope`, `purpose_scope`, `recipient_scope` | Only for `must`, `does`, `may`, and required when more than one kind is meant (a list, or a category with members). `"some"`: at least one kind of it. `"each"`: something of each name listed. `"every"`: all kinds. |
| `when` | A condition. Omit it when the text states none; write `"always"` only when the text says "always", "in any case", "forever". See below. |
| `unless` | A list of conditions, for exceptions the text states; any of them switches the rule off. A rule with `unless` but no `when` is still a general statement. |
| `overrides` | `[{"rule": "R1", "basis": {segment, quote}}]`: this rule wins over R1 where both apply. The quote must be the wording that creates the exception. An overridden rule cannot itself override others. A demand that overrides must say what it exempts: name the data, or set `data_scope` to `"every"`. |
| `assumptions` | Assumption ids this reading depends on |

Exclusions also accept lists for every dimension and
`{"all_except": ["name", "email"]}`.

An omitted `data`, `purpose` or `recipient` means: an exclusion covers all of
them; a demand is met by any one of them. For "to anyone", "for any purpose" in a
demand or permission, omit the name and set the scope to `"every"`.

**No `when` on a demand or permission** marks a general statement: "We store your
email address." If another rule limits it ("we delete it 30 days after you
leave"), that is how policies are written, not a contradiction. The result is

- a note for `does` and `may`,
- AMBIGUOUS for `must`, and for all three if the limit is the default: an exclusion
  without `when`, even one with `unless`, or one that applies when no condition
  holds and no event has happened; also if its parts can only be kept in different
  situations,
- a CONTRADICTION (for `may`: AMBIGUOUS) if something the statement lists is excluded
  wherever it applies.

Exclusions without `when` apply always.

## Conditions

| Form | Holds when |
|---|---|
| `"consent"` | the named condition holds |
| `{"not": C}` `{"all": [C, …]}` `{"any": [C, …]}` | as usual |
| `{"after": "closure"}` | the event has happened |
| `{"after": "closure", "from": "30 days", "until": "90 days"}` | at least 30 and less than 90 days have passed since |
| `{"not": {"after": "closure"}}` | the event has not happened |
| `"always"` | in every situation |

One condition may have at most 150 parts.

Durations are a whole number of hours, days, weeks, months or years: `"1 year"`,
`"90 days"`. Keep the unit of the text. A year is 12 months; a month counts as 730
hours, and if its real length (28 to 31 days) matters, the result is AMBIGUOUS.

## Facts

A fact limits which situations are considered. Use one only to relate conditions:
one of two must hold (`{"any": ["adult", "guardian_consent"]}`), or two exclude each
other (`{"not": {"all": ["free_plan", "premium_plan"]}}`). Never use a fact to remove an awkward case. A
fact based on an assumption cannot produce VERIFIED if the result depends on it.

## set_aside

| `kind` | For | Withholds VERIFIED |
|---|---|---|
| `non_normative` | headings, contact details, explanations | no, but counted at the top of the report |
| `definition` | a definition that changes no rule or category ("a device id is not a name") | no, but listed |
| `ambiguous` | several readings, or no definite content | yes: AMBIGUOUS |
| `unsupported` | clear, but not expressible here | yes: UNVERIFIED |

Add `quote` to set aside part of a segment.

## observations

Defects noticed while reading that no rule can express: a `note` and the passages it is
about, quoted verbatim. They are printed in the report. They do not count as accounting for
a passage and have no effect on the status.
