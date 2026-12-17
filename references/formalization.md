# Reading clauses

The proofs are only as good as the reading. These are the decisions that most
often go wrong.

## Demands, exclusions, permissions

| Wording | Modality |
|---|---|
| "we will / must / are required to", "하여야 합니다", "의무가 있습니다", "반드시" | `must` |
| "we collect / store / share / keep", plain "…합니다" ("수집합니다", "보관합니다") | `does` |
| "we do not / will not / never / must not", "하지 않습니다", "할 수 없습니다" | `must_not` |
| only with a word for "now": "we currently do not", "현재는 하지 않습니다" | `does_not` |
| "we may", "할 수 있습니다" | `may` |

`must` and `does` differ only for statements without a condition (below): there a
limit makes `must` AMBIGUOUS and `does` a note. `must_not` and `does_not` differ only
for `may`, which clashes with the first. Never turn "may" into `does`.

"Will" is a promise when the document binds the service by it ("we will ask for your
consent"). It is a description, and `does`, when it tells the reader what happens or how
something works ("replies sent through the app will be stored by both services"). Ask: if
this stopped being so, would it be a broken promise or an outdated explanation? If both
are plausible, say so in an assumption on the rule.

In the passive ("backups are kept for 30 days") the actor is whoever publishes the
document, unless the context says otherwise. That needs no assumption.

## Deletion is the end of storage

There is no delete action. "Delete", "erase", "destroy", "파기" all become
`must_not store`, starting when deletion must be complete:

| Text | Rule |
|---|---|
| delete immediately on closure | `must_not store`, `{"after": "closure"}` |
| delete within 30 days of closure | `must_not store`, `{"after": "closure", "from": "30 days"}` |
| keep for 90 days after closure | `does store` (`must` as above), `{"after": "closure", "until": "90 days"}` |
| keep for 90 days, then delete | both: `does store` until 90 days, `must_not store` from 90 days |
| keep for *up to* / *no longer than* 90 days, "may remain for another 90 days" | only `must_not store` from 90 days |
| keep as long as the account is active | `does store`, `{"not": {"after": "closure"}}`. If the same text lets the user delete single items earlier, that is the same kind of limit: put it into `unless`. |

"Without undue delay" and "지체 없이" name no number. Read them as "at once" only
together with a declared assumption listed on the rule, or set them aside.

A period often has no starting point ("records of disputes: 3 years"). Count from an event
for the creation of the record, with an assumption that says so. Do not count from
withdrawal or closure unless the text does.

"We **may** delete it" does not promise an end of storage and does not limit a duty to keep.
It cannot be expressed: set it aside as `unsupported`.

If the text separates copies ("from our live systems", "backups"), use
`store_live` and `store_backup` below `store`, each with that wording as its
`basis`. If it does not, deletion covers all copies.

### Copies held by others

A processor that stores data on behalf of the service holds the service's own copy: `store`,
actor the service. So "destroyed when you leave" meets "processor X keeps usage records until
the contract ends". Whether the promise was meant to reach that copy is an interpretation:
record it as one assumption and put it on these rules, so that a finding names it. A third
party that receives data for its own purposes is an actor of its own; promises of the service
do not bind it.

A processor's own, shorter period ("error records: 60 days") speaks only of that copy. As a
ban it would cover the service's copies too, so leave the ban out, say so in an assumption,
and formalize only that the copy is kept until then.

## Tables

Read a row as a sentence: its purpose, its data, its period. One row usually gives
`does collect`, `does use` and, from the period, the storage rules.

- The period belongs to the **purpose of that row**: put the purpose on the storage rules too,
  with an assumption. Otherwise "dispute records: 3 years" would clash with "sign-up:
  destroyed on withdrawal" merely because both rows mention the email address.
- A period without a purpose ("all of it is destroyed on withdrawal", a section about one kind
  of data) has no such limit: leave the purpose out.
- But such a rule is then never compared with a period whose sentence states no purpose ("we
  keep your email for a year after withdrawal") in a way that gives a conflict: keeping it for
  any *other* purpose satisfies both. If the two probably mean the same copy, record an
  `observation`.
- If the same data has two periods for the **same** purpose, in two tables or in a table and
  the text, that is what you are looking for. Compare the list of processors and transfers
  abroad with the main table, entry by entry.
- "Until withdrawal" in a period column means kept until then. It implies deletion afterwards
  only if the text says so somewhere ("we destroy data when the period in this table ends");
  cite or assume that.
- A cell with several items ("on withdrawal; logs after 90 days") gives one rule per item. An
  exception in the cell ("except …") belongs into `unless` or `all_except`.

## Lists with a lead-in

"We may restrict your access in the following cases:" gives its words to every item. Quote
the item in the rule, take modality and actor from the lead-in, and set the lead-in aside as
`non_normative` with the reason "lead-in of TOS-106 to TOS-112". If it carries content of its
own ("without prior notice"), it needs its own rule or entry.

## Only

"We collect **only** your name" is two rules with the same quote: `does collect`
name, and `must_not collect` `{"all_except": ["name"]}`.

"We use your data for marketing **only with** consent" is an exclusion:
`must_not use … purpose marketing`, `unless: ["consent"]`. It does not say that
marketing happens.

"We share data only with processors" likewise: `must_not share`, recipient
`{"all_except": ["processors"]}`. Every recipient that is not *below* `processors` then
counts as another one, so connect those that the text calls processors, and record an
assumption for a recipient the text leaves open.

Quote the word "only" in the rule, or the report shows a ban next to words that read as a
permission. If "only" stands under a heading or in a
passage about one topic ("When required by law: … we only share if compelled"), say in an
assumption whether it is limited to that topic. Read across the whole document, it bans
everything else the document allows.

"The only data we collect **is**…" works the same way.

## "We use X to …"

"We use your email address to send receipts" is `does use` email, purpose
`receipts`. "To handle disputes, we retain messages for 60 days" is `does store`
with that purpose. Keep the purpose: a ban for another purpose does not touch it, a ban
without one does. A bare statement of intent ("to improve our service") with no act
attached is `non_normative`.

A list of purposes is a list: `["receipts", "support"]`, scope `"each"`.

## With or without a condition

"We store your email address" states no condition: leave `when` out. Later
limits ("we delete it after you leave", "unless you object") then count as limits.
"We **always** keep…", "in any case", "regardless of" do not allow limits: give
the stated condition, or `"always"`. Put an exception in the same sentence into
`unless`, not into `when`; the statement still counts as general.

If a ban covers the same thing by default ("we share your email address with
partners" next to "we never share it, unless the law requires it"), the result is
AMBIGUOUS, not a note. Do not move words between `when` and `unless` to avoid it.

Withdrawing consent is usually the end of a state: "until you withdraw consent" is
`"when": "consent"`, "we stop when you withdraw it" is `must_not`, `"unless": ["consent"]`. It
is an event only if a period runs from it ("within 30 days of withdrawal").

Condition or event? A state ("with consent", "on the free plan") or "when you do X"
in the sense of *while* is a condition. Something that happens once and after which
the rule goes on ("once you close your account", "from delivery", "접수되면") is an
event, also if no period is counted. "Each time you open the app" is a condition; a
frequency ("once a month") is unsupported.

For an exclusion, `"unless": ["consent"]` and `"when": {"not": "consent"}` mean the
same. Follow the wording.

## Some, each, every

| Wording | Scope |
|---|---|
| "we collect personal information" (a category, no list) | `some` |
| "we collect your name and contact details" (a list) | `each` |
| "we store **all** your data", "share with **all** partners", "for **any** purpose" | `every` |
| a category the text has defined by a closed list ("*Account data* means A, B and C" … "we store your account data") | `every` |
| "we share it with a partner", "with one or more partners" | `some` |

Exclusions always cover everything.

"Your data", "your content", with nothing more: `every` if the sentence is about keeping,
deleting or protecting it, because it speaks of all of it. `some` if it is about collecting,
using or sharing, because nobody reads "we share your data with partners" as all of it. With
`some`, a ban on one kind ("we never share your email address") cannot clash, since another
kind would do. Mention in your answer when such a ban exists.

## Names decide what gets compared

- One concept, one name, across all documents. If the privacy policy says
  "closes the account" and the terms say "terminates the agreement", decide whether
  that is one event; if you merge them, record the assumption. Wordings that differ
  only in grammar need none. An assumption about a condition, event or label goes on
  every rule that uses it.
- "Third parties" contains partners, advertisers and usually processors. Connect
  them with `is_a`. Whether a contracted processor counts as a third party is a
  classic dispute: follow the text's definition, otherwise record an assumption.
- `sell` is a kind of `share`.
- A part is not a kind. The last four digits are not card numbers, a hash is not an email
  address, unless the text treats them so. Give them names of their own without `is_a`.
- An entry has one parent only. Choose the one that matters for the rules.
- Name conditions positively (`consent`, not `no_consent`).
- Do not add conditions the text does not mention.
- Conditions are independent unless a fact relates them. Two that cannot hold
  together ("Free plan", "Premium plan") need a fact citing the text. If the text
  does not say it, the fact is an assumption, and a result that depends on it is
  AMBIGUOUS. With exactly two options, one condition and its negation is simpler.
  A duty of the user ("you must be at least 14") can be broken, so it does not show
  that a situation is impossible: no fact, or an assumed one.
- Conditions hold for the user as a whole. "Unless you publish *a* note" lifts
  the ban for that note only; say so in an assumption.
- A request the user may decline ("we may ask for your phone number") is `may
  collect`; note the reading as an assumption.

## Exceptions

Three forms, all requiring words in the text ("except", "unless", "however",
"notwithstanding", "다만", "제외하고", "불구하고"):

- in the same sentence: `unless`
- a later clause that says what happens instead: its own rule with `overrides`,
  quoting the exception wording. It must say what it exempts: "we share **some** of
  it" exempts nothing definite and is `ambiguous`. Exempting an action exempts the
  actions below it: precedence for `share` also covers `sell`.
- "In principle we do not share it. However, the following are exceptions: – with your
  consent – where the law requires it" ("원칙적으로 … 다만, 아래의 경우에는 예외로 합니다"): the
  ban, with the listed cases in its `unless` if they are conditions. If the cases name
  recipients or data, write one `may` rule per case with `overrides`, quoting the sentence
  that announces the exceptions.
- "where required by law": a condition such as `law_requires`, used in `unless`

If two clauses clash and nothing in the text ranks them, that is the
contradiction you are looking for. Do not repair it with an `overrides`, a fact or
an extra condition.

## Definitions

"Personal information includes X" is `is_a` with that quote as its basis; use
`exhaustive` only for a closed list: "means", "consists of", "nothing else",
"…을(를) 말한다", "…라 한다" after a complete list. Wording that only makes sense if one
thing is a kind of another ("notwithstanding the third-party rule, we share with
the tax office") may serve as the basis too.

A definition that adds no category ("a device identifier is not a name", or one with a
single member, where the two are simply one name) is set aside as `definition`.

## Set these aside

| Text | Kind |
|---|---|
| "reasonable period", "as long as necessary", "where appropriate", "etc.", "등" where the open end matters | `ambiguous` |
| one-off acts with a deadline ("refund within 7 days"), amounts, counts, frequencies, order of steps | `unsupported` |
| contract clauses with an effect of their own: termination, suspension, liability, governing law, user duties | `unsupported` |
| rights and duties of the user ("you can ask for a copy") | `unsupported`; what the service must do in response may be a rule |
| headings, contact details, dates, purpose statements | `non_normative` |

For a vague period, set the whole clause aside: in "We keep logs for as long as
necessary" nothing definite is left once the period is removed. If the vague clause still
disagrees with another one ("destroyed at once" and "moved to a separate database for a
certain period"), record an observation too. `does store` logs
without a `when` would add something the text does not say.

A remainder without content of its own ("in this policy") joins the quote of the rule
it belongs to. Anything that could change the rule must not be hidden that way.

Split a sentence that is partly expressible: formalize that part and set aside
the rest with its own `quote`. Say in `reason` what is unclear and, for
ambiguity, what the candidate readings are.

## Note what you see but cannot express

Reading closely shows defects that no rule can carry. On real documents they are often the
most useful part of the result. Put each into `observations`, with the passages quoted:

- a reference to an article, section or table that does not exist or is about something else
- a term defined twice, or used but never defined; two lists that should agree and do not
- data that is used or passed on but that no clause says is collected
- dates that have passed, or that do not fit each other
- two clauses that clash but are `unsupported` ("without notice" in one article, "after notice
  and a chance to explain" in another)
- periods or copies whose relation the text leaves open

Only what the text shows, with quotations: no guesses about practice, no comments on
lawfulness. They are printed as notes and never change the status. Tell the user that they
were read, not proved.
