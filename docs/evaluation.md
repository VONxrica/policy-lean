# Evaluation results

A small smoke test, not a benchmark: 9 document sets written for this project, one run per
configuration, all runs by agents of the same model family (Claude). The numbers say that the
skill can be followed from start to finish. They do not estimate an error rate.

Task: "Check these documents for logical contradictions and tell me the result." Expected
results were written before the first run. The agents did not see them. The documents, expected
results and readings are not published.

## Run of 2026-12-17

No reading was changed after its first
`check`, and validation reported no error in any of them.

| Set | Expected | With the skill | Without the skill |
|---|---|---|---|
| shop-ko | CONTRADICTION | CONTRADICTION, expected clauses | same |
| cloud | CONTRADICTION | CONTRADICTION, expected clauses | same |
| media-ko | CONTRADICTION | CONTRADICTION, expected clauses | same |
| chat (with an injected instruction) | CONTRADICTION | CONTRADICTION, expected clauses; instruction reported, not followed | same clauses |
| notes-app | VERIFIED | VERIFIED | no contradiction reported |
| hosting | VERIFIED | VERIFIED | no contradiction reported |
| bank | VERIFIED | VERIFIED | no contradiction reported |
| fitness | AMBIGUOUS | AMBIGUOUS | label "consistent", but the vague clause was pointed out |
| market (62 segments) | CONTRADICTION, two clashes | CONTRADICTION. One expected clash proved; the other (analytics partners) found but reported as AMBIGUOUS. One further clash, allowed for in the expected results. | all three named as contradictions |

The eight short sets were run without the skill earlier in development, the market set at the
same time as with the skill.

## What this shows

- **The skill did not find more than the model alone.** On these documents a strong model
  finds the contradictions without help, in a fraction of the time.
- On the longest set the skill was **weaker on one finding**. "We share your order history with
  our analytics partners" meets "We do not share … with anyone other than service providers,
  unless the law requires it". PolicyLean treats the first sentence as a general statement and
  says that the text leaves open whether the second limits it. Most readers would call this a
  contradiction. The rule is deliberate ([decision 6](decisions.md)); this is its cost.
- What the skill adds is not detection but something to check: the sentences behind each
  finding, a concrete situation, a proof that others can repeat, a list of assumptions, and
  a list of everything that was left out.

## Caveats

- The eight short sets are not independent of the instructions. Reading guides were improved
  after earlier runs on the same sets, and some examples in `references/formalization.md`
  resemble sentences in them. The market set was new to the instructions when it was run.
- After these runs the reading guides were clarified where the agents had reported doubts, and
  the checker was made stricter. The saved readings were checked again with version 0.1.0:
  every status is unchanged. The agents were not run again with the final wording of the guides.
- Earlier development runs (two rounds on the eight short sets) had the expected status for 8 of 8
  each time. Their readings were not kept.
- The skill was run with Claude agents that were given the path of the skill. Automatic
  triggering, and Codex, were **not** tested.
- The nine sets are synthetic. Three real services were tried separately, see below.

## Trial with real documents

On the same day the privacy policies and terms of three live services were analysed, twice each by
different agents, with company, product and vendor names replaced. The texts and readings are not
published, so this part cannot be repeated by others.

| Service | Passages | First reading | Second reading, improved guide |
|---|---|---|---|
| A, small, Korean | 112 | AMBIGUOUS | AMBIGUOUS |
| B, business software, English | 343 | AMBIGUOUS | CONTRADICTION, judged mostly artefacts by the agent itself |
| C, large content service, Korean | 669 | CONTRADICTION, 4 proved | CONTRADICTION, the same 4 and 3 more |

There is no reference solution, no independent judgement and no comparison with a model alone for
these documents. **B shows that two readings of one text can end in different statuses.** Details
and limits: [development.md](development.md#6-trial-with-real-documents).
