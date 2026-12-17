# What is proved, and how to check it

## The question

A single satisfying example is not enough. "Delete at once on closure" and "keep
for 90 days after closure" are both satisfied by a user who never leaves. So
PolicyLean separates what the service cannot choose (the **situation**: which
conditions hold, how long ago events happened) from what it can choose (its
**behaviour**: which acts it performs).

| Result | Statement proved in Lean |
|---|---|
| rules can be kept together (`Fulfillable`) | for **every** admissible situation there is a behaviour that keeps all rules |
| conflict (`ConflictIn p s`) | situation `s` is admissible and **no** behaviour keeps all rules there |
| scope of a conflict | `SatisfiableSomewhere` (situation-specific) or `NeverSatisfiable` (always) |
| minimal clash (`CoreConflictIn`) | the named rules clash in `s` on their own |
| rule or exception applies | there is an admissible situation where it does; otherwise proved dead |
| permission usable | whenever it applies, using it breaks no ban |
| general statement limited (`GeneralDemandMet` with `DemandBlockedIn`) | each thing it asks for can be delivered in some situation, and not all of it in the one shown |
| … and where it can be kept (`DemandKeptIn`) | in the second situation shown, everything it asks for can be delivered together |
| general statement never kept (`DemandNeverMet`) | something it asks for is excluded wherever the statement applies |

Situations range over unbounded time. `Decision.lean` proves that checking the
finitely many regions between the thresholds in the rules is enough; the
generated theorems use that proof and the Lean kernel evaluates the rest.

## Trust

Trusted: the Lean kernel, `lean/PolicyLean/Semantics.lean` (the definitions, about
250 lines, written to be read), the generator in `scripts/`, and **the reading in
`policy.json`**.

Not trusted: the search for answers. Each answer becomes a theorem, and a wrong
one is rejected. Then the result is UNVERIFIED.

Every run checks that

- the Lean core matches `lean/SHA256SUMS`
- every expected theorem exists and depends on nothing but `propext`,
  `Classical.choice` and `Quot.sound` (so no `sorry`, no extra axiom, no
  `native_decide`)
- at least one situation is admissible, and every rule, exception and precedence
  applies somewhere; otherwise results would be vacuous
- every word of every document given to `init` is accounted for
- the Lean version is the pinned one

Theorem statements come from the generator alone, so they cannot be weakened or
made circular without `recheck` noticing. `recheck` compiles the Lean core from
source in a new directory. It trusts the Python scripts it runs from, so run it
from a copy of PolicyLean you trust, not from one supplied with the results.

## Statuses

Per check, then for the document set, in this order:

1. failed proof or audit → UNVERIFIED, and no result is shown
2. a proved conflict → CONTRADICTION, even if other clauses are open. If clauses
   were left out, one of them might contain an exception; the report lists them.
   (Proved for months of average length but too large to decide for long or short ones
   → AMBIGUOUS, with the conflict shown.)
3. a permission voided by a ban, a general duty (`must`) that another rule limits, any
   general statement that meets an exclusion which is the default rather than a special
   case or whose parts were found to be deliverable only separately, an answer that
   changes with month length or with an assumed *fact*, or a clause set aside as
   ambiguous → AMBIGUOUS
4. omitted text, unsupported clauses, rules or exceptions that can never apply,
   questions too large to enumerate → UNVERIFIED
5. otherwise → VERIFIED

Every status is relative to the declared assumptions. Apart from facts, they do not
change the status, because a careful reading always needs some ("the content" in
both documents is the same thing). They are named in the first lines of the report.

A failed proof is never reported as a contradiction, and a failed search is never
reported as consistency.

## Recheck

```
python3 scripts/policylean.py recheck WORK            # regenerate, prove, compare
python3 scripts/policylean.py recheck WORK --replay   # plus leanchecker
```

Anyone with `WORK/policy.json`, `WORK/sources/` and this repository can do this.
`Policy.lean` is ordinary Lean and can be opened in an editor with
`lean/` as the project.

## Limits

- **The reading is not proved.** A wrong `policy.json` gives a right proof about the
  wrong rules. The report prints each rule next to its quotation for this reason.
- Each moment is judged on its own. Deadlines for one-off acts, counts, order of
  events and rules about the service's own earlier acts are not expressible.
- Events are independent: no "B always follows A" for times, only for conditions.
- Conditions are independent too, unless a fact relates them. A finding that needs
  two of them at once says so.
- Nothing connects actions with one another: sharing data after it should have been
  deleted is not noticed.
- Two names for one thing are never compared. *Questions to settle* lists pairs of
  rules that differ in one respect only, could meet, and would then clash. The order is a
  heuristic: level of the consequence, shared words in the labels, different documents.
  `details.md` has the whole list and all unconnected names. *Look twice* is a word list.
  None of this is complete.
- One question may involve at most 4096 situations (about ten independent
  conditions) and an estimated 4 million steps: situations times acts, rules and parts of
  conditions, with measured weights. Acts that no relevant rule tells apart count once.
  Larger questions are reported as "Not decided", with the conditions and rules involved.
  If sampling finds a conflict all the same, it is proved and reported, with the remark
  that there may be more.
- Lean runs with a time, step and memory limit and a reduced environment, not in a
  sandbox. The generated file contains only validated names and numbers.

## When Lean stops early

The limit that should decide is a number of **steps** per theorem (`maxHeartbeats` in
`Policy.lean`). It counts small allocations, which do not depend on the machine, so
everybody gets the same result. The memory limit (6 GB) is above what the steps allow and
only protects the computer. The time limit is `--timeout`, 600 seconds per run by default.

The limits on questions above are set so that a policy that passes them stays below these.
They rest on an estimate, not on a proof. If Lean does stop, nothing in that file counts, also
not a conflict that the search had found elsewhere. Such a failure gives UNVERIFIED with the name of the theorem. It is not a finding and not a sign of
tampering. What helps:

- close other programs, if memory ran out; raise `--timeout`, if time did
- look up the rule in the theorem's name (`demand_R14`) and see whether its scope `every`
  is meant; it multiplies the work by the number of kinds
- check fewer documents together, and say so in the answer
- report it, with `policy.json` if you can share it
