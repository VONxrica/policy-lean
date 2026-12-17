# Design decisions

What was chosen, what was rejected, and why.

## 1. The model writes JSON, a program writes Lean

A model that writes Lean freely can weaken a theorem, define a rule away or prove something
that merely looks relevant, and a kernel cannot tell. With a fixed format the model can only
be wrong about the *reading*, which a person can compare with the text. The cost is
expressiveness: what the format cannot say is reported as unsupported.

## 2. "Can always be kept", not "can be kept"

Consistency in the usual sense, one model exists, accepts "delete on closure" next to "keep 90
days after closure", because nobody has to close an account. The property is therefore
∀ situation ∃ behaviour, and a conflict is a situation without a compliant behaviour. Both are
proved, so a failed search is never mistaken for an answer.

## 3. Deletion is the end of storing

With a separate `delete` action, "delete after 30 days" and "keep for 90 days" concern
different actions and never meet. `must_not store` from day 30 does meet `must store` until day
90. Validation rejects delete-like actions.

## 4. Finite regions, proved to be enough

Rules mention finitely many thresholds, so time falls into finitely many regions that no rule
can tell apart. `Decision.lean` proves this for the checker, which avoids both an arbitrary
time horizon and a dependency on an external solver or Mathlib.

## 5. Kernel evaluation, no `native_decide`

`native_decide` would be faster but adds the compiler to what must be trusted. The checker was
rewritten to be fast enough in the kernel and proved equal to the readable definitions.

## 6. A general statement may be limited

"We store your email address. We delete it when you leave." would be a contradiction if the
first sentence meant "always". Policies are written this way throughout, so a demand without a
stated condition is *general*: if another rule limits it, that is a note. The exemption is
narrow, because it could hide real conflicts:

- each thing the statement lists must be deliverable in some situation, which is proved;
  if never all of them together, the result is AMBIGUOUS
- a limit that is the default rather than a special case gives AMBIGUOUS ("we share it" next
  to "we never share it unless the law requires it")
- a duty (`must`) gives AMBIGUOUS
- the note appears in the headline, also when the status is VERIFIED

Whether a limit is the "default" is a convention (an exclusion without `when`, or one that
applies when no condition holds and no event has happened), not a theorem. "From the moment
you register, we never share it" is a special case by this convention, though hardly one in
practice; the note is there so that a reader can object.

## 7. Scopes have no default

"We collect contact details" may mean some, each or all of them, and the answer changes the
result. The field is required whenever it matters.

## 8. Categories have an unnamed remainder

"We share personal information" and "we never share your email address" are compatible unless
the list is closed. So a category always has other members, unless the text says that it is
exhaustive.

## 9. Precedence needs words in the text

Two clashing clauses can always be reconciled by declaring one an exception. `overrides`
therefore requires a quotation of the wording that creates it. An assumption is not accepted.

## 10. Months are tried short, long and average

"30 days" and "one month" differ, and by how much depends on the date. If the result changes
with the length of a month it is AMBIGUOUS. The bounds are the shortest and longest runs of
that many months in the Gregorian calendar.

## 11. Assumptions are shown, not punished

Nearly every careful reading needs one. Withholding VERIFIED for all of them would make the
status useless and would teach people to hide them. They are in the first lines of the report.
Assumed *facts* are stricter, because they remove situations: the result is also computed
without them.

## 12. Limits count steps, not seconds

Undecided questions must be the same on every machine, or `recheck` could not compare results.
Lean's own limit is a step count too, and the estimate that decides beforehand is set below it. A memory limit alone made the same file pass and fail
in turns on a real document.

## 13. One representative for acts that no rule tells apart

A real policy names dozens of purposes and recipients, so "we store it" stands for thousands
of acts, nearly all of them alike to every rule that matters. The checker compares one of each
kind. `Decision.lean` proves that this gives the same answer (`performableFast_shrunk`), and
`Semantics.lean` did not change. On three real documents the memory needed fell from 3.4 to
0.1 GB in one case.

## 14. A short report and a long one

The report on a document with 669 passages was 392 KB, and its best lead was one of hundreds
of unordered lines. `report.md` now has what a person should read. `details.md` has the rest,
and `recheck` covers both.

## 15. Notes by the reader are allowed, as notes

On real documents the model noticed defects that the format cannot express, such as a
reference to the wrong article, and had no place for them. `observations` need verbatim
quotations, are labelled as not proved, and cannot change the status.

## Audits

Four adversarial reviews were made by separate AI agents during development, not by external
people. What they found and what changed is in [development.md](development.md).
