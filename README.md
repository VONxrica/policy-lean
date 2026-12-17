# PolicyLean

**English** · [한국어](README.ko.md)

**AI writes your apps. AI writes your policies. Lean checks the logic.**

*We verify logic, not legality.*

PolicyLean is an Agent Skill for Claude Code and Codex. It reads privacy policies and
terms of service, turns their clauses into a small formal model, and uses
[Lean 4](https://lean-lang.org) to prove either that the rules can all be kept together, or
that there is a concrete situation in which they cannot.

> PolicyLean verifies logical properties of a formalized specification. It does **not**
> guarantee that the natural-language text was interpreted correctly, that the policy is
> lawful, or that the actual service follows it. It is not legal advice.

Status: 0.1.0, a first version. Read [Limits](#limits) before relying on it.

## The problem

Policies are often written in pieces, at different times, and increasingly by a language
model. The pieces can disagree:

> **Privacy policy:** When you close your account, we delete your data within 30 days.
>
> **Terms of service:** To handle complaints, we keep your notes for 90 days after you close
> your account.

Both sentences look reasonable. From day 30 to day 90, no service can keep both. You can
ask a language model whether two documents contradict each other, and it will often be
right. What you get is an opinion: you cannot check it without redoing the work, and you
cannot see which sentences were skipped.

PolicyLean splits the job. The model does what it is good at, reading. Everything after that
is deterministic and can be repeated by someone who does not trust the model, or you.

## An example

[`examples/acme-notes`](examples/acme-notes) contains two short documents, the reading, the
generated Lean file and the report. The output of `check` is:

```
CONTRADICTION
  - R6 conflicts with R3, assuming A1.
  - R8 conflicts with R4.
  - R7: Permits something that is forbidden in some situation (R5). The text does not say which one prevails.
  - R2: Read as a general statement with limits (R3): it can be kept in some situations, not in all.
Rests on: 1 assumption (A1); 2 passages set aside as non-normative
What was checked: 8 rules, read from 8 (73 %) of 11 passages. Not expressible here and so not checked: 0 (0 %). …
```

The [report](examples/acme-notes/report.md) explains each finding next to the sentences it
came from:

> Cannot be met in the situation below without breaking R3.
>
> - **R6** (TOS-002): "To handle complaints, we keep your notes for 90 days after you close your account."
>   - Read as: We (Acme Notes) · MUST · **store** · data: notes · when: less than 90 days after "The user closes the account" · assuming A1
> - **R3** (PP-005): "When you close your account, we delete your data within 30 days."
>   - Read as: We (Acme Notes) · MUST NOT · **store** · data: any kind of: your data · when: at least 30 days after "The user closes the account"
>
> Situation: "The user closes the account": 31 days ago.

The statement that Lean proved is in [`Policy.lean`](examples/acme-notes/Policy.lean):

```lean
theorem demand_R6 : DemandBlockedIn policy R6 (situation [] [(0, some 744)]) :=
  blocked_of_check (situation [] [(0, some 744)]) (by decide +kernel)
```

[`examples/ondam-ko`](examples/ondam-ko) is a Korean policy whose exception ("다만, …") is
recognised as one. Its result is VERIFIED.

## Installation

You need Python 3.9 or newer (no packages) and
[elan](https://github.com/leanprover/elan), the Lean version manager. The pinned Lean version
(4.37.0) is downloaded on first use. After that, PolicyLean needs no network. It does not
use Mathlib.

The directory must be called `policy-lean`.

**Claude Code**

```sh
git clone https://github.com/VONxrica/policy-lean ~/.claude/skills/policy-lean
```

**Codex**

```sh
git clone https://github.com/VONxrica/policy-lean ~/.agents/skills/policy-lean
```

or `.agents/skills/policy-lean` inside a repository.

**Either, with the [skills](https://github.com/vercel-labs/skills) CLI** (needs Node.js)

```sh
npx skills add VONxrica/policy-lean
```

This third-party tool sends anonymous usage data unless `DISABLE_TELEMETRY=1` is set.

To check your copy (a few minutes): `~/.claude/skills/policy-lean/scripts/verify.sh`

## Usage

In either agent, ask in your own words:

> Check privacy.md and terms.md for contradictions.

> 개인정보 처리방침이랑 이용약관에 서로 모순되는 조항이 있는지 검토해줘.

In Claude Code you can also type `/policy-lean`, in Codex `$policy-lean`. The agent fills in
one file, `policy.json`; the rest is done by four commands that you can run yourself:

```sh
P=~/.claude/skills/policy-lean/scripts/policylean.py
python3 $P init --doc PP=privacy.md --doc TOS=terms.md --out work   # number the sentences
python3 $P validate work                                            # read the reading back
python3 $P check work                                               # prove, audit, report
python3 $P recheck work --replay                                    # anyone: reproduce it
```

| Status | Exit code | Meaning |
|---|---|---|
| `VERIFIED` | 0 | Every sentence is accounted for, and the formal rules can all be kept together in every situation. General statements that another rule limits ("we store your email", "we delete it when you leave") can be kept in some situations, and are listed. |
| `CONTRADICTION` | 10 | Lean proved a situation in which the formal rules cannot all be kept |
| `AMBIGUOUS` | 11 | The answer depends on how the text is read |
| `UNVERIFIED` | 12 | Something is missing, undecided or vacuous. Not evidence of a contradiction. |

Every status is relative to the reading and to the assumptions listed at the top of the
report. `report.md` is the part to read. It also lists questions that the reading left open and
defects that the agent noticed but could not express. `details.md` has every rule, check and
passage.

## How it works

```
documents ──► numbered sentences ──► policy.json ──► Policy.lean ──► Lean kernel ──► report
                 (script)           (the AI agent)    (script)       + audit       (script)
```

1. **The model writes data, not proofs.** `policy.json` contains rules with a fixed set of
   fields. Every rule must quote its sentence verbatim, and every word of the source must
   be used, or set aside with a reason. The model never writes Lean and never chooses a
   status.
2. **Choices are separated from circumstances.** A *situation* is what the service cannot
   choose: whether the user consented, how long ago the account was closed. A *behaviour* is
   what it can choose. "All rules can be kept" means: for **every** situation there is a
   behaviour that keeps them. One satisfying example is not enough. "Delete at once on
   closure" and "keep for 90 days after closure" are both satisfied by a user who never
   leaves.
3. **Search is not trusted.** Python looks for conflicts. Each answer, in either direction,
   becomes a theorem that Lean accepts or rejects. If Lean rejects anything, the result is
   `UNVERIFIED`.
4. **Time is unbounded.** [`Decision.lean`](lean/PolicyLean/Decision.lean) proves that
   checking the finitely many regions between the deadlines in the rules covers all times.
5. **The proof is audited.** No `sorry`, no extra axioms, no `native_decide`, an unmodified
   core, the pinned Lean version, no rule or exception that can never apply, no empty set of
   situations.

The definitions that give the results their meaning are in one commented file of about 250
lines, [`Semantics.lean`](lean/PolicyLean/Semantics.lean). More:
[what is proved](references/verification.md), [how clauses are read](references/formalization.md),
[the file format](references/schema.md), [design decisions](docs/decisions.md), [how it was built
and checked](docs/development.md) ([한국어](docs/development.ko.md)).

## Tests and evaluation

`scripts/verify.sh --replay` checks the pinned core, rebuilds it, runs all 118 tests and reproduces
both examples, with proofs replayed by `leanchecker`. The GitHub Actions workflow does the same on
Linux and macOS.

- **37 policy cases** ([`tests/cases`](tests/cases)) with expected results: direct, conditional, temporal and cross-document
  contradictions, valid exceptions, ambiguity, vacuous rules, calendar effects, prompt injection.
- **81 other tests** ([`tests/test_integrity.py`](tests/test_integrity.py)): a search that lies in either direction, `sorry` and extra axioms, edited results and sources, malformed input,
  memory and step limits, and what the report must disclose.

The last two tests of the second group compare implementations on random policies. A longer run
(seeds 61 to 64) found no disagreement:

- 800 policies: the Lean kernel accepted every answer of the Python search.
- 20,000 policies: the classification equalled that of a second, brute-force implementation.

**Does the skill read well?** We ran a small smoke test: nine document sets, one run each, with
agents of one model family. Eight had the expected result. On the ninth, the longest, one of two
expected contradictions was reported only as `AMBIGUOUS`. The same model **without** the skill
found all the contradictions too, and faster. So PolicyLean has shown no advantage in *finding*
contradictions. What it adds is a result that others can check. Details, including the
weaknesses of this evaluation: [`docs/evaluation.md`](docs/evaluation.md).

**Does it run on real documents?** We tried the policies and terms of three live services (112 to 669
passages, names removed). It runs, in seconds to about half a minute. Whether its findings are right was not judged by
anyone independent, and one of the three got a different status on a second reading. See
[the development record](docs/development.md#6-trial-with-real-documents).

## Limits

- **A wrong reading gives a right proof about the wrong rules.** This is the main risk, and
  Lean cannot see it. `details.md` prints every rule next to its quotation so that you can
  compare them.
- **Two readings of the same documents can give two different results.** It happened in our
  trial with real documents. Treat a finding as a place to look, not as a judgement.
- It finds clashes between *rules about handling data*: who may or must collect, store, use or
  share what, for which purpose, with whom, when. One-off deadlines ("refund within 7 days"),
  amounts, the order of events, liability or termination clauses are not expressible. They are
  reported as unsupported, and the result is then at most `UNVERIFIED` or a finding.
- Most real policies contain vague clauses ("as long as necessary"). Expect `AMBIGUOUS` or
  `UNVERIFIED` for a complete real document more often than `VERIFIED`. The findings are still
  useful.
- A sentence without a condition ("we store your email") is read as a general statement that
  other rules may limit. If the limit is hardly a limit ("from the moment you register, we
  never do"), you get a note or `AMBIGUOUS`, not `CONTRADICTION`.
- Two different names for one thing are never compared. The report asks about the pairs most
  likely to matter, in an order that is only a heuristic.
- Conditions and events are independent unless the text relates them, so a finding may need a
  coincidence that cannot happen. The report says so when a finding needs more than one.
- Sharing data that should have been deleted already is not noticed: nothing connects storing
  with the other actions.
- About ten independent conditions can meet in one question, fewer if many rules with long
  conditions do. Larger questions are reported as undecided.
- A period tied to a purpose (a row of a retention table) and a sentence without one are not
  reported as a clash: keeping the data for another purpose satisfies both.
- Lean runs with limits on steps, memory and time, not in a sandbox. The generated file contains only
  validated names and numbers, no text from the policy.

## Related work

PolicyLean is neither the first tool to look for contradictions in privacy policies nor the
first to apply Lean to rules. No code was taken from these projects.

- [PolicyLint](https://github.com/benandow/PrivacyPolicyAnalysis) (Andow et al., USENIX
  Security 2019) finds internal contradictions in privacy policies with natural language
  processing and ontologies, for many policies at a time. Its ontologies of data types and
  recipients play the part that categories play here.
- [LegalLean](https://github.com/edu-ap/legal-lean) encodes laws in Lean 4 types, with an
  explicit boundary for what cannot be formalized.
- [LeanGuard](https://github.com/DebarghaG/LeanGuard) and
  [Lean-Agent Protocol](https://github.com/arkanemystic/lean-agent-protocol) check the actions of
  AI agents against Lean policies at run time. PolicyLean checks documents and never runs
  against a live service.
- Lean skills for agents: [leanprover/skills](https://github.com/leanprover/skills),
  [lean4-skills](https://github.com/cameronfreer/lean4-skills),
  [LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills).
  They help an agent write Lean. In PolicyLean the agent does not write any.
- The file layout follows the [Agent Skills](https://agentskills.io) format, also used by
  [openai/skills](https://github.com/openai/skills).

## Contributing

Issues and pull requests are welcome. The most useful report is a **wrong result**: the
sentences, the `policy.json`, what you got and what you expected. Please do not post
confidential documents; a shortened, renamed version is better.

- Run `scripts/verify.sh --replay` before opening a pull request.
- A new rule of interpretation needs a case in `tests/cases`, with `expected.json` written
  before the first run. Do not change an expectation or delete a case to make a test pass.
- If you change a file in `lean/`, regenerate `lean/SHA256SUMS`:
  `cd lean && shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json PolicyLean.lean PolicyLean/*.lean > SHA256SUMS`
- If a change affects generated files, rerun `check --replay` on both examples.

## Licence

[MIT](LICENSE)
