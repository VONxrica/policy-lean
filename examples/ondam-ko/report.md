# PolicyLean report

**VERIFIED** — Every segment of the text was accounted for, and Lean proved that the formalized rules can all be kept together in every situation. General statements that other rules limit are the exception: each can be kept in some situations, and is listed as a note.

- Every segment is accounted for and every check was proved.
- R2: Read as a general statement with limits (R3): it can be kept in some situations, not in all.

**What was checked:** 5 rules, read from 5 (50 %) of 10 passages. Not expressible here and so **not checked**: 0 (0 %). Ambiguous: 0 (0 %). Containing no rule: 4 (40 %). Not (fully) accounted for: 0 (0 %). A passage with several parts can count more than once, and one that only supports an interpretation is not counted.

**This rests on:** 1 precedence between rules; 4 passages set aside as non-normative. Assumptions, facts and precedences are listed below, the rest in `details.md`.

> PolicyLean checks the logic of a *formal reading* of these documents. It does not check that the reading is right, that the policy is lawful, or that the service follows it. `details.md` prints every rule next to its quotation; please compare them.

- PP: ko.md (`sources/PP.txt`, sha256 `cf4d6629c3e783c5530639d879935bc81379ccc2592caa7347836af0319e73b2`)

## Findings

### 1. Note — R2 (demand)

Read as a general statement with limits (R3): it can be kept in some situations, not in the one below.

- **R2** (PP-006): “회사는 서비스 제공을 위하여 개인정보를 보관합니다.”
  - Read as: 회사 · DOES · **보관** · data: every kind of: 개인정보 · stated generally, so other rules may limit it
- **R3** (PP-007): “회원이 탈퇴하면 회사는 개인정보를 즉시 파기합니다.”
  - Read as: 회사 · MUST NOT · **보관** · data: any kind of: 개인정보 · when: “회원 탈퇴” has happened

Situation: “회원 탈퇴”: 1 day ago.

With nothing else changed, R2 stays excluded, by these or other rules, from 0 hours with no end after “회원 탈퇴” (found by search; the situation above is the one proved).

It can be kept, for example, here: “회원 탈퇴”: has not happened.

Proved in `Policy.lean`:

```lean
theorem demand_R2 : DemandBlockedIn policy R2 (situation [] [(0, some 24)])
theorem demand_R2_met : GeneralDemandMet policy R2
theorem demand_R2_kept : DemandKeptIn policy R2 (situation [] [(0, none)])
```


## Interpretation to confirm

- R4 takes precedence over R3 — PP-008: “다만, 결제 기록은”

## Proof integrity

- Lean accepted all 14 theorems.
- Axioms used: Classical.choice, Quot.sound, propext.
- Independent replay with leanchecker: passed.
- Environment: Lean (version 4.37.0, arm64-apple-darwin24.6.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release); PolicyLean 0.1.0.
- Recheck, from a copy of PolicyLean you trust: `python3 <policy-lean>/scripts/policylean.py recheck <this directory>`.
