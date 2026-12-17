# PolicyLean report

**CONTRADICTION** — Lean proved that there is a situation in which the formalized rules cannot all be kept.

- R6 conflicts with R3, assuming A1.
- R8 conflicts with R4.
- R7: Permits something that is forbidden in some situation (R5). The text does not say which one prevails.
- R2: Read as a general statement with limits (R3): it can be kept in some situations, not in all.

**What was checked:** 8 rules, read from 8 (73 %) of 11 passages. Not expressible here and so **not checked**: 0 (0 %). Ambiguous: 0 (0 %). Containing no rule: 2 (18 %). Not (fully) accounted for: 0 (0 %). A passage with several parts can count more than once, and one that only supports an interpretation is not counted.

**This rests on:** 1 assumption (A1); 2 passages set aside as non-normative. Assumptions, facts and precedences are listed below, the rest in `details.md`.

> PolicyLean checks the logic of a *formal reading* of these documents. It does not check that the reading is right, that the policy is lawful, or that the service follows it. `details.md` prints every rule next to its quotation; please compare them.

- PP: privacy.md (`sources/PP.txt`, sha256 `013ea61fba6213facaca439628baa4942107ae401ac39b477c33953502c68222`)
- TOS: terms.md (`sources/TOS.txt`, sha256 `cd144f4a63fd63b4c975d49288a55271024f86448e9038a69ccdf80e2a6e9953`)

## Findings

### 1. CONTRADICTION — R6 (demand)

Cannot be met in the situation below without breaking R3.

- **R6** (TOS-002): “To handle complaints, we keep your notes for 90 days after you close your account.”
  - Read as: We (Acme Notes) · MUST · **store** · data: notes · when: less than 90 days after “The user closes the account” · assuming A1
- **R3** (PP-005): “When you close your account, we delete your data within 30 days.”
  - Read as: We (Acme Notes) · MUST NOT · **store** · data: any kind of: your data · when: at least 30 days after “The user closes the account”

Situation: “The user closes the account”: 31 days ago.

With nothing else changed, R6 stays excluded, by these or other rules, from 30 days until 90 days after “The user closes the account” (found by search; the situation above is the one proved).

Relies on assumptions: A1.

Proved in `Policy.lean`:

```lean
theorem demand_R6 : DemandBlockedIn policy R6 (situation [] [(0, some 744)])
```

### 2. CONTRADICTION — R8 (demand)

Cannot be met in the situation below without breaking R4.

- **R8** (TOS-004): “We share your email address with our newsletter provider, which is a third party, when you subscribe to the newsletter.”
  - Read as: We (Acme Notes) · DOES · **share** · data: email address · recipient: newsletter provider · when: “The user subscribes to the newsletter”
- **R4** (PP-006): “We never share your data with third parties, except where the law requires it.”
  - Read as: We (Acme Notes) · MUST NOT · **share** · data: any kind of: your data · recipient: any kind of: third parties · when: always · unless: “The law requires sharing”

Situation: “The user subscribes to the newsletter”: yes; “The law requires sharing”: no.

Proved in `Policy.lean`:

```lean
theorem demand_R8 : DemandBlockedIn policy R8 (situation [3] [])
```

### 3. AMBIGUOUS — R7 (permission)

Permits something that the situation below forbids (R5). The text does not say which one prevails.

- **R7** (TOS-003): “We may use your email address for marketing at any time.”
  - Read as: We (Acme Notes) · MAY · **use** · data: email address · purpose: marketing · when: always
- **R5** (PP-007): “We only use your email address for marketing if you have agreed.”
  - Read as: We (Acme Notes) · MUST NOT · **use** · data: email address · purpose: marketing · when: always · unless: “The user has agreed to marketing”

Situation: “The user has agreed to marketing”: no.

Proved in `Policy.lean`:

```lean
theorem permission_R7 : PermissionVoidIn policy R7 (situation [] [])
```

### 4. Note — R2 (demand)

Read as a general statement with limits (R3): it can be kept in some situations, not in the one below.

- **R2** (PP-004): “We store your data so that you can use the service.”
  - Read as: We (Acme Notes) · DOES · **store** · data: every kind of: your data · stated generally, so other rules may limit it
- **R3** (PP-005): “When you close your account, we delete your data within 30 days.”
  - Read as: We (Acme Notes) · MUST NOT · **store** · data: any kind of: your data · when: at least 30 days after “The user closes the account”

Situation: “The user closes the account”: 31 days ago.

With nothing else changed, R2 stays excluded, by these or other rules, from 30 days with no end after “The user closes the account” (found by search; the situation above is the one proved).

It can be kept, for example, here: “The user closes the account”: has not happened.

Proved in `Policy.lean`:

```lean
theorem demand_R2 : DemandBlockedIn policy R2 (situation [] [(0, some 744)])
theorem demand_R2_met : GeneralDemandMet policy R2
theorem demand_R2_kept : DemandKeptIn policy R2 (situation [] [(0, none)])
```


## Interpretation to confirm

- A1 (assumed): Keeping notes to handle complaints and storing notes are the same act, for any purpose.

## Proof integrity

- Lean accepted all 21 theorems.
- Axioms used: Classical.choice, Quot.sound, propext.
- Independent replay with leanchecker: passed.
- Environment: Lean (version 4.37.0, arm64-apple-darwin24.6.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release); PolicyLean 0.1.0.
- Recheck, from a copy of PolicyLean you trust: `python3 <policy-lean>/scripts/policylean.py recheck <this directory>`.
