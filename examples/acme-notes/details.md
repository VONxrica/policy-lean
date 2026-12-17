# Details of the PolicyLean report

The result is in `report.md`. This file lists everything behind it.

## All checks

| Check | Rules | Status | Theorem | Meaning |
|---|---|---|---|---|
| rule applies | R1 | VERIFIED | `reach_R1` | Applies in some situation. |
| rule applies | R2 | VERIFIED | `reach_R2` | Applies in some situation. |
| rule applies | R3 | VERIFIED | `reach_R3` | Applies in some situation. |
| rule applies | R4 | VERIFIED | `reach_R4` | Applies in some situation. |
| rule applies | R5 | VERIFIED | `reach_R5` | Applies in some situation. |
| rule applies | R6 | VERIFIED | `reach_R6` | Applies in some situation. |
| rule applies | R7 | VERIFIED | `reach_R7` | Applies in some situation. |
| rule applies | R8 | VERIFIED | `reach_R8` | Applies in some situation. |
| exception applies | R4 | VERIFIED | `exception_R4_1` | Exception 1 of R4 can apply. |
| exception applies | R5 | VERIFIED | `exception_R5_1` | Exception 1 of R5 can apply. |
| demand | R1 | VERIFIED | `demand_R1` | No formalized rule opposes it. |
| demand | R2 | VERIFIED | `demand_R2`, `demand_R2_met`, `demand_R2_kept` | Read as a general statement with limits (R3): it can be kept in some situations, not in all. |
| demand | R6 | CONTRADICTION | `demand_R6` | Cannot be met in some situation without breaking R3. |
| demand | R8 | CONTRADICTION | `demand_R8` | Cannot be met in some situation without breaking R4. |
| permission | R7 | AMBIGUOUS | `permission_R7` | Permits something that is forbidden in some situation (R5). The text does not say which one prevails. |
| all rules together | R6, R3 | CONTRADICTION | `conflict`, `conflict_core`, `satisfiable_somewhere` | In some situation these rules cannot all be kept. In some other situation all rules can, apart from the general statements. This is one clash of several; see the others. |

## Reading of the text

| Rule | Source | Formal reading |
|---|---|---|
| R1 | PP-003: “We collect your email address when you sign up.” | We (Acme Notes) · DOES · **collect** · data: email address · when: “The user is signing up” |
| R2 | PP-004: “We store your data so that you can use the service.” | We (Acme Notes) · DOES · **store** · data: every kind of: your data · stated generally, so other rules may limit it |
| R3 | PP-005: “When you close your account, we delete your data within 30 days.” | We (Acme Notes) · MUST NOT · **store** · data: any kind of: your data · when: at least 30 days after “The user closes the account” |
| R4 | PP-006: “We never share your data with third parties, except where the law requires it.” | We (Acme Notes) · MUST NOT · **share** · data: any kind of: your data · recipient: any kind of: third parties · when: always · unless: “The law requires sharing” |
| R5 | PP-007: “We only use your email address for marketing if you have agreed.” | We (Acme Notes) · MUST NOT · **use** · data: email address · purpose: marketing · when: always · unless: “The user has agreed to marketing” |
| R6 | TOS-002: “To handle complaints, we keep your notes for 90 days after you close your account.” | We (Acme Notes) · MUST · **store** · data: notes · when: less than 90 days after “The user closes the account” · assuming A1 |
| R7 | TOS-003: “We may use your email address for marketing at any time.” | We (Acme Notes) · MAY · **use** · data: email address · purpose: marketing · when: always |
| R8 | TOS-004: “We share your email address with our newsletter provider, which is a third party, when you subscribe to the newsletter.” | We (Acme Notes) · DOES · **share** · data: email address · recipient: newsletter provider · when: “The user subscribes to the newsletter” |

## Interpretation to confirm

- A1 (assumed): Keeping notes to handle complaints and storing notes are the same act, for any purpose.
- “your data” has no other members — PP-002: “"Your data" means your email address and your notes.”
- “email address” is a kind of “your data” — PP-002: “"Your data" means your email address and your notes.”
- “notes” is a kind of “your data” — PP-002: “"Your data" means your email address and your notes.”
- “newsletter provider” is a kind of “third parties” — TOS-004: “which is a third party”
- Treated as unrelated actions, so rules about one never meet rules about another: “collect”; “store”; “use”; “share”
- “From” is inclusive and “until” exclusive; conditions and events are independent of each other; a month is 730 hours, and results that change with month length are reported as AMBIGUOUS

## Coverage of the source

| Segment | Status | Used by | Text | Notes |
|---|---|---|---|---|
| PP-001 | accounted | — | \# Acme Notes Privacy Policy | non\_normative: Title |
| PP-002 | accounted | data.email, data.notes, data.user\_data | "Your data" means your email address and your notes. | — |
| PP-003 | accounted | R1 | We collect your email address when you sign up. | — |
| PP-004 | accounted | R2 | We store your data so that you can use the service. | — |
| PP-005 | accounted | R3 | When you close your account, we delete your data within 30 days. | — |
| PP-006 | accounted | R4 | We never share your data with third parties, except where the law requires it. | — |
| PP-007 | accounted | R5 | We only use your email address for marketing if you have agreed. | — |
| TOS-001 | accounted | — | \# Acme Notes Terms of Service | non\_normative: Title |
| TOS-002 | accounted | R6 | To handle complaints, we keep your notes for 90 days after you close your account. | — |
| TOS-003 | accounted | R7 | We may use your email address for marketing at any time. | — |
| TOS-004 | accounted | R8, recipients.newsletter\_provider | We share your email address with our newsletter provider, which is a third party, when you subscribe to the newsletter. | — |
