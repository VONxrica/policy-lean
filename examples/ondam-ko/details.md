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
| exception applies | R4, R3 | VERIFIED | `override_R4_R3` | The precedence of R4 over R3 can apply. |
| exception applies | R5 | VERIFIED | `exception_R5_1` | Exception 1 of R5 can apply. |
| demand | R1 | VERIFIED | `demand_R1` | No formalized rule opposes it. |
| demand | R2 | VERIFIED | `demand_R2`, `demand_R2_met`, `demand_R2_kept` | Read as a general statement with limits (R3): it can be kept in some situations, not in all. |
| demand | R4 | VERIFIED | `demand_R4` | Compatible with R3 in every situation. |
| all rules together | R1, R3, R4, R5 | VERIFIED | `fulfillable` | In every admissible situation some behaviour keeps all these rules. Not included: R2, general statement that other rules limit. |

## Reading of the text

| Rule | Source | Formal reading |
|---|---|---|
| R1 | PP-003: “회사는 회원 가입 시 이메일 주소와 이름을 수집합니다.” | 회사 · DOES · **수집** · data: every kind of: 이메일 주소, 이름 · when: “회원 가입 중” |
| R2 | PP-006: “회사는 서비스 제공을 위하여 개인정보를 보관합니다.” | 회사 · DOES · **보관** · data: every kind of: 개인정보 · stated generally, so other rules may limit it |
| R3 | PP-007: “회원이 탈퇴하면 회사는 개인정보를 즉시 파기합니다.” | 회사 · MUST NOT · **보관** · data: any kind of: 개인정보 · when: “회원 탈퇴” has happened |
| R4 | PP-008: “다만, 결제 기록은 탈퇴 후 5년간 보관합니다.” | 회사 · MUST · **보관** · data: 결제 기록 · when: less than 5 years after “회원 탈퇴” · takes precedence over R3 |
| R5 | PP-010: “회사는 이용자가 동의한 경우에만 개인정보를 제휴사에 제공합니다.” | 회사 · MUST NOT · **제공** · data: any kind of: 개인정보 · recipient: 제휴사 · when: always · unless: “이용자가 동의함” |

## Interpretation to confirm

- R4 takes precedence over R3 — PP-008: “다만, 결제 기록은”
- “개인정보” has no other members — PP-004: “이메일 주소, 이름, 결제 기록을 "개인정보"라 합니다.”
- “이메일 주소” is a kind of “개인정보” — PP-004: “이메일 주소, 이름, 결제 기록을 "개인정보"라 합니다.”
- “이름” is a kind of “개인정보” — PP-004: “이메일 주소, 이름, 결제 기록을 "개인정보"라 합니다.”
- “결제 기록” is a kind of “개인정보” — PP-004: “이메일 주소, 이름, 결제 기록을 "개인정보"라 합니다.”
- Treated as unrelated actions, so rules about one never meet rules about another: “수집”; “보관”; “제공”
- “From” is inclusive and “until” exclusive; conditions and events are independent of each other; a month is 730 hours, and results that change with month length are reported as AMBIGUOUS

## Coverage of the source

| Segment | Status | Used by | Text | Notes |
|---|---|---|---|---|
| PP-001 | accounted | — | \# 온담 개인정보 처리방침 | non\_normative: 제목 |
| PP-002 | accounted | — | 제1조 (수집) | non\_normative: 제목 |
| PP-003 | accounted | R1 | 회사는 회원 가입 시 이메일 주소와 이름을 수집합니다. | — |
| PP-004 | accounted | data.email, data.name, data.payments, data.personal\_info | 이메일 주소, 이름, 결제 기록을 "개인정보"라 합니다. | — |
| PP-005 | accounted | — | 제2조 (보관과 파기) | non\_normative: 제목 |
| PP-006 | accounted | R2 | 회사는 서비스 제공을 위하여 개인정보를 보관합니다. | — |
| PP-007 | accounted | R3 | 회원이 탈퇴하면 회사는 개인정보를 즉시 파기합니다. | — |
| PP-008 | accounted | R4 | 다만, 결제 기록은 탈퇴 후 5년간 보관합니다. | — |
| PP-009 | accounted | — | 제3조 (제공) | non\_normative: 제목 |
| PP-010 | accounted | R5 | 회사는 이용자가 동의한 경우에만 개인정보를 제휴사에 제공합니다. | — |
