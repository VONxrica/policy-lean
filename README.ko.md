# PolicyLean

[English](README.md) · **한국어**

**AI가 앱을 만들고, AI가 약관을 씁니다. 그 논리는 Lean이 검사합니다.**

*검증하는 것은 논리이지, 적법성이 아닙니다.*

PolicyLean은 Claude Code와 Codex에서 쓰는 Agent Skill입니다. 개인정보 처리방침과 이용약관을 읽어
조항을 작은 형식 모델로 옮기고, [Lean 4](https://lean-lang.org)로 둘 중 하나를 증명합니다. 모든
규칙을 함께 지킬 수 있다는 것, 또는 함께 지킬 수 없는 구체적인 상황이 있다는 것입니다.

> PolicyLean은 형식화한 명세의 논리적 성질을 검증합니다. 자연어 문장을 올바르게 해석했는지, 정책이
> 적법한지, 실제 서비스가 정책을 따르는지는 보장하지 **않습니다**. 법률 자문이 아닙니다.

현재 상태: 첫 버전인 0.1.0입니다. 결과에 의존하기 전에 [한계](#한계)를 읽어 주세요.

## 문제

정책 문서는 여러 시점에 조각조각 작성되는 경우가 많고, 언어 모델이 쓰는 일도 늘고 있습니다. 그러다
보면 조각끼리 어긋날 수 있습니다.

> **개인정보 처리방침:** 계정을 해지하면 30일 이내에 데이터를 삭제합니다.
>
> **이용약관:** 민원 처리를 위해 계정 해지 후 90일 동안 노트를 보관합니다.

각각은 그럴듯합니다. 하지만 30일째부터 90일째까지는 어떤 서비스도 둘 다 지킬 수 없습니다. 두 문서가
모순되는지 언어 모델에 물어볼 수도 있고, 대개는 맞는 답을 얻습니다. 하지만 그 답은 의견입니다. 같은
작업을 다시 하지 않고서는 확인할 수 없고, 어떤 문장을 건너뛰었는지도 알 수 없습니다.

PolicyLean은 일을 나눕니다. 모델은 잘하는 일, 곧 읽기를 맡습니다. 그다음은 모두 결정론적이어서, 모델도
여러분도 믿지 않는 사람이 그대로 다시 실행해 볼 수 있습니다.

## 예시

[`examples/acme-notes`](examples/acme-notes)에는 짧은 영어 문서 두 개와 그 해석, 생성된 Lean 파일,
보고서가 들어 있습니다. `check`의 출력은 다음과 같습니다. 도구의 출력과 보고서 틀은 영어로 나옵니다.

```
CONTRADICTION
  - R6 conflicts with R3, assuming A1.
  - R8 conflicts with R4.
  - R7: Permits something that is forbidden in some situation (R5). The text does not say which one prevails.
  - R2: Read as a general statement with limits (R3): it can be kept in some situations, not in all.
Rests on: 1 assumption (A1); 2 passages set aside as non-normative
What was checked: 8 rules, read from 8 (73 %) of 11 passages. Not expressible here and so not checked: 0 (0 %). …
```

[보고서](examples/acme-notes/report.md)는 발견한 문제마다 근거가 된 문장을 함께 보여 줍니다.
첫 번째 항목을 우리말로 옮기면 이렇습니다.

> 아래 상황에서는 R3을 어기지 않고 지킬 수 없다.
>
> - **R6** (TOS-002): “민원 처리를 위해 계정 해지 후 90일 동안 노트를 보관합니다.”
>   - 해석: 회사(Acme Notes) · 해야 함 · **보관** · 데이터: 노트 · 시점: “계정 해지” 후 90일 미만 · 가정 A1
> - **R3** (PP-005): “계정을 해지하면 30일 이내에 데이터를 삭제합니다.”
>   - 해석: 회사(Acme Notes) · 하면 안 됨 · **보관** · 데이터: 모든 종류의 이용자 데이터 · 시점: “계정 해지” 후 30일 이상
>
> 상황: “계정 해지” 후 31일이 지났다.

Lean이 증명한 명제는 [`Policy.lean`](examples/acme-notes/Policy.lean)에 있습니다.

```lean
theorem demand_R6 : DemandBlockedIn policy R6 (situation [] [(0, some 744)]) :=
  blocked_of_check (situation [] [(0, some 744)]) (by decide +kernel)
```

[`examples/ondam-ko`](examples/ondam-ko)는 한국어 정책 예시입니다. “다만, …”으로 시작하는 단서를
예외로 인식하며, 결과는 VERIFIED입니다.

## 설치

Python 3.9 이상(추가 패키지 불필요)과 Lean 버전 관리자인
[elan](https://github.com/leanprover/elan)이 필요합니다. 고정된 Lean 버전(4.37.0)은 처음 실행할 때
내려받습니다. 그 뒤로 PolicyLean에는 네트워크가 필요 없습니다. Mathlib은 쓰지 않습니다.

폴더 이름은 반드시 `policy-lean`이어야 합니다.

**Claude Code**

```sh
git clone https://github.com/VONxrica/policy-lean ~/.claude/skills/policy-lean
```

**Codex**

```sh
git clone https://github.com/VONxrica/policy-lean ~/.agents/skills/policy-lean
```

특정 저장소에서만 쓰려면 그 안의 `.agents/skills/policy-lean`에 두어도 됩니다.

**[skills](https://github.com/vercel-labs/skills) CLI로 설치** (Claude Code와 Codex 모두 가능, Node.js 필요)

```sh
npx skills add VONxrica/policy-lean
```

외부 도구이며, `DISABLE_TELEMETRY=1`을 설정하지 않으면 익명 사용 정보를 전송합니다.

설치한 사본을 점검하려면(몇 분 소요): `~/.claude/skills/policy-lean/scripts/verify.sh`

## 사용법

두 에이전트 모두 평소 말하듯 요청하면 됩니다.

> 개인정보 처리방침이랑 이용약관에 서로 모순되는 조항이 있는지 검토해줘.

> privacy.md와 terms.md에 모순이 있는지 확인해줘.

Claude Code에서는 `/policy-lean`, Codex에서는 `$policy-lean`으로 직접 부를 수도 있습니다. 에이전트는
`policy.json` 파일 하나만 채웁니다. 나머지는 명령 네 개가 처리하며, 직접 실행할 수도 있습니다.

```sh
P=~/.claude/skills/policy-lean/scripts/policylean.py
python3 $P init --doc PP=privacy.md --doc TOS=terms.md --out work   # 문장에 번호 매기기
python3 $P validate work                                            # 해석을 다시 읽어 확인하기
python3 $P check work                                               # 증명, 감사, 보고서 작성
python3 $P recheck work --replay                                    # 누구나 결과 재현하기
```

| 상태 | 종료 코드 | 의미 |
|---|---|---|
| `VERIFIED` | 0 | 모든 문장을 빠짐없이 다뤘고, 형식화한 규칙을 모든 상황에서 함께 지킬 수 있습니다. 다른 규칙이 제한하는 일반적 서술(“이메일을 보관합니다”와 “탈퇴하면 삭제합니다”)은 일부 상황에서만 지킬 수 있으며, 따로 표시합니다. |
| `CONTRADICTION` | 10 | 형식화한 규칙을 모두 지킬 수는 없는 상황을 Lean이 증명했습니다. |
| `AMBIGUOUS` | 11 | 문장을 어떻게 읽느냐에 따라 답이 달라집니다. |
| `UNVERIFIED` | 12 | 빠진 것, 판정하지 못한 것, 또는 적용될 일이 없는 규칙이 있습니다. 모순이 있다는 증거는 아닙니다. |

모든 상태는 해석과 보고서 맨 위에 적힌 가정을 전제로 합니다. 먼저 읽을 파일은 `report.md`입니다.
해석 과정에서 남은 질문과, 에이전트가 발견했지만 형식으로 표현하지 못한 결함도 여기에 나옵니다.
`details.md`에는 모든 규칙, 검사, 문장이 들어 있습니다.

## 작동 방식

```
문서 ──► 번호 매긴 문장 ──► policy.json ──► Policy.lean ──► Lean 커널 ──► 보고서
            (스크립트)      (AI 에이전트)    (스크립트)       + 감사      (스크립트)
```

1. **모델은 증명이 아니라 데이터를 씁니다.** `policy.json`에는 정해진 필드로 된 규칙이 들어갑니다. 모든
   규칙은 근거 문장을 그대로 인용해야 하고, 원문의 모든 단어는 규칙에 쓰이거나 이유와 함께 제외되어야
   합니다. 모델은 Lean 코드를 쓰지 않으며 상태도 정하지 않습니다.
2. **선택과 상황을 구분합니다.** *상황*은 서비스가 정할 수 없는 것입니다. 이용자가 동의했는지, 탈퇴한 지
   얼마나 지났는지가 그렇습니다. *행동*은 서비스가 정할 수 있는 것입니다. “모든 규칙을 지킬 수 있다”는
   말은 **모든** 상황마다 규칙을 지키는 행동이 있다는 뜻입니다. 만족하는 예 하나로는 부족합니다.
   “탈퇴 즉시 삭제”와 “탈퇴 후 90일 보관”은 탈퇴하지 않는 이용자만 보면 둘 다 만족되기 때문입니다.
3. **탐색 결과를 믿지 않습니다.** 충돌은 Python이 찾습니다. 충돌이 있다는 답이든 없다는 답이든 모두
   정리가 되어 Lean이 받아들이거나 거부합니다. 하나라도 거부하면 결과는 `UNVERIFIED`입니다.
4. **시간에 상한이 없습니다.** [`Decision.lean`](lean/PolicyLean/Decision.lean)은 규칙에 나오는 기한
   사이의 유한한 구간만 검사해도 모든 시점을 다룬다는 것을 증명합니다.
5. **증명을 감사합니다.** `sorry`, 추가 공리, `native_decide`가 없어야 하고, 코어가 수정되지 않았으며 Lean
   버전이 고정된 것과 같아야 합니다. 적용될 수 없는 규칙이나 예외, 비어 있는 상황 집합도 허용하지
   않습니다.

결과의 의미를 정하는 정의는 주석이 달린 약 250줄짜리 파일 하나,
[`Semantics.lean`](lean/PolicyLean/Semantics.lean)에 모여 있습니다. 더 읽을거리:
[개발과 검증 기록](docs/development.ko.md), 그리고 영어 문서인
[무엇을 증명하는가](references/verification.md), [조항을 읽는 방법](references/formalization.md),
[파일 형식](references/schema.md), [설계 결정](docs/decisions.md).

## 테스트와 평가

`scripts/verify.sh --replay`는 고정된 코어를 확인하고 다시 빌드한 뒤, 테스트 118개를 모두 실행하고 두
예시를 재현합니다. 증명은 `leanchecker`로 다시 검사합니다. GitHub Actions도 Linux와 macOS에서 같은
작업을 합니다.

- **정책 사례 37개** ([`tests/cases`](tests/cases)): 기대 결과가 정해져 있습니다. 직접·조건부·시간·문서 간
  모순, 유효한 예외, 모호함, 적용될 일이 없는 규칙, 달력에 따른 차이, 프롬프트 인젝션을 다룹니다.
- **그 밖의 테스트 81개** ([`tests/test_integrity.py`](tests/test_integrity.py)): 어느 방향으로든 거짓을
  말하는 탐색, `sorry`와 추가 공리, 조작된 결과와 원문, 잘못된 입력, 메모리와 단계 제한, 보고서가 반드시
  밝혀야 하는 내용을 다룹니다.

두 번째 묶음의 마지막 두 테스트는 무작위 정책으로 구현끼리 비교합니다. 더 길게 실행했을 때도(시드
61~64) 불일치는 없었습니다.

- 정책 800개: Python 탐색이 낸 모든 답을 Lean 커널이 받아들였습니다.
- 정책 20,000개: 분류 결과가 별도로 만든 무차별 대입 구현과 같았습니다.

**스킬이 문서를 잘 읽나요?** 작은 스모크 테스트를 했습니다. 문서 묶음 9개를 한 번씩, 한 모델 계열의
에이전트로 실행했습니다. 8개는 기대한 결과가 나왔습니다. 가장 긴 아홉 번째에서는 기대한 모순 두 개 중
하나가 `AMBIGUOUS`로만 보고됐습니다. 같은 모델은 스킬 **없이도** 모든 모순을 찾았고, 더 빨랐습니다.
따라서 PolicyLean이 모순을 *찾는* 데 더 낫다는 점은 확인되지 않았습니다. PolicyLean이 더해 주는 것은
다른 사람이 검증할 수 있는 결과입니다. 이 평가의 약점을 포함한 자세한 내용은
[`docs/evaluation.md`](docs/evaluation.md)(영어)에 있습니다.

**실제 문서에서도 돌아가나요?** 운영 중인 서비스 세 곳의 개인정보 처리방침과 이용약관(문장 단위 112~669개,
이름은 가림)으로 시험했고, 수 초에서 수십 초 안에 실행됐습니다. 발견한 내용이 맞는지는 독립된 사람이
판단하지 않았으며, 세 곳 중 한 곳은 두 번째로 해석했을 때 다른 상태가 나왔습니다.
[개발과 검증 기록](docs/development.ko.md#6-실제-문서-시험)을 참고하세요.

## 한계

- **해석이 틀리면, 틀린 규칙에 대한 올바른 증명이 나옵니다.** 가장 큰 위험이며 Lean은 이를 알 수 없습니다.
  직접 비교할 수 있도록 `details.md`에 모든 규칙을 인용문과 나란히 적습니다.
- **같은 문서라도 두 번 해석하면 결과가 다를 수 있습니다.** 실제 문서 시험에서 일어난 일입니다. 발견된
  문제는 판정이 아니라 살펴볼 지점으로 받아들이세요.
- *데이터 처리에 관한 규칙* 사이의 충돌을 찾습니다. 누가 무엇을 어떤 목적으로, 누구와, 언제
  수집·보관·이용·제공할 수 있거나 해야 하는지에 관한 규칙입니다. 한 번으로 끝나는 기한(“7일 이내 환불”),
  금액, 사건의 순서, 책임이나 해지 조항은 표현할 수 없습니다. 이런 조항은 지원하지 않는다고 보고하며,
  그때 결과는 발견된 문제가 있는 경우가 아니면 `UNVERIFIED`를 넘지 못합니다.
- 실제 정책에는 대부분 모호한 조항(“필요한 기간 동안”)이 있습니다. 실제 문서 전체를 검사하면 `VERIFIED`보다
  `AMBIGUOUS`나 `UNVERIFIED`가 더 자주 나온다고 보면 됩니다. 그래도 발견된 내용은 쓸모가 있습니다.
- 조건 없는 문장(“이메일을 보관합니다”)은 다른 규칙이 제한할 수 있는 일반적 서술로 읽습니다. 제한이라고
  보기 어려운 경우(“가입하는 순간부터 절대 하지 않습니다”)에는 `CONTRADICTION`이 아니라 참고 사항이나
  `AMBIGUOUS`가 나옵니다.
- 같은 대상을 부르는 서로 다른 이름은 비교하지 않습니다. 보고서는 중요할 가능성이 큰 쌍부터 물어보지만,
  그 순서는 경험적 추정일 뿐입니다.
- 본문에서 관계를 밝히지 않은 조건과 사건은 서로 독립이라고 봅니다. 그래서 실제로는 일어날 수 없는 우연이
  겹쳐야 성립하는 문제가 나올 수 있습니다. 둘 이상이 겹쳐야 하는 경우에는 보고서에 표시합니다.
- 이미 삭제했어야 할 데이터를 제공하는 문제는 알아채지 못합니다. 보관과 다른 행위를 연결하는 규칙이 없기
  때문입니다.
- 한 질문에서 함께 다룰 수 있는 독립 조건은 약 10개이며, 긴 조건을 가진 규칙이 많으면 더 적습니다. 그보다
  큰 질문은 판정하지 못했다고 보고합니다.
- 목적이 붙은 보관 기간(보관 기간 표의 한 행)과 목적이 없는 문장은 충돌로 보고하지 않습니다. 다른 목적으로
  데이터를 보관하면 둘 다 만족되기 때문입니다.
- Lean은 단계, 메모리, 시간 제한을 두고 실행하지만 샌드박스 안에서 실행하지는 않습니다. 생성된 파일에는
  검증된 이름과 숫자만 들어가며, 정책 본문은 들어가지 않습니다.

## 관련 작업

PolicyLean은 개인정보 처리방침의 모순을 찾는 첫 도구도, Lean을 규칙에 적용한 첫 사례도 아닙니다. 아래
프로젝트에서 가져온 코드는 없습니다.

- [PolicyLint](https://github.com/benandow/PrivacyPolicyAnalysis) (Andow 외, USENIX Security 2019):
  자연어 처리와 온톨로지로 많은 개인정보 처리방침의 내부 모순을 한꺼번에 찾습니다. 데이터 종류와 수신자
  온톨로지가 여기서 범주가 하는 역할을 합니다.
- [LegalLean](https://github.com/edu-ap/legal-lean): 법률을 Lean 4 타입으로 옮기며, 형식화할 수 없는 것의
  경계를 명시합니다.
- [LeanGuard](https://github.com/DebarghaG/LeanGuard)와
  [Lean-Agent Protocol](https://github.com/arkanemystic/lean-agent-protocol): AI 에이전트의 행동을 실행 중에
  Lean 정책과 대조합니다. PolicyLean은 문서를 검사하며 운영 중인 서비스를 대상으로 실행하지 않습니다.
- 에이전트용 Lean 스킬: [leanprover/skills](https://github.com/leanprover/skills),
  [lean4-skills](https://github.com/cameronfreer/lean4-skills),
  [LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills). 에이전트가
  Lean을 쓰도록 돕는 스킬입니다. PolicyLean에서는 에이전트가 Lean을 쓰지 않습니다.
- 파일 구성은 [openai/skills](https://github.com/openai/skills)도 사용하는
  [Agent Skills](https://agentskills.io) 형식을 따릅니다.

## 기여

이슈와 풀 리퀘스트를 환영합니다. 가장 도움이 되는 제보는 **잘못된 결과**입니다. 해당 문장, `policy.json`,
나온 결과와 기대한 결과를 알려 주세요. 기밀 문서는 올리지 마세요. 내용을 줄이고 이름을 바꾼 것이 더
좋습니다.

- 풀 리퀘스트를 열기 전에 `scripts/verify.sh --replay`를 실행하세요.
- 해석 규칙을 새로 추가하려면 `tests/cases`에 사례가 필요하며, `expected.json`은 첫 실행 전에 작성해야
  합니다. 테스트를 통과시키려고 기대 결과를 바꾸거나 사례를 지우지 마세요.
- `lean/`의 파일을 바꿨다면 `lean/SHA256SUMS`를 다시 만드세요.
  `cd lean && shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json PolicyLean.lean PolicyLean/*.lean > SHA256SUMS`
- 생성된 파일에 영향을 주는 변경이라면 두 예시에서 `check --replay`를 다시 실행하세요.

## 라이선스

[MIT](LICENSE)
