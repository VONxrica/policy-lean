# Changelog

Format: [Keep a Changelog](https://keepachangelog.com). Versions: [SemVer](https://semver.org);
before 1.0 a minor version may change the `policy.json` format.

## [0.1.0] - 2026-12-17

First version.

### Added

- Agent Skill (`SKILL.md`) for Claude Code and Codex, with guides for reading clauses in
  English and Korean.
- `policy.json` format: rules with verbatim quotations, categories, conditions, time windows,
  exceptions, precedence, facts, assumptions, and passages set aside.
- Lean 4 core without dependencies: definitions (`Semantics.lean`) and a proved decision
  procedure (`Decision.lean`).
- `policylean.py` with `init`, `validate`, `check` and `recheck`.
- Proof audit: axioms, pinned core and Lean version, vacuity, optional `leanchecker` replay.
- Reports in Markdown and JSON, with coverage of the source text: `report.md` to read,
  `details.md` to look things up.
- Questions about names that nothing connects, ordered by what they could change.
- `observations` for defects that the reader notices and no rule can express.
- 118 tests: policy cases, attacks on the checker, random comparison of search and kernel. Two
  examples, a script that verifies a copy, a synthetic benchmark, and a GitHub Actions workflow.
- A record of development and verification, in English and Korean.

### Known limitations

- The reading of the text is not proved, and two readings can give two statuses.
- No advantage over a language model alone in *finding* contradictions has been shown.
- Not tested: Codex, automatic triggering, Windows, other model families.
- See [Limits](README.md#limits) and [what is not verified](docs/development.md#10-not-independently-verified).
