#!/bin/sh
# Verify this copy of PolicyLean: pinned core, proofs, tests, examples.
# Usage: scripts/verify.sh [--replay]
set -eu
cd "$(dirname "$0")/.."
PATH="$PATH:${ELAN_HOME:-$HOME/.elan}/bin"
export PATH PYTHONDONTWRITEBYTECODE=1

echo "== Lean core matches lean/SHA256SUMS"
if command -v sha256sum >/dev/null 2>&1; then sum="sha256sum"; else sum="shasum -a 256"; fi
(cd lean && $sum -c SHA256SUMS)

echo "== Lean core builds"
(cd lean && lake build --rehash)

echo "== Tests"
if [ "${1:-}" = "--replay" ]; then
  POLICYLEAN_REPLAY=1
  export POLICYLEAN_REPLAY
fi
python3 -m unittest discover -s tests -v

echo "== Examples reproduce"
for example in examples/*/; do
  python3 scripts/policylean.py recheck "$example" ${1:+"$1"}
done
echo "All checks passed."
