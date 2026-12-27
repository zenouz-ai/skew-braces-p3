#!/usr/bin/env bash
# Build the Lean project and run the checks. --full also repeats the enumeration of orders 8, 27 and 125.
set -euo pipefail
cd "$(dirname "$0")/.."
(cd lean_src && { [[ -d .lake/packages/mathlib/.lake/build ]] || lake exe cache get; } && lake build)
python3 scripts/check_paper.py
python3 scripts/check_paper.py thesis_style/main.tex
python3 scripts/check_examples.py & pid=$!
python3 scripts/check_geometry.py
wait "$pid"
run_gap() { gap -q -b --quitonbreak "$1" </dev/null | tee /dev/stderr | grep -q '^PASS' || { echo "GAP check failed: $1" >&2; exit 1; }; }
if command -v gap >/dev/null; then
  run_gap gap/check_27_M1.g
  if [[ "${1:-}" == --full ]]; then run_gap gap/run_p3.g; fi
else
  echo "GAP not found: enumeration skipped" >&2
fi
echo "All checks passed."
