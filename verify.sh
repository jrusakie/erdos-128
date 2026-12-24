#!/usr/bin/env bash
# Exact arithmetic checks, Lean build, axiom checks and replay of the local modules.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$(dirname "$0")"
python3 -I checks/check_constants.py | tail -n 1
python3 -I checks/bernstein.py | tail -n 1
cd lean
if grep -rnwE 'sorry|native_decide|axiom' --include='*.lean' Erdos128 Erdos128.lean; then
  echo "Forbidden keyword found." >&2
  exit 1
fi
lake build Erdos128
# Compiled files whose source no longer exists (from an older revision) would be replayed as well.
lib=.lake/build/lib/lean
find "$lib/Erdos128" -name '*.olean' | while read -r file; do
  module="${file#"$lib"/}"
  [ -f "${module%.olean}.lean" ] || rm -f "${file%.olean}".*
done
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean CheckAxioms.lean | tee "$log"
lake env lean CheckStatements.lean | tee -a "$log"
python3 -I - "$log" <<'PY'
import re
import sys

report = open(sys.argv[1], encoding="utf-8").read()
found = re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", report)
names = {name for name, _ in found}
needed = {"Erdos128.sparse_half_of_indep", "Erdos128.weighted_sparse_half_of_indep", "Erdos128.WG.petersen_local",
          "Erdos128.Vega.vega_sparse_half", "Erdos128.Vega.vega_weighted_sparse_half"}
if not needed <= names:
    raise SystemExit("Missing conclusion in the axiom report")
for name, axioms in found:
    if not set(re.split(r",\s*", axioms)) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms in " + name)
print(len(names), "statements checked, standard axioms only.")
PY
lake env leanchecker Erdos128
echo "Replay of the local modules passed."
