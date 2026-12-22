#!/usr/bin/env bash
# The optional --fresh flag includes the imported Lean and Mathlib modules.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$(dirname "$0")"
cd lean
lean --version
lake build Erdos278
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DautoImplicit=false Check.lean | tee "$log"
python3 - "$log" <<'PY'
import re
import sys

with open(sys.argv[1], encoding="utf-8") as source:
    got = re.findall(r"'(.*?)' depends on axioms: \[(.*?)\]", source.read())
expected = {
    "Erdos278.erdos_278_max",
    "Erdos278.greatest_density",
    "Erdos278.density_is_limit",
    "Erdos278.period_spectrum",
    "Erdos278.aligned_le",
    "Erdos278.density_mono_of_pairs",
    "Erdos278.union_mono_of_pairs",
    "Erdos278.maximum_exact",
    "Erdos278.spectrum_eq_sum",
    "Erdos278.count_allowed",
}
if {name for name, _ in got} != expected:
    raise SystemExit("Missing conclusion in the axiom report")
for name, axioms in got:
    if not set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms in " + name)
print("Axiom lists checked.")
PY
lake env leanchecker -v Erdos278
echo "Replay of all local modules passed."
if [[ "${1:-}" = --fresh ]]; then
  lake env leanchecker --fresh -v Erdos278
  echo "Transitive replay passed."
fi
