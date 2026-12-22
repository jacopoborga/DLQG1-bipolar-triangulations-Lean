#!/usr/bin/env bash
# Check both Palomar entries: repository checks, Comparator (sandboxed, with NanoDa) and axioms.
set -euo pipefail
cd "$(dirname "$0")/.."
# Include the toolchain's bundled nanoda_bin, not only the elan shims.
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake_args=()
if [[ -n "${DLQG_LAKE_PACKAGES:-}" ]]; then lake_args+=("--packages=$DLQG_LAKE_PACKAGES"); fi
evidence_dir=".lake/palomar-evidence/verify-$(date -u +%Y%m%dT%H%M%SZ)-$$"
mkdir -p "$evidence_dir"
printf 'Palomar evidence: %s\n' "$evidence_dir"
python3 -B verification/test_lexer.py
python3 -B verification/test_challenge_holes.py
python3 -B scripts/check_release.py

check_entry() {  # probe name, Comparator configuration
  lake "${lake_args[@]}" comparator --config "$2" > "$evidence_dir/$1-comparator.log" 2>&1
  lake "${lake_args[@]}" env lean -j1 -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "verification/$1Axioms.lean" > "$evidence_dir/$1-axioms.log" 2>&1
  python3 -B scripts/check_release.py --axioms "$1" --log "$evidence_dir/$1-axioms.log"
}
check_entry PalomarBusemann comparator.json
check_entry PalomarFinite palomar/finite-maps/comparator.json
