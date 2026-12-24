#!/usr/bin/env bash
# Riordan: the ring equations of plane graphs leave exactly the Riordan number of free values, for every ring size.
# Lean-only build; needs Mathlib and nothing else, and reads no generated or stored input.
# Usage: bash build.sh [WORKDIR]     (default WORKDIR = ./_build next to this script)
# Needs: elan (or lean/lake v4.34.1 on PATH), network for the pinned Mathlib cache.
# Steps: 1) lake project in WORKDIR requiring Mathlib (pinned)
#        2) copy src/ in and build it (the kernel checks it)
#        3) print axioms (must be propext, Classical.choice, Quot.sound only)
#        4) compile controls/*.lean: each MUST fail with its expected error; the script exits
#           non-zero if one passes, is missing or fails for another reason.
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
W=${1:-$HERE/_build}
MATHLIB_REV=d13f23b723b8a846827a245b89c10fc7d3f11612
mkdir -p "$W"; cd "$W"
echo "leanprover/lean4:v4.34.1" > lean-toolchain
cat > lakefile.toml <<TOML
name = "Riordan"
defaultTargets = ["Riordan"]
[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "$MATHLIB_REV"
[[lean_lib]]
name = "Riordan"
roots = ["FCT.Riordan.Controls"]
globs = ["FCT.+"]
TOML
rm -rf FCT && cp -r "$HERE/src/." .
lake exe cache get >/dev/null 2>&1 || true
lake build
cat > Axioms.lean <<'LEAN'
import FCT.Riordan.Controls
#print axioms FCT.Riordan.Pl.eqs
#print axioms FCT.Riordan.finrank_sol
#print axioms FCT.Riordan.span_pl
#print axioms FCT.Riordan.kempe_sol
#print axioms FCT.Riordan.class_sol
#print axioms FCT.Riordan.four_not_enough
#print axioms FCT.Riordan.crossing_not
#print axioms FCT.Riordan.crossing_not_outer
LEAN
out=$(lake env lean Axioms.lean)
echo "$out"
if echo "$out" | grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]" | grep -q .; then
  echo "FAIL: unexpected axioms"; exit 1; fi
# Each control must give exactly one error, and it must be the expected one (not, say, a typo or a missing import).
fail=0
control() { # NAME EXPECTED-TEXT
  local f="$HERE/controls/$1.lean" o n
  if [ ! -f "$f" ]; then echo "FAIL: control $1 is missing"; fail=1; return; fi
  if o=$(lake env lean "$f" 2>&1); then echo "FAIL: control $1 compiled"; fail=1; return; fi
  n=$(grep -c ': error' <<<"$o" || true)
  if [ "$n" = 1 ] && grep -qF -- "$2" <<<"$o"; then echo "ok: control $1 fails as it should"
  else echo "FAIL: control $1 failed for another reason:"; echo "$o"; fail=1; fi
}
control WrongCount 'riordan 7 = 14'
control CrossingPairs 'rot (1, 0) crossing [(0, 1), (0, 1), (1, 1), (0, 1)] = 0'
control FourPointEnough '= 0'
[ $fail = 0 ] && echo "Riordan: LEAN-PROVEN (standard axioms), controls fail"
exit $fail
