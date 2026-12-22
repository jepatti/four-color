#!/usr/bin/env bash
# Thomassen: every plain, planar, bridgeless map is 5-face-choosable (Thomassen 1994, map form), and the
# seven-country torus map (Heawood) as a control. Lean-only build; imports neither the Lean port nor any
# generated file.
# Usage: bash build.sh [WORKDIR]     (default WORKDIR = ./_build next to this script)
# Needs: elan (or lean/lake v4.34.0-rc2 on PATH), network for the pinned Mathlib cache.
# Steps: 1) lake project in WORKDIR requiring Mathlib (pinned)
#        2) copy src/ in and build the root modules (the kernel checks them)
#        3) print axioms (must be propext, Classical.choice, Quot.sound only)
#        4) compile the three controls/*.lean: each MUST fail with its expected error; the script exits
#           non-zero if one passes, is missing or fails for another reason.
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
W=${1:-$HERE/_build}
MATHLIB_REV=141f6b6455959bfeb0b2a6b04118031191d62683
mkdir -p "$W"; cd "$W"
echo "leanprover/lean4:v4.34.0-rc2" > lean-toolchain
cat > lakefile.toml <<TOML
name = "Thomassen"
defaultTargets = ["Thomassen"]
[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "$MATHLIB_REV"
[[lean_lib]]
name = "Thomassen"
roots = ["FCT.Thom.Trunc", "FCT.Thom.CtlGen", "Zoo.Thomassen"]
globs = ["FCT.+", "Zoo.+"]
TOML
rm -rf FCT Zoo && cp -r "$HERE/src/." .
lake exe cache get >/dev/null 2>&1 || true
lake build
cat > Axioms.lean <<'LEAN'
import FCT.Thom.CtlGen
import Zoo.Thomassen
#print axioms FCT.Thom.five_choosable_map
#print axioms FCT.Thom.five_choosable_cubic
#print axioms FCT.Thom.Ctl.tet_five
#print axioms FCT.Thom.Ctl.oc_five
#print axioms FCT.Thom.Ctl.hw_not_planar
#print axioms FCT.Thom.Ctl.hw_not_five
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
control HwPlanar '⊢ 42 + 2 * 1 = 21 + 14 + 7'
control HwSix 'decide (hwR.card = 6) = true → decide (hwR.card = 6) = true'
control OcCubic 'Tactic `decide` proved that the proposition'
[ $fail = 0 ] && echo "Thomassen: LEAN-PROVEN (standard axioms), controls fail"
exit $fail
