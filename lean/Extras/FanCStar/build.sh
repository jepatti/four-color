#!/usr/bin/env bash
# FanCStar (the n-4 fan is C*-irreducible for every n >= 6): Lean-only build.
# Usage: bash build.sh [WORKDIR]     (default WORKDIR = ./_build next to this script)
# Needs: elan (or lean/lake v4.34.0-rc2 on PATH), network for the pinned Mathlib cache, about 8 GB of RAM.
# Steps: 1) lake project in WORKDIR requiring Mathlib (pinned) and the port in ../../../upstream/lean-port
#        2) copy the Stromquist layer from ../Lemmas (src/ and its two generators) and this package's src/,
#           run the Lemmas generators, build the root modules. The fan certificate is not stored either:
#           the command `fan_cert_def` computes it while FanCStarCert.lean is elaborated, and the kernel
#           checks it in FanCStarCkA / FanCStarCkB.
#        3) print axioms (must be propext, Classical.choice, Quot.sound only)
#        4) compile every controls/*.lean: each MUST fail; the script exits non-zero if one passes.
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
LEM=$(cd "$HERE/../Lemmas" && pwd)
PORT=$(cd "$HERE/../../../upstream/lean-port" && pwd)
W=${1:-$HERE/_build}
MATHLIB_REV=141f6b6455959bfeb0b2a6b04118031191d62683
mkdir -p "$W"; cd "$W"
echo "leanprover/lean4:v4.34.0-rc2" > lean-toolchain
cat > lakefile.toml <<TOML
name = "FanCStar"
defaultTargets = ["FanCStar"]
[leanOptions]
autoImplicit = false
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "$MATHLIB_REV"
[[require]]
name = "FourColor"
path = "$PORT"
[[lean_lib]]
name = "FanCStar"
globs = ["FourColorGeometry.+"]
[[lean_exe]]
name = "gentables"
root = "GenTables"
[[lean_exe]]
name = "genthm4"
root = "GenThm4"
TOML
rm -rf FourColorGeometry && cp -r "$LEM/src/." . && cp -r "$HERE/src/." . \
  && cp "$LEM/gen/GenTables.lean" "$LEM/gen/GenThm4.lean" .
lake exe cache get
lake build gentables genthm4
lake exe gentables > FourColorGeometry/GenTables.lean
lake exe genthm4 > FourColorGeometry/StromquistGameCert2.lean
ROOTS="FourColorGeometry.FanCStarMain FourColorGeometry.FanCStarControlDef"
lake build $ROOTS
THMS="FourColor.FanCStar.fan4_cstar_irred FourColor.FanCStar.core FourColor.FanCStar.link
FourColor.FanCStar.certS_closed FourColor.Stromquist.Wc_open"
{ echo "import FourColorGeometry.FanCStarMain"
  for t in $THMS; do echo "#print axioms $t"; done; } > Axioms.lean
N=$(echo $THMS | wc -w | tr -d ' ')
OUT=$(lake env lean Axioms.lean); echo "$OUT"
[ "$(echo "$OUT" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]")" = "$N" ] || { echo "AXIOM CHECK FAILED"; exit 1; }
echo "== negative controls (each must fail) =="
# A control counts only if it fails because decide evaluated its claim to false (not, say, a broken import).
bad=0; n=0; LOG=$(mktemp)
for c in "$HERE"/controls/*.lean; do
  [ -f "$c" ] || continue; n=$((n+1))
  if lake env lean "$c" >"$LOG" 2>&1; then echo "CONTROL PASSED (bad): $c"; bad=1
  elif [ "$(grep -c "error" "$LOG")" = 1 ] && grep -q "proved that the proposition" "$LOG" && grep -q "^is false" "$LOG"; then echo "control failed as required (decide -> false): $(basename "$c")"
  else echo "CONTROL FAILED FOR ANOTHER REASON (bad): $c"; head -5 "$LOG"; bad=1; fi
done
[ $n -ge 1 ] || { echo "no controls found"; exit 1; }
[ $bad = 0 ] || exit 1
echo "FanCStar OK: $N theorems LEAN-PROVEN, standard axioms, all $n controls fail."
