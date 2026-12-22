#!/usr/bin/env bash
# Fan4 (Stromquist's 2-extension theorem; the n-4 fan is never D-reducible): Lean-only build.
# Usage: bash build.sh [WORKDIR]     (default WORKDIR = ./_build next to this script)
# Needs: elan (or lean/lake v4.34.0-rc2 on PATH), network for the pinned Mathlib cache.
# Steps: 1) lake project in WORKDIR requiring Mathlib (pinned) and the port in ../../../upstream/lean-port
#        2) copy src/ (hand-written Lean) in, generate the witness tables with gen/GenTables.lean,
#           build the root module (the kernel checks the tables)
#        3) print axioms (must be propext, Classical.choice, Quot.sound only)
#        4) compile every controls/*.lean: each MUST fail; the script exits non-zero if one passes.
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
PORT=$(cd "$HERE/../../../upstream/lean-port" && pwd)
W=${1:-$HERE/_build}
MATHLIB_REV=141f6b6455959bfeb0b2a6b04118031191d62683
mkdir -p "$W"; cd "$W"
echo "leanprover/lean4:v4.34.0-rc2" > lean-toolchain
cat > lakefile.toml <<TOML
name = "Fan4"
defaultTargets = ["Fan4"]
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
name = "Fan4"
globs = ["FourColorGeometry.+", "Lean632.+"]
[[lean_exe]]
name = "gentables"
root = "GenTables"
TOML
rm -rf FourColorGeometry Lean632 && cp -r "$HERE/src/." . && cp "$HERE/gen/GenTables.lean" .
lake exe cache get
# No table is stored: a Lean program searches for the witness tables and writes the module.
lake build gentables
lake exe gentables > FourColorGeometry/GenTables.lean
ROOTS="FourColorGeometry.StromquistPort"
lake build $ROOTS
cat > Axioms.lean <<'L'
import FourColorGeometry.StromquistPort
#print axioms FourColor.Stromquist.stromquist_two_extension
#print axioms FourColor.Stromquist.fan4_not_dred
#print axioms FourColor.StromquistPort.port_two_extension
#print axioms FourColor.StromquistPort.port_fan4_not_dred
L
OUT=$(lake env lean Axioms.lean); echo "$OUT"
[ "$(echo "$OUT" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]")" = 4 ] || { echo "AXIOM CHECK FAILED"; exit 1; }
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
echo "Fan4 OK: stromquist_two_extension, fan4_not_dred, port_two_extension, port_fan4_not_dred LEAN-PROVEN, standard axioms, all controls fail."
