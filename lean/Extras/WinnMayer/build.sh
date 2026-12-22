#!/usr/bin/env bash
# WinnMayer (seven neighbors, Mayer's 7s, Winn's lemma): Lean-only build.
# Usage: bash build.sh [WORKDIR]     (default WORKDIR = ./_build next to this script)
# Needs: elan (or lean/lake v4.34.0-rc2 on PATH), network for the pinned Mathlib cache.
# Steps: 1) lake project in WORKDIR requiring Mathlib (pinned) and the port in ../../../upstream/lean-port
#        2) copy src/, gen/ and the certificate generators of ../../Proofs/older/generators/leangen in
#        3) generate: the W5 certificate (compiled generator gen/GenW5.lean, no Mathlib) and the presentation
#           trees (our own searches, gen/GenTrees.lean); nothing generated is stored in git
#        4) build the four root modules (the other certificates are computed while elaborating)
#        5) print axioms (must be propext, Classical.choice, Quot.sound only)
#        6) compile every controls/*.lean: each MUST fail; the script exits non-zero if one passes.
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
PORT=$(cd "$HERE/../../../upstream/lean-port" && pwd)
GEN=$(cd "$HERE/../../Proofs/older/generators/leangen" && pwd)
W=${1:-$HERE/_build}
MATHLIB_REV=141f6b6455959bfeb0b2a6b04118031191d62683
mkdir -p "$W"; cd "$W"
echo "leanprover/lean4:v4.34.0-rc2" > lean-toolchain
cat > lakefile.toml <<TOML
name = "WinnMayer"
defaultTargets = ["WinnMayer"]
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
name = "GenCore"
roots = ["GenCore", "GenFiles"]
precompileModules = true
[[lean_lib]]
name = "GenBulkLib"
roots = ["GenBulk", "GenBulkCmd"]
precompileModules = true
[[lean_lib]]
name = "GenHybLib"
roots = ["GenResidual", "GenHyb"]
[[lean_exe]]
name = "genw5"
root = "GenW5"
[[lean_lib]]
name = "WinnMayer"
globs = ["WinnMayer.+"]
TOML
rm -rf WinnMayer Gen*.lean && cp -r "$HERE/src/." . && cp "$GEN"/{GenCore,GenFiles,GenBulk,GenBulkCmd,GenResidual,GenHyb}.lean . && cp "$HERE/gen/GenW5.lean" .
lake exe cache get
echo "== generate the W5 coloring certificate =="
lake build genw5
lake exe genw5 .
echo "== generate the presentation trees (our own searches) =="
lake build WinnMayer.Hub WinnMayer.Mayer.MHub WinnMayer.Winn.Hub
DC_ONLY=six,winn lake env lean "$HERE/gen/GenTrees.lean"
# the hub-5 search of Mayer's case takes a few minutes on one core: build the seven-neighbor theorem and Winn's lemma meanwhile
DC_ONLY=mayer lake env lean "$HERE/gen/GenTrees.lean" & GENPID=$!
lake build WinnMayer.Final WinnMayer.Winn.Final5 WinnMayer.Winn.Final6
wait $GENPID
ROOTS="WinnMayer.Final WinnMayer.Mayer.Final WinnMayer.Winn.Final5 WinnMayer.Winn.Final6"
lake build $ROOTS
cat > Axioms.lean <<'L'
import WinnMayer.Final
import WinnMayer.Mayer.Final
import WinnMayer.Winn.Final5
import WinnMayer.Winn.Final6
#print axioms FourColor.WinnMayer.minimalCounterExample_has_arity_ge_seven
#print axioms FourColor.WinnMayer.Mayer.minimalCounterExample_big_or_adjacent_sevens
#print axioms FourColor.WinnMayer.Winn.pentagon_touches_major
#print axioms FourColor.WinnMayer.Winn.minor_touches_major
L
OUT=$(lake env lean Axioms.lean); echo "$OUT"
# long theorem names make Lean wrap the axiom list over several lines: join them before counting
[ "$(echo "$OUT" | tr '\n' ' ' | tr -s ' ' | grep -o "depends on axioms: \[propext, Classical.choice, Quot.sound\]" | wc -l | tr -d ' ')" = 4 ] || { echo "AXIOM CHECK FAILED"; exit 1; }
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
echo "WinnMayer OK: seven neighbors, Mayer's 7s and Winn's lemma LEAN-PROVEN, standard axioms, all controls fail."
