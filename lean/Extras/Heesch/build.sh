#!/usr/bin/env bash
# Heesch (the nineteen configurations of Heesch 1972, and his theorem on degrees 5 and 7 without 6s): Lean-only build.
# Usage: bash build.sh [WORKDIR]     (default WORKDIR = ./_build next to this script)
#        JOBS=k bash build.sh        (certificate modules built k at a time; default 2; each needs about 4 GB)
# Needs: elan (or lean/lake v4.34.0-rc2 on PATH), network for the pinned Mathlib cache.
# Steps: 1) lake project in WORKDIR requiring Mathlib (pinned) and the port in ../../../upstream/lean-port
#        2) copy the WinnMayer sources of ../WinnMayer/src (unchanged), then src/, then the four certificate
#           generators of ../../Proofs/older/generators/leangen
#        3) write the reducibility files RedR1..RedR19 with the compiled bulk generator (Heesch/Gen/WriteBulk)
#        4) build the reducibility proofs one module at a time, then the discharging kit
#        5) generate the no-6s case tree with the compiled generator HGen (Heesch/Gen/WriteCert): it writes the
#           certificate modules Heesch/Cert/C*.lean, Root.lean and four negative controls; nothing is stored
#        6) build the certificate modules with plain `lean` (children first), then Root
#        7) print axioms (must be propext, Classical.choice, Quot.sound only)
#        8) compile every controls/*.lean and every generated control: each MUST fail; the script exits non-zero if one passes.
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
PORT=$(cd "$HERE/../../../upstream/lean-port" && pwd)
GEN=$(cd "$HERE/../../Proofs/older/generators/leangen" && pwd)
WM=$(cd "$HERE/../WinnMayer/src" && pwd)
W=${1:-$HERE/_build}
JOBS=${JOBS:-2}
MATHLIB_REV=141f6b6455959bfeb0b2a6b04118031191d62683
mkdir -p "$W"; cd "$W"
echo "leanprover/lean4:v4.34.0-rc2" > lean-toolchain
cat > lakefile.toml <<TOML
name = "Heesch"
defaultTargets = ["Heesch"]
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
name = "HGen"
roots = ["HGen.Core", "HGen.Close", "HGen.UBE", "HGen.QData", "HGen.Tree", "HGen.Emit"]
precompileModules = true
[[lean_lib]]
name = "WinnMayer"
globs = ["WinnMayer.+"]
[[lean_lib]]
name = "Heesch"
globs = ["Heesch.+"]
TOML
rm -rf WinnMayer Heesch HGen Gen*.lean controls-gen
cp -r "$WM/WinnMayer" . && cp -r "$HERE/src/." . && cp "$GEN"/{GenCore,GenFiles,GenBulk,GenBulkCmd}.lean .
lake exe cache get
O=.lake/build/lib/lean
case "$(uname)" in Darwin) EXT=dylib;; *) EXT=so;; esac
# reducibility certificates of all nineteen, written by the compiled bulk generator
lake build +GenCore:dynlib +GenFiles:dynlib +GenBulk:dynlib +GenBulkCmd:dynlib Heesch.Configs Heesch.BulkSplit
DLB=""; for m in GenCore GenFiles GenBulk GenBulkCmd; do DLB="$DLB --load-dynlib=$O/Heesch_$m.$EXT"; done
lake env lean $DLB --run Heesch/Gen/WriteBulk.lean Heesch
# reducibility, one module at a time (ring 13 and up: eleven modules per configuration, each a few kernel steps)
for n in 1 2 3 4 5 6 7 8 9 11 12 14; do lake build "Heesch.RedR$n"; done
for n in 10 13 15 16 17 18 19; do
  for x in D A5 A4 A3 A2 A1 A0 B C P ""; do lake build "Heesch.RedR$n$x"; done
done
# then the discharging kit
for m in Final Dis.FTree; do lake build "Heesch.$m"; done
# the case tree: quiz data from the checker's own definitions, then the compiled generator writes the modules
lake env lean --run Heesch/Gen/DumpQuiz.lean HGen/QData.lean
lake build +HGen.Core:dynlib +HGen.Close:dynlib +HGen.UBE:dynlib +HGen.QData:dynlib +HGen.Tree:dynlib +HGen.Emit:dynlib
DLH=""; for m in Core Close UBE QData Tree Emit; do DLH="$DLH --load-dynlib=$O/Heesch_HGen_$m.$EXT"; done
lake env lean $DLH --run Heesch/Gen/WriteCert.lean Heesch/Cert controls-gen
# certificate modules: a chunk imports only chunks with larger numbers, so start them in decreasing order and let
# each wait for the .olean files of its imports
mkdir -p "$O/Heesch/Cert"
export O
CERTDIR=${CERTDIR:-Heesch/Cert}
export CERTDIR
mk() {
  local n=$1 f=$CERTDIR/$1.lean i
  for i in $(grep -o "^import ${CERTDIR//\//\\.}\.C[0-9]*" "$f" | sed 's/.*\.//'); do
    until [ -f "$O/$CERTDIR/$i.olean" ] || [ -f "$O/$CERTDIR/$i.fail" ]; do sleep 2; done
    [ -f "$O/$CERTDIR/$i.olean" ] || { touch "$O/$CERTDIR/$n.fail"; echo "skip $n (import $i failed)"; return 1; }
  done
  if lake env lean -o "$O/$CERTDIR/$n.olean.tmp" -i "$O/$CERTDIR/$n.ilean" "$f" > "$O/$CERTDIR/$n.log" 2>&1; then
    mv "$O/$CERTDIR/$n.olean.tmp" "$O/$CERTDIR/$n.olean"; echo "ok $n"
  else touch "$O/$CERTDIR/$n.fail"; echo "FAILED $n"; cat "$O/$CERTDIR/$n.log"; return 1; fi
}
export -f mk
rm -f "$O"/Heesch/Cert/*.fail "$O"/Heesch/Cert/*.olean
NC=$(ls Heesch/Cert/C*.lean | wc -l | tr -d ' ')
seq $((NC - 1)) -1 0 | sed 's/^/C/' | xargs -P "$JOBS" -I{} bash -c 'mk {}' | tee >(cat >&2) | grep -c '^ok' \
  | { read k; echo "certificate modules built: $k of $NC"; [ "$k" = "$NC" ]; }
mk Root
cat > Axioms.lean <<'L'
import Heesch.Final
import Heesch.Cert.Root
#print axioms FourColor.WinnMayer.Heesch.heesch_reducible
#print axioms FourColor.WinnMayer.Heesch.heesch_no_fit
#print axioms FourColor.WinnMayer.Heesch.not_embed_hR18
#print axioms FourColor.WinnMayer.Heesch.Dis.F.Cert.heesch_no6
L
OUT=$(lake env lean Axioms.lean); echo "$OUT"
[ "$(echo "$OUT" | tr '\n' ' ' | tr -s ' ' | grep -o "depends on axioms: \[propext, Classical.choice, Quot.sound\]" | wc -l | tr -d ' ')" = 4 ] || { echo "AXIOM CHECK FAILED"; exit 1; }
echo "== negative controls (each must fail) =="
# A control counts only if it fails because decide evaluated its claim to false (not, say, a broken import).
check_controls() {
bad=0; n=0; LOG=$(mktemp)
for c in "$@"; do
  [ -f "$c" ] || continue; n=$((n+1))
  if lake env lean "$c" >"$LOG" 2>&1; then echo "CONTROL PASSED (bad): $c"; bad=1
  elif [ "$(grep -c "error" "$LOG")" = 1 ] && grep -q "proved that the proposition" "$LOG" && grep -q "^is false" "$LOG"; then echo "control failed as required (decide -> false): $(basename "$c")"
  else echo "CONTROL FAILED FOR ANOTHER REASON (bad): $c"; head -5 "$LOG"; bad=1; fi
done
[ $n -ge 1 ] || { echo "no controls found"; exit 1; }
[ $bad = 0 ] || exit 1
}
NG=$(ls controls-gen/*.lean 2>/dev/null | wc -l | tr -d ' ')
[ "$NG" = 4 ] || { echo "expected 4 generated controls in controls-gen/, found $NG"; exit 1; }
check_controls "$HERE"/controls/*.lean controls-gen/*.lean
echo "Heesch OK: the nineteen configurations and the no-6s theorem LEAN-PROVEN, standard axioms, all controls fail."

