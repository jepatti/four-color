#!/usr/bin/env bash
# MixedWheels (wheels of pentagons and hexagons, and Winn's lemma without exception): Lean-only build.
# No certificates or generated files in git: the Kempe certificate of Franklin's wheel is rebuilt in Lean.
# Usage: bash build.sh [WORKDIR]     (default WORKDIR = ./_build next to this script)
# Needs: elan (or lean/lake v4.34.0-rc2 on PATH), python3 (md5 check only), network for the pinned Mathlib cache.
# Steps: 1) lake project in WORKDIR requiring Mathlib (pinned) and the port in ../../../upstream/lean-port
#        2) copy the WinnMayer sources of ../WinnMayer/src, then src/ (which replaces four WinnMayer/Lift modules by
#           re-exports of Lean632), the generators of ../../Proofs/older/generators/leangen and generators/; run WinnMayer's
#           generators (../WinnMayer/gen: the W5 certificate and Winn's presentation trees, not stored in git)
#           generators/GenTables.lean writes the witness tables of the 2-extension lemma (FourColorGeometry/GenTables)
#        3) the generator (generators/GenFr.lean) builds the two word automata of Franklin's wheel, the solver input
#           and, with the Lean solver (generators/GenKempe.lean), the Kempe certificate; their md5 is checked against
#           generated.md5. The stub modules Sym/FrK* and Franklin/FrSymData rebuild the same data while Lean
#           elaborates them, and the kernel checks it
#        4) build the roots; print axioms (must be propext, Classical.choice, Quot.sound only)
#        5) compile every controls/*.lean: each proves that a mutated check returns false, and the same claims
#           stated as true must each fail (decide evaluates them to false)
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
WMGEN=$(cd "$HERE/../WinnMayer/gen" && pwd)
W=${1:-$HERE/_build}
MATHLIB_REV=141f6b6455959bfeb0b2a6b04118031191d62683
mkdir -p "$W"; cd "$W"
echo "leanprover/lean4:v4.34.0-rc2" > lean-toolchain
cat > lakefile.toml <<TOML
name = "MixedWheels"
defaultTargets = ["FourColorGeometry"]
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
roots = ["GenCore", "GenFiles", "GenKempe", "GenNfa", "GenFr", "GenW656", "GenW656Cmd", "GenKempeT", "GenT", "GenA9", "OddCls", "GenOdd"]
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
[[lean_exe]]
name = "gentables"
root = "GenTables"
[[lean_lib]]
name = "WinnMayer"
globs = ["WinnMayer.+"]
[[lean_lib]]
name = "Lean632"
globs = ["Lean632.+"]
[[lean_lib]]
name = "FourColorGeometry"
globs = ["FourColorGeometry.+"]
[[lean_lib]]
name = "Hub7"
globs = ["Hub7.+"]
[[lean_lib]]
name = "Ring14"
globs = ["Ring14.+"]
TOML
rm -rf WinnMayer Lean632 FourColorGeometry Hub7 Ring14 Gen*.lean
cp -r "$WM/WinnMayer" . && cp -r "$HERE/src/." . && cp "$GEN"/{GenCore,GenFiles,GenBulk,GenBulkCmd,GenResidual,GenHyb}.lean .
cp "$HERE"/generators/Gen*.lean "$HERE"/generators/OddCls.lean . && cp "$WMGEN/GenW5.lean" .
lake exe cache get
echo "== witness tables of the 2-extension lemma (generators/GenTables.lean, as in Fan4; the kernel re-checks them) =="
lake build gentables
lake exe gentables > FourColorGeometry/GenTables.lean
echo "== WinnMayer's generated files (W5 certificate, Winn's presentation trees; see ../WinnMayer/README.md) =="
lake build genw5
lake exe genw5 .
lake build WinnMayer.Hub WinnMayer.Mayer.MHub WinnMayer.Winn.Hub
DC_ONLY=winn lake env lean "$WMGEN/GenTrees.lean"
echo "== generated data (md5) =="
lake build GenFr
cat > WriteGen.lean <<'L'
import GenFr
#eval do
  IO.FS.writeFile "FrK.in" GenFr.inText
  IO.FS.writeFile "FrK.cert" (← GenFr.certText).2
  IO.FS.writeFile "FrSymData.txt" GenFr.symDataText
L
rm -f FrK.in FrK.cert FrSymData.txt; lake env lean WriteGen.lean
python3 - "$HERE/generated.md5" <<'PY'
import hashlib, sys
bad = [p for h, p in (l.split() for l in open(sys.argv[1]) if l.strip())
       if hashlib.md5(open(p, 'rb').read()).hexdigest() != h]
sys.exit(f"generated data differs from generated.md5: {bad}" if bad else 0)
PY
echo "generated data OK: solver input, Kempe certificate and automata text match generated.md5"
echo "== Kempe certificate of the wheel 6 5 6 5^(2k): stub modules, one at a time (each needs ~7.5 GB) =="
lake build GenW656Cmd
for M in G0W WC0.Tree WC0.P0 WC0.P1 WC0 W656K W656KF WC0J WC1.Tree WC1.P0 WC1.P1 WC1 WC1J WC2.Tree WC2.P0 WC2.P1 WC2 WC2J \
    WC3.Tree WC3.P0 WC3.P1 WC3 WC3J WC4.Tree WC4.P0 WC4.P1 WC4 WC4J WC5.Tree WC5.P0 WC5.P1 WC5 WC5J WC6.Tree WC6.P0 WC6.P1 \
    WC6 WC6J WC7.Tree WC7.P0 WC7.P1 WC7 WC7J W656AllC0 W656CoverD0 W656CoverT W656CoverP0 W656CoverP1 W656Cover W656All; do
  lake build "FourColorGeometry.Sym.$M"
done
echo "== hub-7 wheels (Mayer A10): bulk certificates written at build time by Hub7/Gen/WriteBulkW.lean =="
lake build +GenCore:dynlib +GenFiles:dynlib +GenBulk:dynlib +GenBulkCmd:dynlib Hub7.Configs Hub7.Ctl Hub7.BulkSplit
O=.lake/build/lib/lean
case "$(uname)" in Darwin) EXT=dylib;; *) EXT=so;; esac
DLB=""; for m in GenCore GenFiles GenBulk GenBulkCmd; do DLB="$DLB --load-dynlib=$O/MixedWheels_$m.$EXT"; done
lake env lean $DLB --run Hub7/Gen/WriteBulkW.lean Hub7
lake env lean $DLB --run Hub7/Gen/WriteBulkW.lean Hub7 X
for i in 1 2 3 4 5 6 7 8; do lake build "Hub7.RedW$i"; done
echo "== the fifty-one wheels up to ring 14 with two or more odd pentagon runs: bulk certificates written at build time by Ring14/Gen/WriteBulkR.lean =="
lake build Ring14.Configs
lake env lean $DLB --run Ring14/Gen/WriteBulkR.lean Ring14
lake env lean $DLB --run Ring14/Gen/WriteBulkR.lean Ring14 X
for i in $(seq 1 51); do lake build "Ring14.RedW$i"; done
echo "== Winn's wheels 6 5 6 X (A9): tagged Kempe certificate rebuilt in Lean (GenA9), stub modules one at a time =="
lake build GenA9
for M in A9C.Tree A9C.P0 A9C.P1 A9C A9Lab; do lake build "FourColorGeometry.SymT.$M"; done
echo "== the wheel 5 6^m at every odd hub: eleven-class Kempe game rebuilt in Lean (GenOdd), class modules one at a time =="
lake build GenOdd FourColorGeometry.SymT.OddC.Live
for i in 5 2 8 1 9 10 7 4 3 0 6; do lake build "FourColorGeometry.SymT.OddC.L$i"; done
ROOTS="FourColorGeometry.Franklin.FrFinal FourColorGeometry.MW.MWBlocks FourColorGeometry.MW.MWWinnFull FourColorGeometry.PG.PGCompat FourColorGeometry.PG.PGOddB FourColorGeometry.TH.THMain FourColorGeometry.TH2.T2Main FourColorGeometry.TH3.W3Main FourColorGeometry.TH3.W3Hub5 Hub7.Main Ring14.Main FourColorGeometry.SymT.A9Main FourColorGeometry.SymT.OddMain"
lake build $ROOTS
cat > Axioms.lean <<'L'
import FourColorGeometry.Franklin.FrFinal
import FourColorGeometry.MW.MWBlocks
import FourColorGeometry.MW.MWWinnFull
import FourColorGeometry.PG.PGCompat
import FourColorGeometry.PG.PGOddB
import FourColorGeometry.TH.THMain
import FourColorGeometry.TH2.T2Main
import FourColorGeometry.TH3.W3Main
import FourColorGeometry.TH3.W3Hub5
import Hub7.Main
import Ring14.Main
import FourColorGeometry.SymT.A9Main
import FourColorGeometry.SymT.OddMain
#print axioms FourColor.not_embed_fr
#print axioms FourColor.MW.not_embed_mixed
#print axioms FourColor.MW.not_embed_six
#print axioms FourColor.MW.hexagon_not_all_six
#print axioms FourColor.MW.minor_touches_major
#print axioms FourColor.PG.not_embed_pg
#print axioms FourColor.PG.not_embed_pg_odd_all
#print axioms FourColor.TH.not_embed_two_six
#print axioms FourColor.TH2.not_embed_two_six_odd
#print axioms FourColor.TH3.not_embed_656
#print axioms FourColor.TH3.not_embed_656_hub5
#print axioms FourColor.TH4.not_embed_hub7
#print axioms FourColor.Ring14.not_embed_ring14
#print axioms FourColor.SymT.not_embed_a9
#print axioms FourColor.SymT.not_embed_a9g
#print axioms FourColor.SymT.not_embed_odd
#print axioms FourColor.SymT.not_embed_odd1
L
OUT=$(lake env lean Axioms.lean); echo "$OUT"
# long theorem names make Lean wrap the axiom list over several lines: join them before counting
[ "$(echo "$OUT" | tr '\n' ' ' | tr -s ' ' | grep -o "depends on axioms: \[propext, Classical.choice, Quot.sound\]" | wc -l | tr -d ' ')" = 17 ] || { echo "AXIOM CHECK FAILED"; exit 1; }
echo "== negative controls (each proves a mutated check returns false) =="
bad=0; n=0; LOG=$(mktemp)
for c in "$HERE"/controls/*.lean; do
  [ -f "$c" ] || continue; n=$((n+1))
  k=$(grep -c "= false := by decide" "$c" || true)
  [ "$k" -ge 1 ] || { echo "CONTROL HAS NO '= false' THEOREM (bad): $c"; bad=1; continue; }
  # (a) the mutated check is false: the file compiles, kernel-proved
  if lake env lean "$c" >"$LOG" 2>&1 && ! grep -q "error" "$LOG"; then :
  else echo "CONTROL DID NOT COMPILE (bad): $c"; head -5 "$LOG"; bad=1; continue; fi
  # (b) the same claims stated as true must each FAIL, because decide evaluates them to false
  F="$W/ctl_true_$(basename "$c")"; sed 's/= false := by decide/= true := by decide/' "$c" > "$F"
  if lake env lean "$F" >"$LOG" 2>&1; then echo "CONTROL PASSED WHEN CLAIMED TRUE (bad): $c"; bad=1
  elif [ "$(grep -c "proved that the proposition" "$LOG")" = "$k" ] && [ "$(grep -c "error" "$LOG")" = "$k" ]; then echo "control failed as required ($k claims, decide -> false): $(basename "$c")"
  else echo "CONTROL FAILED FOR ANOTHER REASON (bad): $c"; head -5 "$LOG"; bad=1; fi
  rm -f "$F"
done
echo "== bulk-certificate control: the wheel 7:6^7 must be rejected by the kernel at contractCheck (RedXC, hctr) =="
for x in D A5 A4 A3 A2 A1 A0 B; do lake build "Hub7.RedX$x" >"$LOG" 2>&1 || { echo "CONTROL MODULE RedX$x FAILED TO BUILD (bad)"; tail -5 "$LOG"; bad=1; }; done
if lake build Hub7.RedXC >"$LOG" 2>&1; then echo "CONTROL RedXC PASSED (bad): 7:6^7 accepted"; bad=1
elif grep -q "RedXC.lean:.*(kernel) application type mismatch" "$LOG" && grep -q "theorem hctr" Hub7/RedXC.lean; then echo "control failed as required: 7:6^7 rejected by the kernel at contractCheck"
else echo "CONTROL RedXC FAILED FOR ANOTHER REASON (bad)"; grep -m5 error "$LOG"; bad=1; fi
echo "== bulk-certificate control: the wheel 6:6^6 (ring 12) must be rejected by the kernel at contractCheck (Ring14.RedX, hctr) =="
if lake build Ring14.RedX >"$LOG" 2>&1; then echo "CONTROL Ring14.RedX PASSED (bad): 6:6^6 accepted"; bad=1
elif grep -q "RedX.lean:.*(kernel) application type mismatch" "$LOG" && grep -q "theorem hctr" Ring14/RedX.lean; then echo "control failed as required: 6:6^6 rejected by the kernel at contractCheck"
else echo "CONTROL Ring14.RedX FAILED FOR ANOTHER REASON (bad)"; grep -m5 error "$LOG"; bad=1; fi
[ $n -ge 1 ] || { echo "no controls found"; exit 1; }
[ $bad = 0 ] || exit 1
echo "MixedWheels OK: Franklin's wheel, mixed wheels, even hexagon wheels, Winn's lemma, the gap wheel (every hub degree) and the two-hexagon wheels (both runs odd; odd hub with a run of at least three pentagons; 6 5 6 5^(2k) for every k >= 1, with Kempe changes from k = 2), the remaining hub-7 wheels (Mayer A10) and Winn's even-hub wheels (Mayer A9: 6 5 6 X, and one odd run of at least three pentagons beside a hexagon) and every odd-hub wheel with exactly one odd run of pentagons (and at least one hexagon), and the fifty-one remaining wheels up to ring 14 LEAN-PROVEN, standard axioms, each control fails as required (its mutated checks evaluate to false)."
