#!/usr/bin/env bash
# generate.sh W G INPUTS : writes the static tree that Native542 starts from, in Lean only. Called by
# Native542/generate.sh through scripts/regenerate.sh (stage gen); W already holds the port files and the hand files.
# It has FCT542's configurations and rules but keeps the unsplit hub checks, which WriteN558 rewrites into native ones.
#   W       the static tree (port files + src/ hand files)
#   G       the generators/ folder (the Lean generators are in G/leangen)
#   INPUTS  FCT542/inputs (see FCT542/generate.sh for each file)
# Env: PORT (default ../../../../upstream/lean-port), COQ (default ../../../../upstream/gonthier-coq/theories/proof), JOBS (default 2; ~2 GB RAM per job),
#      PJOBS, GMEM, EFG_SKIP (e.g. F17: keep a CertF17.lean already placed in W).
# Two steps evaluate Lean definitions inside W (the share-rule lists of FourColor.Discharge, and the packed rule
# codes of FourColor.FastHub); they build those modules first (mathlib from the cache).
set -euo pipefail
W=$(cd "${1:?W}" && pwd); G=$(cd "${2:?G}" && pwd); IN=$(cd "${3:?INPUTS}" && pwd)
PORT=$(cd "${PORT:-$G/../../../../upstream/lean-port}" && pwd)
COQ=$(cd "${COQ:-$G/../../../../upstream/gonthier-coq/theories/proof}" && pwd)
JOBS=${JOBS:-2}
GW=$W/_gen; mkdir -p "$GW/inputs"
md5() { if command -v md5sum >/dev/null; then md5sum; else md5 -r; fi; }
STAMP=$( (cat "$IN"/* "$G"/leangen/*.lean "$PORT/FourColor/Configurations.lean" "$W/FourColor/Discharge.lean" \
          "$COQ"/present6.v "$COQ"/present7.v "$COQ"/present8.v "$COQ"/present9.v "$COQ"/present10.v "$COQ"/present11.v "$0") | md5 | cut -d' ' -f1)
if [ -f "$W/.gen558.stamp" ] && [ "$(cat "$W/.gen558.stamp")" = "$STAMP" ]; then
  echo "generated files are up to date (stamp $STAMP): skipping generation"; exit 0
fi
rm -f "$W/.gen558.stamp"
# 1. inputs: fix records, the kept list (hub 6-11 presentations: step 2b)
cp "$IN"/fix*.txt "$IN"/hoist7.txt "$IN"/hoist8.txt "$IN"/chords.tsv "$GW/inputs/"
cp "$IN/Kept.lean" "$W/FourColor/Kept.lean"
# 2. generator project: compiled generator libraries (they import only Lean core)
cd "$GW"
echo "leanprover/lean4:v4.34.0-rc2" > lean-toolchain
cat > lakefile.toml <<TOML
name = "Gen558"
[leanOptions]
autoImplicit = false
[[lean_lib]]
name = "GenCore"
roots = ["GenCore", "GenFiles"]
precompileModules = true
[[lean_lib]]
name = "GenAux"
roots = ["GenPresent", "GenResidual", "GenCoqPresent", "Gen558", "GenN558"]
precompileModules = true
[[lean_lib]]
name = "GenBulkLib"
roots = ["GenBulk", "GenBulkCmd", "GenHyb"]
precompileModules = true
TOML
for f in GenCore GenFiles GenPresent GenResidual Gen558 GenN558 GenBulk GenBulkCmd GenHyb GenCoqPresent CoqToRsst FixPresent Write616 Write558; do cp "$G/leangen/$f.lean" .; done
GEN="GenCore GenFiles GenPresent GenResidual GenCoqPresent Gen558 GenN558 GenBulk GenBulkCmd GenHyb"
for g in $GEN; do lake build "+$g" "+$g:dynlib"; done
case "$(uname)" in Darwin) EXT=dylib;; *) EXT=so;; esac
LIB="$GW/.lake/build/lib/lean"; DL=""
for g in $GEN; do DL="$DL --load-dynlib=$LIB/Gen558_$g.$EXT"; done
# 2b. hub 6-11 presentations: Gonthier–Werner's present6-11.v (CeCILL-B) in line form (GenCoqPresent); 6 with the
#     case splits of inputs/present6.fix (FixPresent), 7, 8 with the safety patch. Same case trees as
#     Robertson–Sanders–Seymour–Thomas's present7-11, which are not needed.
for n in 6 7 8 9 10 11; do
  [ -f "$COQ/present$n.v" ] || { echo "missing $COQ/present$n.v"; exit 1; }
  lake env lean --run CoqToRsst.lean "$COQ/present$n.v" "$GW/inputs/present$n"
done
mv "$GW/inputs/present6" "$GW/inputs/present6.coq"
lake env lean --run FixPresent.lean "$GW/inputs/present6.coq" "$IN/present6.fix" "$GW/inputs/present6"
patch -s "$GW/inputs/present7" "$IN/present7.patch"; patch -s "$GW/inputs/present8" "$IN/present8.patch"
LOGF="${LOGF:-$GW/write558.log}"; export LOGF
T0=$(date +%s); t() { echo "[$(( $(date +%s) - T0 )) s] $*" | tee -a "$LOGF"; }
# 3. port part: port certificates of the kept configurations, Reduce/Kept, the Lean632 certificates of
#    P164-P500, W, X, Y, Z, the G1-G4 chord certificates, TheQuizTree
#    The port stage (Bulk/Cfg, Reduce/Kept, Mask) is needed by none of the tree builds below: it runs in the
#    background (PJOBS tasks) until the end of generation.
t "Write616 lean632,chord,small"
w616() { GROUP14="${GROUP14:-2}" HYB_OKPARTS="${HYB_OKPARTS:-6}" \
  PORT="$PORT" SRC="$W" INPUTS="$GW/inputs" OUT="$W" KEPT="$W/FourColor/Kept.lean" env "$@" lake env lean $DL Write616.lean; }
w616 JOBS="$JOBS" ONLY=lean632,chord,small
t "Write616 port (background)"
( w616 JOBS="${PJOBS:-$JOBS}" ONLY=port LOGF="$GW/write616port.log" > "$GW/write616port.out" 2>&1; echo $? > "$GW/write616port.rc" ) &
PORT_PID=$!
# 4. fan-configuration certificates, hub presentations (Present5-11 Chk/Step, patched + deduplicated)
t "Write558 efg,emit"
PORT="$PORT" SRC="$W" INPUTS="$GW/inputs" OUT="$W" ONLY=efg,emit lake env lean $DL Write558.lean
# 5. share-rule lists: evaluated from FourColor.Discharge in the tree
t "rule lists (FourColor.Discharge)"
(cd "$W" && lake exe cache get >/dev/null && BUILD_ROOTS="FourColor.Discharge" python3 "$G/../scripts/bprn.py" --jobs "$JOBS" --memory "${GMEM:-10}" --assume-mb 3500 >/dev/null && lake env lean --run "$G/leangen/PrintRules558.lean" > "$GW/rules.lean")
t "Write558 defs (Defs, Parts, hoisted facts)"
PORT="$PORT" INPUTS="$GW/inputs" OUT="$W" RULES="$GW/rules.lean" ONLY=defs lake env lean $DL Write558.lean
# 6. packed rule tables: evaluated from Present7-11Defs + FourColor.FastHub in the tree
t "rule codes (Present7-11Defs, FastHub)"
(cd "$W" && BUILD_ROOTS="FourColor.FastHub $(for n in 7 8 9 10 11; do printf 'FourColor.Present%sDefs ' $n; done)" python3 "$G/../scripts/bprn.py" --jobs "$JOBS" --memory "${GMEM:-10}" --assume-mb 3500 >/dev/null)
for n in 7 8 9 10 11; do
  (cd "$W" && lake env lean "$W/_gen/probe$n.lean") > "$GW/body$n.txt"
  grep -q "^def fK$n" "$GW/body$n.txt" || { echo "probe $n failed"; cat "$GW/body$n.txt" | head; exit 1; }
done
t "Write558 rules"
PORT="$PORT" OUT="$W" BODIES="$GW" ONLY=rules lake env lean $DL Write558.lean
t "wait for Write616 port"
wait "$PORT_PID" || true
[ "$(cat "$GW/write616port.rc" 2>/dev/null)" = 0 ] || { echo "Write616 port failed:"; tail -20 "$GW/write616port.out"; exit 1; }
echo "$STAMP" > "$W/.gen558.stamp"
t "static files for Native542 written into $W"
