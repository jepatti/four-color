#!/usr/bin/env bash
# generate.sh W G INPUTS : writes every generated module of the FCT600 proof (port certificates, hub checks, step regroup, module system) into the tree W, in Lean only
# (no Python or C). Called by scripts/regenerate.sh (stage gen); W already holds the port files and the hand files.
#   W       the proof tree (port files + src/ hand files)
#   G       the generators/ folder (the Lean generators are in G/leangen)
#   INPUTS  FCT600/inputs: refine7/8.tsv (hub 7/8 presentation refinements), chords.tsv (the G1-G4 reducers),
#           present7/8.patch (5 + 1 changed lines of the hub 7/8 presentations)
# Hub 7/8 presentations: Gonthier–Werner's present7.v/present8.v (CeCILL-B), converted to line form by
#   GenCoqPresent (same case trees as Robertson–Sanders–Seymour–Thomas's present7/8, which are not needed).
# Env: PORT (full port snapshot, default ../../../../upstream/lean-port), COQ (default ../../../../upstream/gonthier-coq/theories/proof),
#      JOBS (default 2;
#      ~2 GB RAM per job).
# Writes: port certificates of the kept configurations (FourColor/Bulk/Cfg/Grp*, Hyb*, FourColor/Mask/Cfg*,
#         Reduce/Kept), Present5-11, the Lean632 certificates, the G1-G4 chord certificates, TheQuizTree.
set -euo pipefail
W=$(cd "${1:?W}" && pwd); G=$(cd "${2:?G}" && pwd); IN=$(cd "${3:?INPUTS}" && pwd)
PORT=$(cd "${PORT:-$G/../../../../upstream/lean-port}" && pwd)
COQ=$(cd "${COQ:-$G/../../../../upstream/gonthier-coq/theories/proof}" && pwd)
JOBS=${JOBS:-2}
GW=$W/_gen; mkdir -p "$GW/inputs"
# skip everything when the inputs, generators and kept list are those of the last finished run (stamp written at the end)
STAMP=$( (cat "$IN"/* "$G"/leangen/*.lean "$W/FourColor/Kept.lean" "$PORT/FourColor/Configurations.lean" \
          "$COQ/present7.v" "$COQ/present8.v" "$0") | { if command -v md5sum >/dev/null; then md5sum; else md5 -r; fi; } | cut -d' ' -f1)
if [ -f "$W/.gen616.stamp" ] && [ "$(cat "$W/.gen616.stamp")" = "$STAMP" ]; then
  echo "generated files are up to date (stamp $STAMP): skipping generation"; exit 0
fi
rm -f "$W/.gen616.stamp"
cp "$IN"/refine7.tsv "$IN"/refine8.tsv "$IN"/chords.tsv "$GW/inputs/"
# 2. generator project: compiled generator libraries (they import only Lean core)
cd "$GW"
echo "leanprover/lean4:v4.34.0-rc2" > lean-toolchain
cat > lakefile.toml <<TOML
name = "Gen616"
[leanOptions]
autoImplicit = false
[[lean_lib]]
name = "GenCore"
roots = ["GenCore", "GenFiles"]
precompileModules = true
[[lean_lib]]
name = "GenAux"
roots = ["GenPresent", "GenResidual", "GenCoqPresent"]
precompileModules = true
[[lean_lib]]
name = "GenBulkLib"
roots = ["GenBulk", "GenBulkCmd", "GenHyb"]
precompileModules = true
TOML
for f in GenCore GenFiles GenPresent GenResidual GenBulk GenBulkCmd GenHyb GenCoqPresent CoqToRsst Write616; do cp "$G/leangen/$f.lean" .; done
GEN="GenCore GenFiles GenPresent GenResidual GenCoqPresent GenBulk GenBulkCmd GenHyb"
for g in $GEN; do lake build "+$g" "+$g:dynlib"; done
case "$(uname)" in Darwin) EXT=dylib;; *) EXT=so;; esac
LIB="$GW/.lake/build/lib/lean"; DL=""
for g in $GEN; do DL="$DL --load-dynlib=$LIB/Gen616_$g.$EXT"; done
# 3. hub 7/8 presentations: Gonthier–Werner's scripts in line form, with the safety patch
for n in 7 8; do
  [ -f "$COQ/present$n.v" ] || { echo "missing $COQ/present$n.v"; exit 1; }
  lake env lean --run CoqToRsst.lean "$COQ/present$n.v" "$GW/inputs/present$n"
  patch -s "$GW/inputs/present$n" "$IN/present$n.patch"
done
# 4. write the generated modules (Lean evaluates Write616.lean; compiled code through the dynlibs).
#    Memory settings: ring-14 groups of 2, 9 checks per presentation module, 6 hybrid parts
GROUP14="${GROUP14:-2}" PRESENT_CHK="${PRESENT_CHK:-9}" HYB_OKPARTS="${HYB_OKPARTS:-6}" \
LOGF="${LOGF:-$GW/write616.log}" PORT="$PORT" SRC="$W" INPUTS="$GW/inputs" OUT="$W" KEPT="$W/FourColor/Kept.lean" JOBS="$JOBS" \
  lake env lean $DL Write616.lean
# 5. the hub 7/8 step modules form one import chain; RegroupStep re-cuts them by theorem dependency
#    (layers of 11 levels, connected components, at most 150 theorems a module), so they build in parallel.
if [ "${REGROUP_STEP:-1}" = 1 ]; then
  for n in 7 8; do (cd "$W" && lean --run "$G/leangen/RegroupStep.lean" FourColor $n 11 150 >> "$GW/regroup.log"); done
fi
# 6. Lean module system: importers load only what a module exports, about 0.8-1 GB less per module.
if [ "${MODULES:-1}" = 1 ]; then
  (cd "$W" && lean --run "$G/leangen/ToModule.lean" . >> "$GW/tomodule.log")
fi
echo "$STAMP" > "$W/.gen616.stamp"
echo "FCT600 generated files written into $W"
