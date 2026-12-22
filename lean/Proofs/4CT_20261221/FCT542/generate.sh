#!/usr/bin/env bash
# generate.sh W G INPUTS : writes every generated module of the static FCT542 proof into the tree W, in Lean only
# (no Python or C). Called by scripts/regenerate.sh (stage gen); W already holds the port files and the hand files.
#   W       the proof tree (port files + src/ hand files)
#   G       the generators/ folder (the Lean generators are in G/leangen)
#   INPUTS  FCT542/inputs:
#           Kept.lean            the 523 kept port configurations and the four block-count pieces
#           present6.fix         explicit case splits for the 11 hub-6 steps the line form cannot take from present6.v
#           fix6-11.txt          the bundle's presentation fixes per hub
#           present7/8.patch     safety patch of the hub 7/8 presentations 
#           hoist7/8.txt         which spoke bounds are proved once on an ancestor part (hub 7, 8)
#           chords.tsv           the G1-G4 reducers
# Env: PORT (default ../../../../upstream/lean-port), COQ (default ../../../../upstream/gonthier-coq/theories/proof), JOBS (default 2; ~2 GB RAM per job),
#      PJOBS, SJOBS (default JOBS: tasks of the background port stage and of the check splitting), GMEM (default 10: GB for tree builds),
#      EFG_SKIP (e.g. F17: keep a CertF17.lean already placed in W; generating it needs more than 13 GB).
# Memory settings: DEFS_SPLIT (each hub's rule fork checked on chunks of the share rule's donor
# patterns, FourColor/DruleSplit.lean), RULES_SUFFIX / RULES_SPLIT8 (rule tables index chunk-local suffixes; hub 8
# split like hub 7), GROUP14 / HYB_OKPARTS.
# Two steps evaluate Lean definitions inside W (the share-rule lists of FourColor.Discharge, and the packed rule
# codes of FourColor.FastHub); they build those modules first (mathlib from the cache).
set -euo pipefail
W=$(cd "${1:?W}" && pwd); G=$(cd "${2:?G}" && pwd); IN=$(cd "${3:?INPUTS}" && pwd)
PORT=$(cd "${PORT:-$G/../../../../upstream/lean-port}" && pwd)
COQ=$(cd "${COQ:-$G/../../../../upstream/gonthier-coq/theories/proof}" && pwd)
JOBS=${JOBS:-2}
# Tree builds inside generation go through bprn (at most $JOBS modules, at most $GMEM GB predicted), never bare
# `lake build`, which runs one lean per core and needs more memory.
BPRN="$G/../scripts/bprn.py"
tbuild() { (cd "$W" && BUILD_ROOTS="$*" python3 "$BPRN" --jobs "$JOBS" --memory "${GMEM:-10}" >/dev/null); }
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
#    The port stage is needed by none of the tree builds below: it runs in the background until the end.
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
(cd "$W" && lake exe cache get >/dev/null) && tbuild FourColor.Discharge FourColor.DruleSplit && (cd "$W" && lake env lean --run "$G/leangen/PrintRules558.lean" > "$GW/rules.lean" \
  && lake env lean --run "$G/leangen/PrintDrules.lean" "${DRULE_CHUNK:-300}" >> "$GW/rules.lean")
t "Write558 defs (Defs, Parts, hoisted facts)"
CHK_GROUP="${CHK_GROUP:-10}" DEFS_SPLIT=1 PORT="$PORT" INPUTS="$GW/inputs" OUT="$W" RULES="$GW/rules.lean" ONLY=defs lake env lean $DL Write558.lean
# 6. packed rule tables: evaluated from Present7-11Defs + FourColor.FastHub in the tree
t "rule codes (Present7-11Defs, FastHub)"
tbuild FourColor.FastHub $(for n in 7 8 9 10 11; do printf 'FourColor.Present%sDefs ' $n; done)
for n in 7 8 9 10 11; do
  (cd "$W" && lake env lean "$W/_gen/probe$n.lean") > "$GW/body$n.txt"
  grep -q "^def fK$n" "$GW/body$n.txt" || { echo "probe $n failed"; cat "$GW/body$n.txt" | head; exit 1; }
done
t "Write558 rules"
RULES_SUFFIX=1 RULES_SPLIT8=1 PORT="$PORT" OUT="$W" BODIES="$GW" ONLY=rules lake env lean $DL Write558.lean
if [ "${PRE_FACTS:-1}" = 1 ]; then
  # Rule pre-filter for the hub 7/8 Facts modules (FourColor.FastHub.PreSort): each module sorts the rule
  # lists once against the union of its parts; checked in the kernel, so any filter is sound.
  t "rule pre-filter (Present7/8 Facts)"
  for n in 7 8; do
    tbuild FourColor.FastHub.PreSort FourColor.FastHub.RuleFilter FourColor.KernelRfl "FourColor.FastHub.Rules$n" \
       $(cd "$W" && ls FourColor/Present${n}HQ*.lean | sed 's|/|.|g; s|\.lean$||') \
     && (cd "$W" && : > "$GW/prefacts$n.log" && ls FourColor/Present${n}Facts*.lean | xargs -n 32 -P "${SJOBS:-$JOBS}" lake env lean --run "$G/leangen/PreFacts.lean" $n >> "$GW/prefacts$n.log")
  done
fi
if [ "${SPLIT_CHK:-1}" = 1 ]; then
  # Branch splitting of the heavy packed hub checks (FourColor.FastHub.Split1): SplitChk counts the work of
  # every top-level branch of each check's search and rewrites the heavy checks as theorems over groups of
  # branches. Budgets are in units of that count, per hub (a branch group of about a quarter second of
  # evaluation); the count is deterministic, and every group is checked by the kernel.
  t "branch splitting of heavy hub checks"
  budget() { case $1 in 7) echo "780 1250";; 8) echo "2500 4000";; 9) echo "26000 42000";; *) echo "50000 80000";; esac; }
  # hub 11 is left whole: splitting its one heavy module raised it from 5.6 to 8.1 GB (likely because every group re-sorts the rules)
  for n in 7 8 9 10; do
    if [ $n -le 8 ]; then files=$(cd "$W" && ls FourColor/Present${n}Facts*.lean); else files=$(cd "$W" && ls FourColor/Present${n}Chk*.lean); fi
    (cd "$W" && BUILD_ROOTS="FourColor.FastHub.Split1 FourColor.KeptTree FourColor.FastHub.Rules$n FourColor.Present${n}Defs $(ls FourColor/Present${n}HQ*.lean 2>/dev/null | sed 's|/|.|g; s|\.lean$||')" \
       python3 "$BPRN" --jobs "$JOBS" --memory "${GMEM:-10}" --assume-mb 3500 >/dev/null \
     && echo "$files" | xargs -n 16 -P "${SJOBS:-$JOBS}" lake env lean --run "$G/leangen/SplitChk.lean" $n $(budget $n) >> "$GW/splitchk$n.log")
  done
fi
if [ "${REGROUP_STEP:-1}" = 1 ]; then
  # The hub 7/8 step modules form one import chain; RegroupStep re-cuts them by theorem dependency
  # (layers of 11 levels, connected components, at most 150 theorems a module), so they build in parallel.
  t "regroup hub step modules by dependency"
  for n in 7 8; do (cd "$W" && lake env lean --run "$G/leangen/RegroupStep.lean" FourColor $n 11 150 >> "$GW/regroup.log"); done
fi
t "wait for Write616 port"
wait "$PORT_PID" || true
[ "$(cat "$GW/write616port.rc" 2>/dev/null)" = 0 ] || { echo "Write616 port failed:"; tail -20 "$GW/write616port.out"; exit 1; }
if [ "${MODULES:-1}" = 1 ]; then
  # Lean module system: importers load only what a module exports, about 0.8-1 GB less per module.
  t "convert the tree to the module system"
  (cd "$W" && lake env lean --run "$G/leangen/ToModule.lean" . >> "$GW/tomodule.log")
fi
echo "$STAMP" > "$W/.gen558.stamp"
t "FCT542 generated files written into $W"
