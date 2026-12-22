#!/usr/bin/env bash
# generate.sh W G INPUTS : writes every generated module of the Native542 proof into the tree W. The generators
# are in Lean; Python is used only for the build scheduler (scripts/bprn.py). Called by scripts/regenerate.sh (stage gen); W already holds the port files and the hand files.
# The native hub modules are a rewrite of static hub modules, so this first generates a static tree for the same 542
# configurations (Native542/static, in $S558, default W/_s558; skipped when its stamp is current), then:
#   1. copies the static generated files the native proof shares (certificates, Present5/6/9/10/11, rule tables 9-11, ...)
#   2. WriteN558 hubs: FourColorGeometry/N7-N11 from the static hub modules + the records in INPUTS:
#      class<H>.txt (receiver or box lists per hubcap fit), override7/8.txt (new hubcap or split for 17 fits),
#      dfs9/10.txt + hc9/10.txt (split trees for 53 heavy hub 9/10 fits), slots<H>.txt, lists.txt; S558/Slack.lean
#   3. the three hand-split leaves (hub 7 fit 3082, hub 8 fits 2606 and 2684): the Lean split search Em558.tpl runs in
#      the tree once N7/N8 Defs are built, then WriteN558 fix chunks its output.
# Every record is a hint only: a wrong entry gives a check the kernel rejects.
# The names WriteN558, S558 and Native558 come from the earlier 558 version of this proof.
# Env: PORT, COQ, JOBS (as for FCT542), GMEM (memory budget in GB of the small builds, default 10), PJOBS, FJOBS,
#      CERTF17 (a ready CertF17.lean to copy in; generating it needs more than 13 GB), S558, FROM (all | fix).
set -euo pipefail
W=$(cd "${1:?W}" && pwd); G=$(cd "${2:?G}" && pwd); IN=$(cd "${3:?INPUTS}" && pwd)
HERE=$(cd "$G/.." && pwd)
S558=${S558:-$W/_s558}
GW=$W/_gen; mkdir -p "$GW/fix"
md5() { if command -v md5sum >/dev/null; then md5sum; else md5 -r; fi; }
LOGF="${LOGF:-$GW/writen558.log}"; export LOGF
T0=$(date +%s); t() { echo "[$(( $(date +%s) - T0 )) s] $*" | tee -a "$LOGF"; }
STAMP=$( (cat "$IN"/* "$G"/leangen/*.lean "$0") | md5 | cut -d' ' -f1)
if [ -f "$W/.genn558.stamp" ] && [ "$(cat "$W/.genn558.stamp")" = "$STAMP" ]; then
  echo "generated files are up to date (stamp $STAMP): skipping generation"; exit 0
fi
# FROM=fix resumes at step 3 (static tree, shared files and hub modules already written by an earlier run)
FROM=${FROM:-all}
case "$(uname)" in Darwin) EXT=dylib;; *) EXT=so;; esac
LIB="$S558/_gen/.lake/build/lib/lean"
DL=""; for g in GenCore GenFiles GenPresent GenResidual Gen558 GenN558 GenBulk GenBulkCmd GenHyb; do DL="$DL --load-dynlib=$LIB/Gen558_$g.$EXT"; done
BPRN="$HERE/scripts/bprn.py"
if [ "$FROM" != fix ]; then
# 0. the static tree (tree + gen stages only)
t "static tree in $S558"
STAGE=tree bash "$HERE/scripts/regenerate.sh" Native542/static "$S558"
# CertF17 needs more than 13 GB to generate: with CERTF17=<file> it is copied in and generation skips it
if [ -n "${CERTF17:-}" ]; then mkdir -p "$S558/FourColor/Lean632" && cp "$CERTF17" "$S558/FourColor/Lean632/CertF17.lean"; export EFG_SKIP=F17; fi
STAGE=gen bash "$HERE/scripts/regenerate.sh" Native542/static "$S558"
# 1. shared generated files (not the static hub 7/8 share checks, rule tables 7/8 or the static top level)
t "copy shared generated files"
(cd "$S558" && find FourColor -name '*.lean' | grep -vE '^FourColor/(Present7|Present8|FastHub/Rules7|FastHub/Rules8|Complete|Conditional|Discharge)' ; \
   find FourColor/Bulk/Cfg FourColor/Mask -name '*.lean'; echo FourColor/Reduce/Kept.lean; echo FourColor/Kept.lean) | sort -u | \
  while read -r f; do [ -f "$S558/$f" ] && { mkdir -p "$W/$(dirname "$f")"; cp "$S558/$f" "$W/$f"; }; done
# 2. native hub modules
cd "$S558/_gen"   # the generator project of the static run (compiled generators incl. GenN558)
cp "$G/leangen/WriteN558.lean" .
t "WriteN558 hubs"
S558="$S558" OUT="$W" REC="$IN" ONLY=hubs lake env lean $DL WriteN558.lean
fi
# 3. the three hand-split leaves: Lean split search in the tree
t "build N7/N8 Defs for the fix searches"
(cd "$W" && lake exe cache get >/dev/null && BUILD_ROOTS="FourColorGeometry.N7.Defs FourColorGeometry.N8.Defs" python3 "$BPRN" ${JOBS:+--jobs $JOBS} --memory "${GMEM:-10}" --assume-mb 3500 >/dev/null)
# the searches are independent (one .prog each): FJOBS at a time
t "fix searches: $(cd "$W"/_gen && ls em*.lean | tr '\n' ' ')"
(cd "$W" && ls "$W"/_gen/em*.lean | FIXDIR="$GW/fix" xargs -n 1 -P "${FJOBS:-3}" sh -c 'lake env lean "$0" >/dev/null')
grep -h "DONE" "$GW"/fix/*.prog | tee -a "$LOGF"
if grep -q "DONE FAIL" "$GW"/fix/*.prog; then echo "a fix search failed"; exit 1; fi
t "WriteN558 fix"
cd "$S558/_gen" && OUT="$W" FIXDIR="$GW/fix" ONLY=fix lake env lean $DL WriteN558.lean
echo "$STAMP" > "$W/.genn558.stamp"
t "Native542 generated files written into $W"
