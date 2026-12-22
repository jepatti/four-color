#!/usr/bin/env bash
# Heptagon family F7 (hub degree n >= 5; RSST 24, 27, 113, 405 are its members at n = 5..8): Lean-only build from small search records.
# No generated files in git. One python3 generator, generators/gen_nat.py, writes Shape/N1, N2 and Fin, which the root
# imports; like every other module they are checked by the Lean kernel, so the generator is not trusted.
# Usage: bash build.sh [JOBS] [WORKDIR]   (JOBS default 3: allow ~7 GB RAM per job; WORKDIR default ./_build)
# Needs: elan (or lean/lake v4.34.0-rc2 on PATH), git, python3 (scheduler, md5 check, and gen_nat.py in step 3), network for the Mathlib
# cache. Rerunning resumes: finished modules are kept.
# Steps: 1) lake project in WORKDIR requiring Mathlib (pinned) and the port snapshot in upstream/lean-port (corun1024/4ct @ 3db71e0), plus the
#           generator libraries (generators/Gen*.lean, compiled to native code: precompileModules)
#        2) check the search record against records.md5 (lake does not track files read during elaboration).
#           Records = which class wins at which level with which split (records/f7_1.txt odd, records/f7_0.txt even
#           parts); they are only hints:
#           every certificate is found again by the Kempe solver (generators/GenKempe.lean) and checked by the kernel
#        3) write the small stub modules (generators/WriteStubs.lean); each stub calls a generator command that
#           rebuilds its data while Lean elaborates it, and the kernel checks the result
#           (the even half runs every part's target ladder + Kempe search here, JOBS at once; ~1-2 CPU-h)
#        4) build every module of $ROOT (default F7Family: every hub n >= 5; ROOT=FourColorGeometry.F7Kempe.F7Join = odd
#           hubs only) (module DAG, JOBS at once, resumable)
#        5) print axioms (must be propext, Classical.choice, Quot.sound only)
#        6) compile every controls/*.lean: each proves that a mutated check returns false, and the same
#           claims stated as true must each fail (decide evaluates them to false)
#        7) optional RSST cross-reference  8) shape at every hub size  9) nested program f7G: every hub n >= 5
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
JOBS=${1:-3}; export JOBS
W=${2:-$HERE/_build}
PORT=$(cd "$HERE/../../../upstream/lean-port" && pwd)   # the port snapshot in this repository (corun1024/4ct @ 3db71e0)
MATHLIB_REV=141f6b6455959bfeb0b2a6b04118031191d62683
mkdir -p "$W"; cd "$W"
rm -rf port && mkdir port && (cd "$PORT" && tar cf - --exclude .lake .) | (cd port && tar xf -)
echo "leanprover/lean4:v4.34.0-rc2" > lean-toolchain
cat > lakefile.toml <<TOML
name = "Heptagon"
[leanOptions]
autoImplicit = false
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "$MATHLIB_REV"
[[require]]
name = "FourColor"
path = "port"
[[lean_lib]]
name = "GenCore"
roots = ["GenCore", "GenFiles", "GenKempe"]
precompileModules = true
[[lean_lib]]
name = "GenFanLib"
roots = ["GenFan", "GenFan3", "GenRounds", "GenG0H6", "GenG0F7", "GenF7", "GenF7E"]
precompileModules = true
[[lean_lib]]
name = "GenBulkLib"
roots = ["GenBulk", "GenBulkCmd"]
precompileModules = true
TOML
echo "== 1. Mathlib cache, port modules, generator libraries =="
cp "$HERE"/generators/Gen*.lean .
lake exe cache get
PORTMODS=$(grep -rhoE '^import FourColor\.[A-Za-z0-9_.]+' "$HERE/src" "$HERE/generators" | cut -d' ' -f2 | sort -u)
lake build $PORTMODS
GEN="GenCore GenFiles GenKempe GenFan GenRounds GenFan3 GenG0H6 GenG0F7 GenF7 GenF7E GenBulk GenBulkCmd"
for g in $GEN; do lake build "+$g" "+$g:dynlib"; done
case "$(uname)" in Darwin) EXT=dylib;; *) EXT=so;; esac
LIB="$W/.lake/build/lib/lean"
{ echo '#!/usr/bin/env bash'; printf 'exec "%s"' "$(lake env which lean)"
  for g in $GEN; do printf ' --load-dynlib=%s/Heptagon_%s.%s' "$LIB" "$g" "$EXT"; done; echo ' "$@"'; } > leanw.sh
chmod +x leanw.sh
echo "== 2. search records =="
cp -Rp "$HERE/src/." . && rm -rf records && cp -Rp "$HERE/records" .
python3 - "$HERE/records.md5" <<'PY'
import hashlib, sys
bad = [p for h, p in (l.split() for l in open(sys.argv[1]) if l.strip())
       if hashlib.md5(open(p, 'rb').read()).hexdigest() != h]
sys.exit(f"records differ from records.md5: {bad}" if bad else 0)
PY
echo "records OK"
echo "== 3. stub modules =="
LP=$(lake env printenv LEAN_PATH)
LEAN_PATH="$LP" ./leanw.sh "$HERE/generators/WriteStubs.lean"
# the three generated isomorphism modules of the nested program f7G (imported by the root)
for g in N2 N1 Fin; do python3 "$HERE/generators/gen_nat.py" $g > FourColorGeometry/Shape/$g.lean; done
[ "${GEN_ONLY:-0}" = 1 ] && { echo "GEN_ONLY: stubs written, stopping before the build"; exit 0; }
echo "== 4. build =="
HEAVY="${HEAVY-KF$|F7E[0-9]+\.Tree$|F7E[0-9]+J$}" ROOT=${ROOT:-F7Family} FCG="$W" LEAN_PATH="$LP" LEAN="$W/leanw.sh" python3 "$HERE/generators/build_dag.py" "$JOBS"
echo "== 5. axioms =="
if [ "${ROOT:-F7Family}" = F7Family ]; then IMP=F7Family; THM=FourColor.F7Low.heptagon_family_f7G
else IMP=FourColorGeometry.F7Kempe.F7Join; THM=FourColor.not_embed_f7; fi
printf 'import %s\n#print axioms %s\n' "$IMP" "$THM" > Axioms.lean
OUT=$(LEAN_PATH="$LIB:$LP" ./leanw.sh Axioms.lean); echo "$OUT"
echo "$OUT" | grep -q "'$THM' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
  || { echo "AXIOM CHECK FAILED"; exit 1; }
echo "== 6. negative controls (each proves a mutated check returns false) =="
bad=0; n=0; LOG=$(mktemp)
for c in "$HERE"/controls/*.lean; do
  [ -f "$c" ] || continue
  case "$(basename "$c")" in F7E*) [ "${ROOT:-F7Family}" = F7Family ] || continue;; F7G*) [ "${ROOT:-F7Family}" = F7Family ] || continue;; esac; n=$((n+1))
  k=$(grep -c "= false := by decide" "$c" || true)
  [ "$k" -ge 1 ] || { echo "CONTROL HAS NO '= false' THEOREM (bad): $c"; bad=1; continue; }
  # (a) the mutated check is false: the file compiles, kernel-proved
  if LEAN_PATH="$LIB:$LP" ./leanw.sh "$c" >"$LOG" 2>&1 && ! grep -q "error" "$LOG"; then :
  else echo "CONTROL DID NOT COMPILE (bad): $c"; head -5 "$LOG"; bad=1; continue; fi
  # (b) the same claims stated as true must each FAIL, because decide evaluates them to false
  F="$W/ctl_true_$(basename "$c")"; sed 's/= false := by decide/= true := by decide/' "$c" > "$F"
  if LEAN_PATH="$LIB:$LP" ./leanw.sh "$F" >"$LOG" 2>&1; then echo "CONTROL PASSED WHEN CLAIMED TRUE (bad): $c"; bad=1
  elif [ "$(grep -c "proved that the proposition" "$LOG")" = "$k" ]; then echo "control failed as required ($k claims, decide -> false): $(basename "$c")"
  else echo "CONTROL FAILED FOR ANOTHER REASON (bad): $c"; head -5 "$LOG"; bad=1; fi
  rm -f "$F"
done
[ $n -ge 1 ] || { echo "no controls found"; exit 1; }
[ $bad = 0 ] || exit 1
echo "== 7. RSST cross-reference (optional; not imported by the proof) =="
LEAN_PATH="$LIB:$LP" ./leanw.sh FourColorGeometry/F7Low/RSST.lean >"$LOG" 2>&1 && ! grep -q "error" "$LOG" \
  || { echo "CROSS-REFERENCE FAILED: FourColorGeometry/F7Low/RSST.lean"; head -5 "$LOG"; exit 1; }
echo "cross-reference ok: f7Low5/6/7 programs = RSST 24, 27, 113; the F7 shape occurs in the 633 list exactly at RSST 24, 27, 113, 405"
echo "Heptagon OK: $THM LEAN-PROVEN, standard axioms, each control fails as required (its mutated checks evaluate to false)."
# axcheck IMPORT THM: print the axioms of THM; stop unless they are among propext, Classical.choice, Quot.sound
axcheck() {
  printf 'import %s\n#print axioms %s\n' "$1" "$2" > AxShape.lean
  local out; out=$(LEAN_PATH="$LIB:$LP" ./leanw.sh AxShape.lean 2>&1); echo "$out"
  echo "$out" | grep -qE "^'$2' (depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]|does not depend on any axioms)$" \
    || { echo "AXIOM CHECK FAILED: $2"; exit 1; }
}
echo "== 8. shape at every hub size (F7Low/ShapeA, B, N, At; not imported by the proof) =="
for f in Shape/Link F7Low/ShapeA F7Low/ShapeB F7Low/ShapeN F7Low/ShapeAt; do
  LEAN_PATH="$LIB:$LP" ./leanw.sh -o "$LIB/FourColorGeometry/$f.olean" FourColorGeometry/$f.lean >"$LOG" 2>&1 \
    && ! grep -q -e "error" -e "sorry" "$LOG" || { echo "FAILED: FourColorGeometry/$f.lean"; head -5 "$LOG"; exit 1; }
  grep "depends on axioms" "$LOG" || true
done
axcheck FourColorGeometry.F7Low.ShapeAt FourColor.F7Low.f7At_shape_allN
echo "shape ok: f7At_shape_allN (every n >= 5) and controls ctl_run, ctl_hep, ctl_chord"
echo "== 9. nested program f7G: one program for every hub n >= 5 (same map as f7Prog (n - 8) for n >= 8; own certificates at hubs 5-7) =="
for f in Shape/StepIso Shape/IsoEmbed Shape/RingIso Shape/StepTrace Shape/FarYY Shape/StepH Shape/MkSteps \
    Shape/N2 Shape/N1 Shape/Fin F7Low/Nested F7Low/G5 F7Low/G6 F7Low/G7 F7Low/NestedIso F7Low/NestedLow; do
  LEAN_PATH="$LIB:$LP" ./leanw.sh -o "$LIB/FourColorGeometry/$f.olean" FourColorGeometry/$f.lean >"$LOG" 2>&1 \
    && ! grep -q -e "error" -e "sorry" "$LOG" || { echo "FAILED: FourColorGeometry/$f.lean"; head -5 "$LOG"; exit 1; }
  grep "depends on axioms" "$LOG" || true
done
printf 'import FourColorGeometry.F7Low.NestedLow\n#print axioms FourColor.F7Low.heptagon_nested_all\n' > AxiomsG.lean
OUT=$(LEAN_PATH="$LIB:$LP" ./leanw.sh AxiomsG.lean); echo "$OUT"
echo "$OUT" | grep -q "'FourColor.F7Low.heptagon_nested_all' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
  || { echo "AXIOM CHECK FAILED (f7G)"; exit 1; }
axcheck FourColorGeometry.F7Low.Nested FourColor.F7Low.f7G_shape
for f in Shape/LinkIso F7Low/F7GShapeN; do
  LEAN_PATH="$LIB:$LP" ./leanw.sh -o "$LIB/FourColorGeometry/$f.olean" FourColorGeometry/$f.lean >"$LOG" 2>&1 \
    && ! grep -q -e "error" -e "sorry" "$LOG" || { echo "FAILED: FourColorGeometry/$f.lean"; head -5 "$LOG"; exit 1; }
done
axcheck FourColorGeometry.F7Low.F7GShapeN FourColor.F7Low.f7G_shape_allN
axcheck FourColorGeometry.F7Low.F7GShapeN FourColor.F7Low.ctl_f7G_hep
echo "nested ok: f7G_iso (every n >= 8), f7G_low (hubs 5-7, own certificates), heptagon_nested_all (every n >= 5, given the even step); f7G_shape_allN (every n >= 5; control ctl_f7G_hep); f7G_shape (hubs 5..20); control ctl_f7G (F7GCtlCtr runs in step 6)"
