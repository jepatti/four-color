#!/usr/bin/env bash
# Hexagon tail (H6: one program h6U n for every hub; RSST 8, 38, 344, 583 are its members at n = 6..9), every hub degree n >= 6: Lean-only build from a small
# search record. No Python or C in the proof, no generated files in git.
# Usage: bash build.sh [JOBS] [WORKDIR]   (JOBS default 3: allow ~7 GB RAM per job; WORKDIR default ./_build)
# Needs: elan (or lean/lake v4.34.0-rc2 on PATH), git, python3 (scheduler and md5 check only), network for the Mathlib
# cache. Rerunning resumes: finished modules are kept.
# Steps: 1) lake project in WORKDIR requiring Mathlib (pinned) and the port snapshot in upstream/lean-port (corun1024/4ct @ 3db71e0), plus the
#           generator libraries (generators/Gen*.lean, compiled to native code: precompileModules)
#        2) check the search record against records.md5 (lake does not track files read during elaboration).
#           Record = which class wins at which level with which split (records/h6_<parity>.txt); it is only a hint:
#           every certificate is found again by the Kempe solver (generators/GenKempe.lean) and checked by the kernel
#        3) write the small stub modules (generators/WriteStubs.lean); each stub calls a generator command that
#           rebuilds its data while Lean elaborates it, and the kernel checks the result
#        4) build every module of FourColorGeometry.H6.H6AllN (module DAG, JOBS at once, resumable)
#        5) print axioms (must be propext, Classical.choice, Quot.sound only)
#        6) compile every controls/*.lean: each proves that a mutated check returns false, and the same
#           claims stated as true must each fail (decide evaluates them to false)
#        7) compile the optional RSST cross-reference H6/RSST.lean (not imported by the proof)
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
JOBS=${1:-3}
W=${2:-$HERE/_build}
PORT=$(cd "$HERE/../../../upstream/lean-port" && pwd)   # the port snapshot in this repository (corun1024/4ct @ 3db71e0)
MATHLIB_REV=141f6b6455959bfeb0b2a6b04118031191d62683
mkdir -p "$W"; cd "$W"
rm -rf port && mkdir port && (cd "$PORT" && tar cf - --exclude .lake .) | (cd port && tar xf -)
echo "leanprover/lean4:v4.34.0-rc2" > lean-toolchain
cat > lakefile.toml <<TOML
name = "HexTail"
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
roots = ["GenFan", "GenFan3", "GenRounds", "GenG0H6", "GenH6"]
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
GEN="GenCore GenFiles GenKempe GenFan GenRounds GenFan3 GenG0H6 GenH6 GenBulk GenBulkCmd"
for g in $GEN; do lake build "+$g" "+$g:dynlib"; done
case "$(uname)" in Darwin) EXT=dylib;; *) EXT=so;; esac
LIB="$W/.lake/build/lib/lean"
{ echo '#!/usr/bin/env bash'; printf 'exec "%s"' "$(lake env which lean)"
  for g in $GEN; do printf ' --load-dynlib=%s/HexTail_%s.%s' "$LIB" "$g" "$EXT"; done; echo ' "$@"'; } > leanw.sh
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
echo "== 4. build =="
HEAVY="${HEAVY-KF$}" ROOT=FourColorGeometry.H6.H6AllN FCG="$W" LEAN_PATH="$LP" LEAN="$W/leanw.sh" python3 "$HERE/generators/build_dag.py" "$JOBS"
echo "== 5. axioms =="
printf 'import FourColorGeometry.H6.H6AllN\n#print axioms FourColor.not_embed_h6_from6\n' > Axioms.lean
OUT=$(LEAN_PATH="$LIB:$LP" ./leanw.sh Axioms.lean); echo "$OUT"
echo "$OUT" | grep -q "'FourColor.not_embed_h6_from6' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
  || { echo "AXIOM CHECK FAILED"; exit 1; }
echo "== 6. negative controls (each proves a mutated check returns false) =="
bad=0; n=0; LOG=$(mktemp)
for c in "$HERE"/controls/*.lean; do
  [ -f "$c" ] || continue; n=$((n+1))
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
LEAN_PATH="$LIB:$LP" ./leanw.sh FourColorGeometry/H6/RSST.lean >"$LOG" 2>&1 && ! grep -q "error" "$LOG" \
  || { echo "CROSS-REFERENCE FAILED: FourColorGeometry/H6/RSST.lean"; head -5 "$LOG"; exit 1; }
echo "cross-reference ok: the hexagon-tail shape occurs in the 633 list exactly at RSST 8, 38, 344, 583"
echo "HexTail OK: not_embed_h6_from6 LEAN-PROVEN, standard axioms, each control fails as required (its mutated checks evaluate to false)."
# axcheck IMPORT THM: print the axioms of THM; stop unless they are among propext, Classical.choice, Quot.sound
axcheck() {
  printf 'import %s\n#print axioms %s\n' "$1" "$2" > AxShape.lean
  local out; out=$(LEAN_PATH="$LIB:$LP" ./leanw.sh AxShape.lean 2>&1); echo "$out"
  echo "$out" | grep -qE "^'$2' (depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]|does not depend on any axioms)$" \
    || { echo "AXIOM CHECK FAILED: $2"; exit 1; }
}
echo "== 8. shape at every hub size (H6/H6ShapeA, B, N; not imported by the proof) =="
for f in Shape/Link H6/H6ShapeA H6/H6ShapeB H6/H6ShapeN; do
  LEAN_PATH="$LIB:$LP" ./leanw.sh -o "$LIB/FourColorGeometry/$f.olean" FourColorGeometry/$f.lean >"$LOG" 2>&1 \
    && ! grep -q -e "error" -e "sorry" "$LOG" || { echo "FAILED: FourColorGeometry/$f.lean"; head -5 "$LOG"; exit 1; }
  grep "depends on axioms" "$LOG" || true
done
axcheck FourColorGeometry.H6.H6ShapeN FourColor.H6ShapeN.h6_shape_allN
echo "shape ok: h6_shape_allN (every n >= 6) and controls ctl_run, ctl_hex, ctl_chord"
