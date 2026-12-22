#!/usr/bin/env bash
# Fan2 (n-2 fan, every hub degree n >= 6): Lean-only build. No generated files, no Python or C.
# Usage: bash build.sh [JOBS] [WORKDIR]   (same interface as the other families; default WORKDIR = ./_build next to this
#        script. JOBS is accepted and ignored: this build is plain `lake build`, which schedules its own jobs.)
# Needs: elan (or lean/lake v4.34.0-rc2 on PATH), git, network for the Mathlib cache.
# Steps: 1) lake project in WORKDIR requiring Mathlib (pinned) and the port snapshot in upstream/lean-port (corun1024/4ct @ 3db71e0)
#        2) copy src/ (hand-written Lean) in, build the root theorem
#        3) print axioms (must be propext, Classical.choice, Quot.sound only)
#        4) compile every controls/*.lean: each MUST fail; the script exits non-zero if one passes.
#        5) build the all-n shape lemma Fan/FanShapeN.lean, then the optional RSST cross-reference Fan/RSST.lean
#           (neither is imported by the proof).
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
case "${1:-}" in ""|*[!0-9]*) ;; *) shift;; esac   # optional JOBS (ignored)
W=${1:-$HERE/_build}
PORT=$(cd "$HERE/../../../upstream/lean-port" && pwd)   # the port snapshot in this repository (corun1024/4ct @ 3db71e0)
MATHLIB_REV=141f6b6455959bfeb0b2a6b04118031191d62683
mkdir -p "$W"; cd "$W"
rm -rf port && mkdir port && (cd "$PORT" && tar cf - --exclude .lake .) | (cd port && tar xf -)
echo "leanprover/lean4:v4.34.0-rc2" > lean-toolchain
cat > lakefile.toml <<TOML
name = "Fan2"
defaultTargets = ["Fan2"]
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
name = "Fan2"
globs = ["FourColorGeometry.+", "Lean632.+"]
TOML
rm -rf FourColorGeometry Lean632 && cp -r "$HERE/src/." .
lake exe cache get
ROOTS="FourColorGeometry.Flip.FanEvenAllN"
lake build $ROOTS
cat > Axioms.lean <<'L'
import FourColorGeometry.Flip.FanEvenAllN
#print axioms FourColor.not_embed_fan_n2
L
OUT=$(lake env lean Axioms.lean); echo "$OUT"
echo "$OUT" | grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || { echo "AXIOM CHECK FAILED"; exit 1; }
echo "== negative controls (each must fail) =="
# A control counts only if it fails because decide evaluated its claim to false (not, say, a broken import).
bad=0; n=0; LOG=$(mktemp)
for c in "$HERE"/controls/*.lean; do
  [ -f "$c" ] || continue; n=$((n+1))
  if lake env lean "$c" >"$LOG" 2>&1; then echo "CONTROL PASSED (bad): $c"; bad=1
  elif grep -q "proved that the proposition" "$LOG" && grep -q "^is false" "$LOG"; then echo "control failed as required (decide -> false): $(basename "$c")"
  else echo "CONTROL FAILED FOR ANOTHER REASON (bad): $c"; head -5 "$LOG"; bad=1; fi
done
[ $n -ge 1 ] || { echo "no controls found"; exit 1; }
[ $bad = 0 ] || exit 1
# axcheck IMPORT THM: print the axioms of THM; stop unless they are among propext, Classical.choice, Quot.sound
axcheck() {
  printf 'import %s\n#print axioms %s\n' "$1" "$2" > AxShape.lean
  local out; out=$(lake env lean AxShape.lean 2>&1); echo "$out"
  echo "$out" | grep -qE "^'$2' (depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]|does not depend on any axioms)$" \
    || { echo "AXIOM CHECK FAILED: $2"; exit 1; }
}
echo "== Shape at every hub size (Fan/FanShapeN.lean) =="
lake build FourColorGeometry.Fan.FanShapeN >"$LOG" 2>&1 && ! grep -q "error:" "$LOG" && ! grep -q "sorry" "$LOG" \
  || { echo "SHAPE (ALL n) FAILED: FourColorGeometry/Fan/FanShapeN.lean"; head -5 "$LOG"; exit 1; }
axcheck FourColorGeometry.Fan.FanShapeN FourColor.FanShapeN.fan_shape_allN
echo "shape ok: fan_shape_allN (every n >= 6) and its controls ctl_run, ctl_deg, ctl_chord"
echo "== RSST cross-reference (optional; not imported by the proof) =="
lake build FourColorGeometry.Fan.RSST >"$LOG" 2>&1 && ! grep -q "error:" "$LOG" \
  || { echo "CROSS-REFERENCE FAILED: FourColorGeometry/Fan/RSST.lean"; head -5 "$LOG"; exit 1; }
echo "cross-reference ok: the n-2 fan shape occurs in the 633 list only at RSST 1 (hub 5)"
echo "Fan2 OK: not_embed_fan_n2 LEAN-PROVEN, standard axioms, all controls fail."
