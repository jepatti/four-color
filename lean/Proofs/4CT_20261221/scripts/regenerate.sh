#!/usr/bin/env bash
# regenerate.sh <FCT600|FCT542|Native542> [workdir]   (STAGE = all | tree | gen | verify | build | check)
# Rebuilds one proof from: the Lean port snapshot (../../../upstream/lean-port), the hand-written files in src/,
# and the generated files written by generators/ from <proof>/inputs/. Every generated file is checked
# against <proof>/generated.md5 before the build; any mismatch stops the run.
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
P=${1:?proof}; HERE=$(cd "$(dirname "$0")/.." && pwd); W=${2:-$HERE/_build/$P}
PORT=${PORT:-$HERE/../../../upstream/lean-port}; D=$HERE/$P; G=$HERE/generators
IN=$D/inputs; [ -d "$IN" ] || IN=$HERE/FCT542/inputs   # Native542/static reads FCT542's inputs
[ -d "$D" ] || { echo "unknown proof $P"; exit 2; }
stage=${STAGE:-all}
# 1. tree = port files this proof keeps + our hand-written files
if [ "$stage" = all ] || [ "$stage" = tree ]; then
  mkdir -p "$W"   # no rm: keeps generated files and their stamp so reruns skip generation
  cp "$HERE"/lean-toolchain "$HERE"/lakefile.toml "$HERE"/lake-manifest.json "$W"/
  (cd "$PORT" && cp -R scripts tools "$W"/ && while read -r f; do mkdir -p "$W/$(dirname "$f")"; cp "$f" "$W/$f"; done < "$D/port_files.txt")
  (cd "$HERE/src" && while read -r f; do mkdir -p "$W/$(dirname "$f")"; cp "$f" "$W/$f"; done < "$D/hand_files.txt")
fi
# 2. generated files (certificates, presentation checks, rule tables, hub checks)
if [ "$stage" = all ] || [ "$stage" = gen ]; then
  if [ -f "$D/generate.sh" ]; then bash "$D/generate.sh" "$W" "$G" "$IN"
  else echo "no generate.sh for $P"; exit 3; fi
fi
# 3. md5 check of every generated file, then build + axioms
verify() { (cd "$W" && python3 -c 'import hashlib,sys
bad=[f for h,f in (l.split(None,1) for l in open(sys.argv[1]) if l.strip()) if hashlib.md5(open(f.strip(),"rb").read()).hexdigest()!=h]
[print("MISMATCH",f.strip()) for f in bad]; sys.exit(1 if bad else 0)' "$D/generated.md5") && echo "generated files: all $(wc -l < "$D/generated.md5") match"; }
if [ "$stage" = verify ]; then verify; exit; fi
if [ "$stage" = all ] || [ "$stage" = build ]; then
  verify
  (cd "$W" && lake exe cache get && BUILD_ROOTS="$(cat "$D/root.txt")" python3 "$HERE/scripts/bprn.py" ${JOBS:+--jobs $JOBS} ${MEM:+--memory $MEM})
fi
# 4. checks: every `#print axioms` line must be exactly the three standard axioms, the kept-list length must match,
#    and every negative control listed in <proof>/controls.txt must compile with no error and no sorry
if [ "$stage" = all ] || [ "$stage" = build ] || [ "$stage" = check ]; then
  A="$HERE/Checks/Axioms_$P.lean"
  OUT=$(cd "$W" && lake env lean "$A" 2>&1); echo "$OUT"
  want=$(grep -c '^#print axioms' "$A")
  good=$(echo "$OUT" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" || true)
  [ "$good" = "$want" ] && ! echo "$OUT" | grep -q 'sorryAx\|error' || { echo "AXIOM CHECK FAILED ($good of $want standard)"; exit 1; }
  n=$(sed -n 's/.*-- expected: \([0-9][0-9]*\)$/\1/p' "$A")
  [ -z "$n" ] || echo "$OUT" | grep -qx "$n" || { echo "KEPT-LIST LENGTH CHECK FAILED (expected $n)"; exit 1; }
  echo "axioms: all $want standard; kept list ${n:-n/a}"
  if [ -f "$D/controls.txt" ]; then
    while read -r c; do
      [ -n "$c" ] || continue
      if COUT=$(cd "$W" && lake env lean "$HERE/$c" 2>&1) && ! echo "$COUT" | grep -q 'error\|sorry'; then
        echo "control ok: $c"
      else echo "$COUT" | tail -20; echo "CONTROL FAILED: $c"; exit 1; fi
    done < "$D/controls.txt"
  fi
fi
