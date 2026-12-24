#!/usr/bin/env bash
# The four proofs of the four color theorem in this folder: from 633, 600 and 542 configurations, the last
# with the share rule in two forms (static and native).
# Usage: bash build.sh [WORKDIR]     (default WORKDIR = ./_build next to this script)
# Needs: elan (or lean/lake v4.34.1 on PATH), network for the pinned Mathlib cache.
# Steps: 1) copy the sources to WORKDIR and get the Mathlib cache
#        2) lake build: the searches run in compiled Lean, the kernel checks what they find
#        3) print the axioms of all twelve theorems (must be propext, Classical.choice, Quot.sound only)
#        4) compile Tests/Contraction.lean, which must pass, and Tests/WrongLists.lean and
#           Tests/WrongShare.lean, where every command must fail with its expected error
# SKIP_TESTS=1 leaves out step 4.
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
W=${1:-$HERE/_build}
mkdir -p "$W"; cd "$W"
[ "$PWD" -ef "$HERE" ] && { echo "WORKDIR must not be the source folder"; exit 1; }
rm -rf FCT Plan RP Tests Tool
for f in FCT Plan RP Tests Tool FCT.lean Plan.lean Tool.lean Layout.lean lakefile.toml lake-manifest.json lean-toolchain; do cp -Rp "$HERE/$f" .; done
lake exe cache get
lake build
out=$(lake env lean Tests/Axioms.lean)
echo "$out"
good=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" <<<"$out" || true)
bad=$(grep "depends on axioms" <<<"$out" | grep -vc "\[propext, Classical.choice, Quot.sound\]" || true)
[ "$good" = 12 ] && [ "$bad" = 0 ] || { echo "FAIL: expected twelve theorems with the three standard axioms"; exit 1; }
if [ "${SKIP_TESTS:-0}" = 1 ]; then echo "OK: all four proofs LEAN-PROVEN, standard axioms (tests skipped)"; exit 0; fi
lake env lean Tests/Contraction.lean || { echo "FAIL: Tests/Contraction.lean"; exit 1; }
echo "ok: Tests/Contraction.lean passes"
# Every command of a must-fail file has to give an error, and the expected one.
fails() { # NAME, then the expected text of each error in order
  local f=$1 o i=0 e; shift
  if o=$(lake env lean "Tests/$f.lean" 2>&1); then echo "FAIL: Tests/$f.lean compiled"; exit 1; fi
  local got=(); while IFS= read -r e; do got+=("$e"); done < <(grep ': error' <<<"$o")
  [ "${#got[@]}" = $# ] || { echo "FAIL: Tests/$f.lean gave ${#got[@]} errors, expected $#:"; printf '%.200s\n' "${got[@]}"; exit 1; }
  for e in "$@"; do
    case "${got[$i]}" in *"$e"*) ;; *) echo "FAIL: Tests/$f.lean, error $((i+1)) is not the expected one: ${got[$i]}"; exit 1;; esac
    i=$((i+1)); done
  echo "ok: all $# commands of Tests/$f.lean fail as they should"
}
fails WrongLists "too much charge" "too much charge" "too much charge" "too much charge"
fails WrongShare "too much charge" "too much charge" "too much charge" "may be sent too much"
echo "OK: all four proofs LEAN-PROVEN, standard axioms; every control fails as it should"
