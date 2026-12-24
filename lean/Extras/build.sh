#!/usr/bin/env bash
# Theorems on minimal counterexamples and reducible configurations, and Thomassen's theorem.
# Usage: bash build.sh [WORKDIR]     (default WORKDIR = ./_build next to this script)
#        ONLY="Wheels Heesch" bash build.sh       builds only these parts (separated by spaces)
# Needs: elan (or lake v4.34.1 on PATH), network for the pinned Mathlib cache, and the folders ../Proofs/4CT_20261222 (our library
#        about maps) and ../Families (its folders Fam and Search).
# Steps: 1) copy the sources to WORKDIR and get the Mathlib cache
#        2) lake build: the searches run in compiled Lean, the kernel checks what they find
#        3) print the axioms of the theorems (must be propext, Classical.choice, Quot.sound only)
#        4) compile Tests/Wrong.lean, where every check must fail with its expected error
# ONLY leaves out steps 3 and 4, and SKIP_TESTS=1 step 4.
set -euo pipefail
# Find lake: elan's installer puts it in ~/.elan/bin, which only new shells have on PATH.
command -v lake >/dev/null 2>&1 || PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
command -v lake >/dev/null 2>&1 || { echo "lake not found. Install elan (the Lean installer), then run this script again:"
  echo "  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none"
  echo "  source ~/.elan/env"; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
W=${1:-$HERE/_build}
mkdir -p "$W"; W=$(cd "$W" && pwd)
[ "$W" -ef "$HERE" ] && { echo "WORKDIR must not be the source folder"; exit 1; }
base=Proofs/4CT_20261222
mkdir -p "$W/$base" "$W/Families" "$W/Extras"
copy() { # FROM TO NAMES: replace these files and folders of TO
  local from=$1 to=$2 f; shift 2
  for f in "$@"; do rm -rf "${to:?}/$f"; cp -Rp "$from/$f" "$to/"; done; }
copy "$HERE/../$base" "$W/$base" FCT Plan Tool FCT.lean Plan.lean Tool.lean lakefile.toml lake-manifest.json lean-toolchain
copy "$HERE/../Families" "$W/Families" Fam Search Search.lean lakefile.toml lake-manifest.json lean-toolchain
parts=(Lemmas FanCStar Wheels FranklinWheel WinnMayer Heesch Thomassen)
libs=(); for f in "${parts[@]}"; do libs+=("$f" "$f.lean"); done
copy "$HERE" "$W/Extras" Traces Gen Gen.lean Around "${libs[@]}" Tests lakefile.toml lake-manifest.json lean-toolchain
cd "$W/Extras"
lake exe cache get
if [ -n "${ONLY:-}" ]; then
  read -ra some <<<"$ONLY"; lake build "${some[@]}"
  echo "OK: ${some[*]} built (axioms and tests skipped)"; exit 0; fi
lake build
want=$(grep -c '^#print axioms' Tests/Axioms.lean)
out=$(lake env lean Tests/Axioms.lean)
echo "$out"
good=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" <<<"$out" || true)
[ "$good" = "$want" ] || { echo "FAIL: expected $want theorems with the three standard axioms"; exit 1; }
[ "${SKIP_TESTS:-0}" = 1 ] && { echo "OK: LEAN-PROVEN, standard axioms (tests skipped)"; exit 0; }
# Every check of Tests/Wrong.lean has to give an error, and the expected one.
if o=$(lake env lean Tests/Wrong.lean 2>&1); then echo "FAIL: Tests/Wrong.lean compiled"; exit 1; fi
got=(); while IFS= read -r e; do got+=("$e"); done < <(grep ': error' <<<"$o")
no="proved that the proposition|did not evaluate to 'true'|its evaluated the proposition|is false"
expected=("$no" "$no" "$no" "$no" "$no" "$no" "$no" "$no" "$no" "$no" "$no" "$no" "$no" "$no"
  "a face of size 6 is left" "a face of size 7 is left" "a face of size 5 is left" "a face of size 7 is left" "unsolved goals" "$no" "$no" "$no")
[ "${#got[@]}" = "${#expected[@]}" ] || { echo "FAIL: Tests/Wrong.lean gave ${#got[@]} errors, expected ${#expected[@]}:"; printf '%.200s\n' "${got[@]}"; exit 1; }
for i in "${!got[@]}"; do
  grep -qE "${expected[$i]}" <<<"${got[$i]}" || { echo "FAIL: Tests/Wrong.lean, error $((i+1)) is not the expected one: ${got[$i]}"; exit 1; }
done
grep -qF "42 + 2 * 1 = 21 + 14 + 7" <<<"$o" || { echo "FAIL: Tests/Wrong.lean: the count for the torus is not where the proof stops"; exit 1; }
echo "ok: all ${#expected[@]} checks of Tests/Wrong.lean fail as they should"
echo "OK: all theorems LEAN-PROVEN, standard axioms; every control fails as it should"
