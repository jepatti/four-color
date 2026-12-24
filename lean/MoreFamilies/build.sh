#!/usr/bin/env bash
# Thirteen more families of reducible configurations, for every size of the hub.
# Usage: bash build.sh [WORKDIR]     (default WORKDIR = ./_build next to this script)
#        ONLY="HexFan" bash build.sh       builds one family (or several, separated by spaces)
# Needs: elan (or lake v4.34.1 on PATH), network for the pinned Mathlib cache, and the folders ../Proofs/4CT_20261222
#        (the library about maps) and ../Families (the theory of families).
# Steps: 1) copy the sources to WORKDIR and get the Mathlib cache
#        2) lake build: the searches run in compiled Lean, the kernel checks what they find
#        3) print the axioms of the theorems (must be propext, Classical.choice, Quot.sound only)
#        4) compile Tests/Right.lean, which must pass, and Tests/Wrong.lean, where every check must fail with its expected error
# SKIP_TESTS=1 leaves out step 4, and so does ONLY.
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
mkdir -p "$W/$base" "$W/Families" "$W/MoreFamilies"
copy() { # FROM TO NAMES: replace these files and folders of TO
  local from=$1 to=$2 f; shift 2
  for f in "$@"; do rm -rf "${to:?}/$f"; cp -Rp "$from/$f" "$to/"; done; }
copy "$HERE/../$base" "$W/$base" FCT Plan Tool FCT.lean Plan.lean Tool.lean lakefile.toml lake-manifest.json lean-toolchain
copy "$HERE/../Families" "$W/Families" Fam Search Search.lean lakefile.toml lake-manifest.json lean-toolchain
families=(HexFan F7 F12 F19 F21 F25 F51 F53 F98 F119 F324 F326 F327)
libs=(); for f in "${families[@]}"; do libs+=("$f" "$f.lean"); done
copy "$HERE" "$W/MoreFamilies" More MoreSearch.lean RankSearch.lean "${libs[@]}" Tests lakefile.toml lake-manifest.json lean-toolchain
cd "$W/MoreFamilies"
lake exe cache get
if [ -n "${ONLY:-}" ]; then read -ra some <<<"$ONLY"; else some=("${families[@]}"); fi
lake build "${some[@]}"
want=$((2 * ${#some[@]}))
{ for f in "${some[@]}"; do echo "import $f"; done
  for f in "${some[@]}"; do echo "#print axioms $f.reducible"; echo "#print axioms $f.shape"; done; } > Axioms.lean
out=$(lake env lean Axioms.lean)
echo "$out"
good=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" <<<"$out" || true)
[ "$good" = "$want" ] || { echo "FAIL: expected $want theorems with the three standard axioms"; exit 1; }
if [ "${SKIP_TESTS:-0}" = 1 ] || [ -n "${ONLY:-}" ]; then echo "OK: ${some[*]} LEAN-PROVEN, standard axioms (tests skipped)"; exit 0; fi
lake lean Tests/Right.lean || { echo "FAIL: Tests/Right.lean"; exit 1; }
echo "ok: Tests/Right.lean passes"
# Every check of Tests/Wrong.lean has to give an error, and the expected one.
if o=$(lake lean Tests/Wrong.lean 2>&1); then echo "FAIL: Tests/Wrong.lean compiled"; exit 1; fi
got=(); while IFS= read -r e; do got+=("$e"); done < <(grep ': error' <<<"$o")
no="proved that the proposition|did not evaluate to 'true'|its evaluated the proposition|is false"
expected=("$no" "$no" "$no" "$no" "$no" "not legal" "need not have the color of the hub" "no contraction found")
[ "${#got[@]}" = "${#expected[@]}" ] || { echo "FAIL: Tests/Wrong.lean gave ${#got[@]} errors, expected ${#expected[@]}:"; printf '%.200s\n' "${got[@]}"; exit 1; }
for i in "${!got[@]}"; do
  grep -qE "${expected[$i]}" <<<"${got[$i]}" || { echo "FAIL: Tests/Wrong.lean, error $((i+1)) is not the expected one: ${got[$i]}"; exit 1; }
done
echo "ok: all ${#expected[@]} checks of Tests/Wrong.lean fail as they should"
echo "OK: all ${#families[@]} families LEAN-PROVEN, standard axioms; every control fails as it should"
