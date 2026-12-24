#!/usr/bin/env bash
# Hubs whose neighbors are pentagons and hexagons: the theorems of this folder.
# Usage: bash build.sh [WORKDIR]     (default WORKDIR = ./_build next to this script)
# Needs: elan (or lake v4.34.1 on PATH), network for the pinned Mathlib cache, and the folders ../Extras, ../Families and
#        ../Proofs/4CT_20261222, whose libraries about wheels, colors and maps the proofs use.
# Steps: 1) copy the sources to WORKDIR and get the Mathlib cache
#        2) lake build: the searches run in compiled Lean, the kernel checks what they find
#        3) print the axioms of the theorems (must be propext, Classical.choice, Quot.sound only)
#        4) compile Tests/Wrong.lean, where every check must fail with its expected error
# SKIP_TESTS=1 leaves out step 4. JOBS=2 builds only two files at once (one of them needs 6 GB of memory).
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
mkdir -p "$W/$base" "$W/Families" "$W/Extras" "$W/Bernhart"
copy() { # FROM TO NAMES: replace these files and folders of TO
  local from=$1 to=$2 f; shift 2
  for f in "$@"; do rm -rf "${to:?}/$f"; cp -Rp "$from/$f" "$to/"; done; }
conf=(lakefile.toml lake-manifest.json lean-toolchain)
copy "$HERE/../$base" "$W/$base" FCT Plan Tool FCT.lean Plan.lean Tool.lean "${conf[@]}"
copy "$HERE/../Families" "$W/Families" Fam Search Search.lean "${conf[@]}"
copy "$HERE/../Extras" "$W/Extras" Gen Gen.lean Traces Wheels "${conf[@]}"
copy "$HERE" "$W/Bernhart" Bernhart Bernhart.lean KempeSearch KempeSearch.lean Tests "${conf[@]}"
cd "$W/Bernhart"
lake exe cache get
[ -z "${JOBS:-}" ] || export LEAN_NUM_THREADS=$JOBS
lake build
theorems=$(grep -c '^#print axioms' Tests/Axioms.lean)
out=$(lake env lean Tests/Axioms.lean)
echo "$out"
good=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" <<<"$out" || true)
[ "$good" = "$theorems" ] || { echo "FAIL: expected $theorems theorems with the three standard axioms"; exit 1; }
if [ "${SKIP_TESTS:-0}" = 1 ]; then echo "OK: $good theorems LEAN-PROVEN, standard axioms (tests skipped)"; exit 0; fi
# Every check of Tests/Wrong.lean has to give an error, and the expected one.
if o=$(lake env lean Tests/Wrong.lean 2>&1); then echo "FAIL: Tests/Wrong.lean compiled"; exit 1; fi
# A spoiled table can break several facts of one check; its first error counts.
got=(); while IFS= read -r e; do got+=("$e"); done < <(grep ': error' <<<"$o" | awk -F: '!seen[$2]++')
false="Tactic .decide. proved that the proposition"
expected=("mismatch, .Bernhart.w1.ha" "mismatch, .Bernhart.w2.ha" "mismatch, .Bernhart.w3.hg" "$false" "class 1: no certificate"
  "$false" "$false" "$false" "$false" "$false" "$false" "$false" "$false" "$false")
[ "${#got[@]}" = "${#expected[@]}" ] || { echo "FAIL: Tests/Wrong.lean gave ${#got[@]} errors, expected ${#expected[@]}:"; printf '%.200s\n' "${got[@]}"; exit 1; }
for i in "${!got[@]}"; do
  grep -qE "${expected[$i]}" <<<"${got[$i]}" || { echo "FAIL: Tests/Wrong.lean, error $((i+1)) is not the expected one: ${got[$i]}"; exit 1; }
done
echo "ok: all ${#expected[@]} checks of Tests/Wrong.lean fail as they should"
echo "OK: $good theorems LEAN-PROVEN, standard axioms; every control fails as it should"
