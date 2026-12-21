#!/usr/bin/env bash
# gen_lp.sh W [1014 553 465]   (optional step, after the tree is built far enough to import the pieces' bulk modules)
# Recomputes the block-count weights PieceW<N>.lean: WriteLP.lean (generators/lpgen) writes the piece's linear
# program from the checker's own orbit and class predicates, and hs_weights.py solves it with HiGHS, checks the
# integer weights exactly and writes the file (needs Python 3 with numpy and scipy).
# The new file goes to W/FourColor/Count/PieceW<N>.lean and is compared with the shipped copy in src/.
# Untrusted either way: the kernel checks every weight when the piece modules are built.
set -euo pipefail
W=${1:?workdir}; shift; PIECES=${*:-1014 553 465}
HERE=$(cd "$(dirname "$0")/.." && pwd); G=$HERE/generators/lpgen
TMP=${LP_DIR:-$W/_lp}; mkdir -p "$TMP"
(cd "$W" && BUILD_ROOTS="FourColor.Count.Piece1014B FourColor.Count.Piece553B FourColor.Count.Piece465B" \
  python3 "$HERE/scripts/bprn.py" ${JOBS:+--jobs $JOBS} ${MEM:+--memory $MEM})
for N in $PIECES; do
  case $N in 1014) R=10;; 553) R=11;; 465) R=12;; *) echo "unknown piece $N"; exit 2;; esac
  (cd "$W" && lake env lean --run "$G/WriteLP.lean" "$N" "$TMP/lp$N.txt")
  python3 "$G/hs_weights.py" "$TMP/lp$N.txt" "$R" "Piece$N" "$TMP/PieceW$N.lean"
  cp "$TMP/PieceW$N.lean" "$W/FourColor/Count/PieceW$N.lean"
  if cmp -s "$TMP/PieceW$N.lean" "$HERE/src/FourColor/Count/PieceW$N.lean"; then echo "PieceW$N.lean: identical to the shipped file"
  else echo "PieceW$N.lean: differs from the shipped file (still checked by the kernel)"; fi
done
