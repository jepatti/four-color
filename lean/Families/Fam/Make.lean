module

public import Fam.StripSparse

@[expose] public section

/-!
# Building a piece from its triangles

Nothing here is trusted: the tables made here are checked by `Piece.ok` and `Piece.okX`.
-/

namespace Fam

/-- one move that closes the end piece, given the faces round what is still open: `R k` turns the list by `k` places, `Y` adds the
triangle of the first three faces and drops the second, `H` puts a new inner face behind the second face and drops that -/
inductive Move
  | R (k : ℕ)
  | Y
  | H

abbrev Tri := ℕ × ℕ × ℕ

/-- the triangles that a list of moves adds; `c` is the next new inner face -/
def Move.tris : List Move → List ℕ → ℕ → List Tri
  | [], _, _ => []
  | .R k :: ms, r, c => let n := r.length - k % r.length; tris ms (r.drop n ++ r.take n) c
  | .Y :: ms, b0 :: b1 :: b2 :: r, c => (b0, b1, b2) :: tris ms (b0 :: b2 :: r) c
  | .H :: ms, b0 :: b1 :: r, c => (b0, b1, c) :: (b1, r.headD b0, c) :: tris ms (b0 :: c :: r) (c + 1)
  | _, _, _ => []

/-- the triangles of the whole piece: those round `p n` and the `e` pentagons that go on after it, those round the hub and `p 0`, then the moves -/
def pieceTris (l e : ℕ) (ms : List Move) : List Tri :=
  let q := fun i => if i = 0 then l + 6 else l + 10 + i
  ((List.range e).flatMap fun i => [(q i, i + 1, q (i + 1)), (l + 9, q i, q (i + 1)), (q (i + 1), i + 1, i + 2)]) ++
  [(q e, e + 1, e + 2), (l + 9, q e, e + 2), (l + 9, e + 2, e + 3), (l + 9, l + 10, l + 8), (l + 8, l + 10, l + 4), (l + 8, l + 4, l + 5)] ++
    Move.tris ms ((l + 9) :: ((List.range (l + 2 - e)).map (· + e + 3) ++ [l + 10])) (l + 11 + e)

/-- the piece with the given triangles -/
def Piece.ofTris (a l : ℕ) (ts : List Tri) : Piece :=
  let fB := ts.flatMap fun (x, y, z) => [x, y, z]
  let B := fB.length
  let arc := fun y => (fB.getD (Piece.niS y) 0, fB.getD y 0)
  let find := fun q => ((List.range B).find? fun z => arc z == q).getD B
  { a, l, t := fB.foldl max 0 - (l + 10), fB, a1 := find (l + 8, l + 9), a5 := find (l + 5, l + 8), a0 := find (l + 9, l + 6), a6 := find (l + 6, 1)
    eB := (List.range B).map fun y =>
      if arc y == (l + 8, l + 9) then B + 1 else if arc y == (l + 5, l + 8) then B + 5 else if arc y == (l + 9, l + 6) then B + 9
      else if arc y == (l + 6, 1) then B + 15 else ((List.range B).find? fun z => arc z == (arc y).swap).getD y
    rB := (List.range (l + 6)).map fun c => if c < 2 then 0 else find (if c = 2 then 1 else c - 1, c) }

/-- the configuration with `r` ring faces that a list of moves closes: for the few members that are too small for a piece -/
def closed (r : ℕ) (ms : List Move) : FCT.Dred.Conf :=
  let fB := (Move.tris ms (List.range r) r).flatMap fun (x, y, z) => [x, y, z]
  let ys := List.range fB.length
  let arc := fun y => (fB.getD (Piece.niS y) 0, fB.getD y 0)
  let find := fun q => ys.find? fun z => arc z == q
  { m := fB.length, nL := ys.map Piece.nS, niL := ys.map Piece.niS, eL := ys.map fun y => (find (arc y).swap).getD y
    faceL := fB, ringL := (List.range r).map fun i => (find ((i + r - 1) % r, i)).getD 0, nF := fB.foldl max 0 + 1 }

/-- the contracted edges between the given pairs of faces, with ranks -/
def Cut.ofPairs (P : Piece) (s : ℕ) (qs : List (ℕ × ℕ)) : Cut :=
  let ys := (List.range P.B).filter fun y => P.e0 y < P.B && P.e0 y != y && (qs.contains (P.f0 y, P.o0 y) || qs.contains (P.o0 y, P.f0 y))
  let step := fun (rk : List (ℕ × ℕ)) => rk.map fun (y, _) =>
    (y, (rk.foldl (fun m (z, r) => if P.f0 z = P.o0 y ∧ z ≠ P.e0 y then max m r else m) (if P.o0 y = P.l + 9 then 2 else 0)) + 1)
  { s, xs := step (step (step (step (step (ys.map fun y => (y, 0)))))) }

/-- one half of a family: the two numbers of ring faces beside the end piece, its closing moves, the first contracted run pentagon, and
the pairs of faces that are merged inside the piece -/
structure Spec where
  a : ℕ
  l : ℕ
  /-- the number of pentagons that go on after the run on the far side, in the piece -/
  e : ℕ := 0
  moves : List Move
  s : ℕ
  merge : List (ℕ × ℕ) := []
  /-- the number of exact letters that a class of ring words keeps before its loop -/
  hd : ℕ := a + s
  /-- the largest ring of the member that ranks the classes -/
  size : ℕ := 14

namespace Spec

variable (s : Spec)

def piece : Piece := Piece.ofTris s.a s.l (pieceTris s.l s.e s.moves)
def cut : Cut := Cut.ofPairs s.piece s.s s.merge

end Spec

end Fam
