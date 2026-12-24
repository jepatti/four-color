module

public import Fam.Make
public import Fam.Words
public import Search

public section

/-!
# From a piece to the frame of its search

The search is a compiled program that knows nothing about the theory. It gets the piece as tables, made here from the same functions
that the kernel evaluates in the checks.
-/

namespace Fam

def Color.toNat : Color → ℕ
  | c0 => 0
  | c1 => 1
  | c2 => 2
  | c3 => 3

namespace Spec
variable (s : Spec)

def frame : Search.Frame :=
  let P := s.piece
  let X := s.cut
  let codes := Array.range (P.l + 11 + P.t)
  { a := P.a, l := P.l, t := P.t, s := X.s, J := P.J X, hd := s.hd
    pres := (P.pres X).map (·.map Color.toNat)
    rel := codes.map fun x => codes.map fun y => P.rel X x y
    pairs := (((List.range P.B).filter fun y => P.e0 y != y).map fun y => (min (P.f0 y) (P.o0 y), max (P.f0 y) (P.o0 y))).eraseDups }

end Spec

end Fam
