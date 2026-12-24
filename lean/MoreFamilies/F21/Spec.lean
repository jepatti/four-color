import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F21
def Even.spec : Spec :=
  { a := 0, l := 8, moves := [.Y, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 5, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(4, 19), (6, 19), (8, 22), (10, 22), (12, 18), (18, 20), (19, 20), (20, 22)], hd := 1, size := 14 }
def Odd.spec : Spec :=
  { a := 0, l := 8, moves := [.Y, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 5, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y],
    s := 0, merge := [(4, 19), (6, 19), (8, 22), (10, 22), (12, 18), (18, 20), (19, 20), (20, 22)], hd := 0, size := 14 }
end F21
