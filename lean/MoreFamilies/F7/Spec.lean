import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F7
def Even.spec : Spec :=
  { a := 1, l := 6, moves := [.Y, .H, .R 1, .H, .R 7, .Y, .R 1, .Y, .Y, .R 1, .H, .R 5, .Y, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(4, 17), (6, 17), (7, 19), (9, 19), (10, 16), (15, 16)], hd := 2, size := 17 }
def Odd.spec : Spec :=
  { a := 1, l := 7, moves := [.Y, .H, .R 3, .Y, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .Y, .Y, .R 1, .Y, .Y],
    s := 1, merge := [(4, 18), (6, 18), (7, 20), (9, 20), (10, 19), (16, 19)], hd := 2, size := 18 }
end F7
