import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F12
def Even.spec : Spec :=
  { a := 1, l := 6, moves := [.Y, .H, .R 1, .H, .R 7, .Y, .R 1, .H, .R 1, .H, .R 6, .Y, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(8, 20), (10, 16), (15, 16)], hd := 2, size := 17 }
def Odd.spec : Spec :=
  { a := 1, l := 7, moves := [.R 3, .Y, .H, .R 8, .Y, .H, .R 1, .H, .R 7, .Y, .R 1, .H, .R 1, .H, .R 6, .Y, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(5, 19), (6, 21), (8, 21), (10, 18), (16, 18), (16, 19)], hd := 2, size := 18 }
end F12
