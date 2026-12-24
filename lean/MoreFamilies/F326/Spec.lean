import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F326
def Odd.spec : Spec :=
  { a := 1, l := 7, moves := [.Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 7, .Y, .R 1, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(5, 22), (7, 22), (8, 20), (10, 20), (11, 17), (16, 17)], hd := 0, size := 14 }
def Even.spec : Spec :=
  { a := 1, l := 8, moves := [.Y, .R 3, .Y, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 4, .Y, .Y, .Y, .Y, .Y],
    s := 1, merge := [(4, 22), (7, 23), (8, 22), (10, 20), (11, 19), (17, 19), (20, 22)], hd := 2, size := 19 }
end F326
