import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F119
def Even.spec : Spec :=
  { a := 1, l := 7, moves := [.Y, .H, .R 1, .H, .R 2, .Y, .R 1, .Y, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .Y],
    s := 1, merge := [(4, 18), (6, 18), (8, 20), (9, 17), (11, 17), (16, 17), (18, 20)], hd := 2, size := 18 }
def Odd.spec : Spec :=
  { a := 1, l := 8, moves := [.Y, .H, .R 3, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y, .Y],
    s := 1, merge := [(5, 19), (6, 23), (8, 23), (9, 20), (11, 20), (17, 19), (17, 20)], hd := 2, size := 19 }
end F119
