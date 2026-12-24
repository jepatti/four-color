import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F53
def Even.spec : Spec :=
  { a := 1, l := 8, moves := [.Y, .H, .R 3, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y, .Y],
    s := 0, merge := [(7, 22), (9, 22), (10, 21), (12, 18), (17, 21), (19, 22)], hd := 1, size := 18 }
def Odd.spec : Spec :=
  { a := 1, l := 6, moves := [.Y, .H, .R 1, .Y, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y],
    s := 1, merge := [(7, 18), (9, 18), (10, 16), (15, 16), (17, 18)], hd := 2, size := 18 }
end F53
