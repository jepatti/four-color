import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F327
def Even.spec : Spec :=
  { a := 1, l := 8, moves := [.Y, .H, .R 1, .H, .R 2, .Y, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .Y],
    s := 1, merge := [(8, 22), (10, 22), (11, 20), (17, 20), (19, 22)], hd := 2, size := 19 }
def Odd.spec : Spec :=
  { a := 1, l := 7, moves := [.Y, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .Y],
    s := 1, merge := [(8, 20), (10, 20), (11, 17), (16, 17), (18, 20)], hd := 2, size := 18 }
end F327
