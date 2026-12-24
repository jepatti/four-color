import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F19
def Even.spec : Spec :=
  { a := 1, l := 7, moves := [.Y, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 5, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(5, 18), (8, 21), (10, 21), (11, 17), (16, 17), (16, 18)], hd := 0, size := 14 }
def Odd.spec : Spec :=
  { a := 0, l := 7, moves := [.Y, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 5, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y],
    s := 0, merge := [(10, 20), (19, 20)], hd := 0, size := 17 }
end F19
