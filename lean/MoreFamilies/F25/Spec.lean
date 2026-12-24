import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F25
def Even.spec : Spec :=
  { a := 0, l := 6, moves := [.Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y],
    s := 0, merge := [(5, 20), (7, 20), (15, 17), (17, 18)], hd := 0, size := 18 }
def Odd.spec : Spec :=
  { a := 1, l := 6, moves := [.Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(4, 21), (5, 20), (7, 20), (10, 16), (15, 16), (19, 21)], hd := 2, size := 17 }
end F25
