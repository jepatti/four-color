import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F324
def Even.spec : Spec :=
  { a := 0, l := 6, moves := [.Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 5, .Y, .R 1, .Y, .R 1, .Y, .R 1, .Y, .R 1, .Y],
    s := 0, merge := [(6, 20), (8, 20), (9, 18), (17, 18)], hd := 0, size := 16 }
def Odd.spec : Spec :=
  { a := 1, l := 6, moves := [.Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 5, .Y, .R 1, .Y, .R 1, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(9, 19), (10, 16), (15, 16), (19, 20)], hd := 2, size := 17 }
end F324
