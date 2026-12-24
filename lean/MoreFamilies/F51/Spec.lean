import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F51
def Even.spec : Spec :=
  { a := 1, l := 6, moves := [.Y, .H, .R 1, .Y, .R 2, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 2, .Y, .Y, .Y],
    s := 2, merge := [(10, 16), (15, 16), (16, 19)], hd := 3, size := 18 }
def Odd.spec : Spec :=
  { a := 1, l := 6, moves := [.Y, .H, .R 1, .Y, .R 2, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 2, .Y, .Y, .Y],
    s := 1, merge := [(10, 16), (15, 16), (16, 19)], hd := 2, size := 17 }
end F51
