import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace HexFan
def Even.spec : Spec :=
  { a := 0, l := 4, moves := [.Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y],
    s := 0, merge := [(7, 16), (15, 16)], hd := 0, size := 14 }
def Odd.spec : Spec :=
  { a := 1, l := 4, moves := [.Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(13, 14), (8, 14), (15, 16), (7, 16)], hd := 2, size := 15 }
end HexFan
