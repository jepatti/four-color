import Fam.Make

/-! The two halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace HexTail
def Even.spec : Spec :=
  { a := 1, l := 5, moves := [.Y, .H, .R 7, .Y, .H, .R 6, .Y, .H, .R 5, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(14, 15), (9, 15), (14, 16), (5, 16), (7, 17)], hd := 0, size := 12 }
/-- here the end piece has one pentagon of the run -/
def Odd.spec : Spec :=
  { a := 1, l := 6, moves := [.Y, .R 3, .Y, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(10, 16), (15, 16), (4, 20), (20, 21), (18, 21), (6, 20), (8, 18)], hd := 0, size := 13 }
end HexTail
