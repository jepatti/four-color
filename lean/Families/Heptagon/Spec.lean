import Fam.Make

/-! The two halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace Heptagon
def Odd.spec : Spec :=
  { a := 1, l := 5, moves := [.Y, .R 1, .H, .R 7, .Y, .Y, .H, .R 5, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(14, 15), (9, 15), (8, 18), (16, 18), (6, 16), (4, 16)], hd := 0, size := 12 }
/-- here the end piece has one pentagon of the run -/
def Even.spec : Spec :=
  { a := 1, l := 6, moves := [.Y, .R 3, .Y, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .R 1, .Y, .R 1, .Y],
    s := 1, merge := [(10, 16), (15, 16), (9, 17), (8, 19), (6, 19), (17, 20)], hd := 0, size := 13 }
end Heptagon
