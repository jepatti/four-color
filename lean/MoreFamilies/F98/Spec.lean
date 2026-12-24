import Fam.Make

/-! The halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace F98
def Even.spec : Spec :=
  { a := 1, l := 8, moves := [.Y, .H, .R 1, .H, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .Y],
    s := 1, merge := [(5, 23), (7, 23), (9, 21), (11, 21), (12, 18), (17, 18), (20, 21), (20, 23)], hd := 2, size := 19 }
def Odd.spec : Spec :=
  { a := 1, l := 8, moves := [.Y, .H, .R 1, .H, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .Y],
    s := 0, merge := [(5, 23), (7, 23), (9, 21), (11, 21), (20, 21), (20, 23)], hd := 1, size := 18 }
end F98
