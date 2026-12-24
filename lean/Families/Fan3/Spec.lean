import Fam.Make

/-! The two halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace Fan3
def Even.spec : Spec :=
  { a := 0, l := 2, moves := [.Y, .R 3, .Y, .R 1, .Y, .R 1, .Y], s := 1, merge := [(5, 12), (11, 12)], size := 12 }
/-- here the end piece has three more pentagons, after the far end of the run: the merge skips a step there -/
def Odd.spec : Spec :=
  { a := 0, l := 5, e := 3, moves := [.Y, .R 3, .Y, .R 1, .Y, .R 1, .Y], s := 1, merge := [(9, 15), (7, 15), (14, 18), (4, 18)], size := 14 }
end Fan3
