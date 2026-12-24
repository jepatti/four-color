import Fam.Make

/-! The two halves of the family: what the search and the checks start from. `Fam.Spec` says what the numbers mean. -/
open Fam

namespace Fan2
/-- the end piece of the n−2 fan -/
def moves : List Move := [.R 3, .Y, .R 1, .Y, .R 1, .Y]
def Even.spec : Spec := { a := 0, l := 1, moves, s := 0, size := 11 }
def Odd.spec : Spec := { a := 0, l := 1, moves, s := 1, merge := [(5, 11), (3, 11)], size := 10 }
end Fan2
