import FourColorGeometry.Shape.Basic
import FourColorGeometry.Fan3N.F3Edges
import FourColorGeometry.Fan3.Prog
import Mathlib.Tactic.IntervalCases

/-! # The n − 3 fan: every member has the drawn shape (kernel-checked)

The n − 3 fan at hub degree `n`: a hub with `n` sides whose neighbours, going round, are three ring vertices
then `n − 3` pentagons; ring size `n + 1`, kernel `n − 2` faces (the hub and its pentagons). `fan3Shape cp n`
checks this on the map of `cp` (`Shape.Basic`), so these lemmas do not depend on reading the construction
program. Proved by `decide` for `fan3N n` (the program of `not_embed_fan3_allN`) and `fan3Prog n` (the program
of the hub 6-11 certificates) at hubs 6..20. -/

namespace FourColor.Fan3Shape
open Shape

/-- Ring size, kernel size and the hub's run of the n − 3 fan with hub `n`. -/
def fan3Shape (cp : CProg) (n : ℕ) : Bool :=
  cprsize cp == n + 1 && cpksize cp == n - 2 && HasHub cp n ([0, 0, 0] ++ List.replicate (n - 3) 5)

/-- **`fan3N n` (= `fan3Prog n`) has the n − 3 fan shape, hubs 6..20.** -/
theorem shape (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 20) :
    fan3Shape (fan3N n) n = true ∧ fan3Shape (fan3Prog n) n = true := by
  interval_cases n <;> decide +kernel

end FourColor.Fan3Shape
