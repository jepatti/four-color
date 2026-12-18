import FourColorGeometry.Shape.Basic
import FourColorGeometry.H6.Uniform
import Mathlib.Tactic.IntervalCases

/-! # The hexagon tail: every member has the drawn shape (kernel-checked)

The hexagon tail at hub degree `n`: a hub with `n` sides whose neighbours, going round, are three ring
vertices, a hexagon, then `n − 4` pentagons; the hexagon has neighbours three ring vertices, another hexagon,
a pentagon and the hub. Ring size `n + 2`, kernel `n` faces. `h6Shape cp n` checks this on the map of `cp`
(`Shape.Basic`), so these lemmas do not depend on reading the construction program. Proved by `decide` for
the family program `h6U n` at hubs 6..20. -/

namespace FourColor.H6Shape
open Shape

/-- Ring size, kernel size, the hub's run and the hexagon's run of the hexagon-tail member with hub `n`. -/
def h6Shape (cp : CProg) (n : ℕ) : Bool :=
  cprsize cp == n + 2 && cpksize cp == n &&
  HasHub cp n ([0, 0, 0, 6] ++ List.replicate (n - 4) 5) &&
  HasHub cp 6 [0, 0, 0, 6, 5, n]

/-- **`h6U n` has the hexagon-tail shape, hubs 6..20.** -/
theorem shape (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 20) : h6Shape (h6U n) n = true := by
  interval_cases n <;> decide +kernel

end FourColor.H6Shape
