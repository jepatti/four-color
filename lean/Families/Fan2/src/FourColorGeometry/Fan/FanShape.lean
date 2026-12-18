import FourColorGeometry.Shape.Basic
import FourColorGeometry.Fan.FanProg
import Mathlib.Tactic.IntervalCases

/-! # The n − 2 fan: every member has the drawn shape (kernel-checked)

The n − 2 fan at hub degree `n`: a hub with `n` sides whose neighbours, going round, are two ring vertices then
`n − 2` pentagons; ring size `n + 1`, kernel `n − 1` faces (the hub and its pentagons). `fanShape cp n` checks
this on the map of `cp` (`Shape.Basic`), so these lemmas do not depend on reading the construction program.
Proved by `decide` for `fanProg n` (the program of `not_embed_fan_n2`) at hubs 6..20. -/

namespace FourColor.FanShape
open Shape

/-- Ring size, kernel size and the hub's run of the n − 2 fan with hub `n`. -/
def fanShape (cp : CProg) (n : ℕ) : Bool :=
  cprsize cp == n + 1 && cpksize cp == n - 1 && HasHub cp n ([0, 0] ++ List.replicate (n - 2) 5)

/-- **`fanProg n` has the n − 2 fan shape, hubs 6..20.** -/
theorem shape (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 20) : fanShape (fanProg n) n = true := by
  interval_cases n <;> decide +kernel

end FourColor.FanShape
