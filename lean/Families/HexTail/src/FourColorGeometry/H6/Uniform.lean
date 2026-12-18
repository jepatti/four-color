import FourColorGeometry.H6.H6Prog

/-!
# One construction program for the hexagon tail at every hub degree n ≥ 6

`h6U n` builds the hexagon-tail member with hub degree `n` (ring `n + 2`), read right to left: the tail
`h6Tail` (it already carries two of the hub's pentagons), `n − 6` steps `Y`, the hub and the hexagon
(`[H, R 1, H, R n]`), then `h6Run (n − 6) n`, the other `n − 6` pentagons of the run: the first one on one
side of the hub (`[H, R (n + 1)]`, one step back round the ring), the rest on the other side (`[H, R 1]`
each). At `n = 6` the run is empty and the program is `[H, R 1, H, R 6] ++ h6Tail`.

`h6U_eq`: for `n ≥ 7` it is exactly the family program `h6Prog (n − 7)` used by the all-n proof, so the
hub-6 member comes out of the same program as every other member.
-/

namespace FourColor

open _root_.List

/-- The `k` run pentagons added after the hub, for hub degree `n`. -/
def h6Run : ℕ → ℕ → CProg
  | 0, _ => []
  | k + 1, n => (replicate k [CpStep.H, .R 1]).flatten ++ [.H, .R (n + 1)]

/-- **The hexagon-tail member with hub degree `n` (`n ≥ 6`).** -/
def h6U (n : ℕ) : CProg := h6Run (n - 6) n ++ [.H, .R 1, .H, .R n] ++ replicate (n - 6) .Y ++ h6Tail

theorem h6P_blocks (j : ℕ) : ∀ i, h6P i j = (replicate i [CpStep.H, .R 1]).flatten ++ h6Mid j
  | 0 => rfl
  | i + 1 => by rw [h6P, h6P_blocks j i, replicate_succ, flatten_cons]; rfl

/-- **For `n ≥ 7` the uniform program is the family program `h6Prog (n − 7)`.** -/
theorem h6U_eq (j : ℕ) : h6U (j + 7) = h6Prog j := by
  rw [h6Prog, h6P_blocks, h6U, h6Mid, h6Y, show j + 7 - 6 = j + 1 by omega, h6Run]
  simp only [append_assoc, cons_append, nil_append, show j + 7 + 1 = j + 8 by omega]

/-- The hub-6 member. -/
theorem h6U_six : h6U 6 = [.H, .R 1, .H, .R 6] ++ h6Tail := rfl

end FourColor
