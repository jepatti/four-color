import FourColorGeometry.Shape.Basic
import FourColorGeometry.F7Low.Members
import FourColorGeometry.F7.F7Prog
import Mathlib.Tactic.IntervalCases

/-! # The heptagon family F7: every member has the drawn shape (kernel-checked)

F7 at hub degree `n`: a hub with `n` sides whose neighbours, going round, are three ring vertices, the
heptagon `S`, then `n − 4` pentagons; `S` itself has neighbours three ring vertices, the hub, then three
pentagons. Ring size `n + 3`, kernel `n` faces. `f7Shape cp n` checks all of this on the map of `cp`
(`Shape.Basic`), so these lemmas do not depend on reading the construction programs.

Proved by `decide` for the written-out members `f7Low5/6/7` and for `f7Prog j` at hubs 8..20; `Family.f7At_shape`
states it for the family's `f7At n`, hubs 5..20.

**Why hubs 5-7 are separate programs.** `f7Prog j` is `head ++ blocks ++ f7Tail`, and the fixed tail
`f7Tail` already has ring size 11 and five kernel faces. No construction step shrinks the ring (`Y` adds one
ring face, `H` and `R` keep the size), so every program ending in `f7Tail` has ring size at least 11
(`le_cprsize_append_f7Tail`), while F7 at hubs 5, 6, 7 has ring size 8, 9, 10. So no `f7Prog j`, and no
program with that tail, builds them (`f7Low_not_tail`); the shape lemmas show they are the same shape. -/

namespace FourColor.F7Low
open Shape

/-- Ring size, kernel size, the hub's run and the heptagon's run of the F7 member with hub degree `n`. -/
def f7Shape (cp : CProg) (n : ℕ) : Bool :=
  cprsize cp == n + 3 && cpksize cp == n &&
  HasHub cp n ([0, 0, 0, 7] ++ List.replicate (n - 4) 5) &&
  HasHub cp 7 [0, 0, 0, n, 5, 5, 5]

theorem shape5 : f7Shape f7Low5.prog 5 = true := by decide +kernel
theorem shape6 : f7Shape f7Low6.prog 6 = true := by decide +kernel
theorem shape7 : f7Shape f7Low7.prog 7 = true := by decide +kernel

/-- `f7Prog (n - 8)` has the F7 shape at hubs 8..20. -/
theorem shape_prog (n : ℕ) (h1 : 8 ≤ n) (h2 : n ≤ 20) : f7Shape (f7Prog (n - 8)) n = true := by
  interval_cases n <;> decide +kernel

/-- No program step shrinks the ring: a program ending in `f7Tail` has ring size at least 11. -/
theorem le_cprsize_append_f7Tail : ∀ cp : CProg, RYH cp → 11 ≤ cprsize (cp ++ f7Tail)
  | [], _ => by decide
  | s :: cp, h => by
    have ih := le_cprsize_append_f7Tail cp h.tail
    rcases h s List.mem_cons_self with ⟨k, rfl⟩ | rfl | rfl <;>
      simp only [List.cons_append, cprsize] <;> omega

/-- **Hubs 5, 6, 7 cannot come out of `f7Prog`**: their ring sizes 8, 9, 10 are below 11, so none of
them is any program ending in `f7Tail` (in particular none is an `f7Prog j`). -/
theorem f7Low_not_tail (cp : CProg) (h : RYH cp) :
    cp ++ f7Tail ≠ f7Low5.prog ∧ cp ++ f7Tail ≠ f7Low6.prog ∧ cp ++ f7Tail ≠ f7Low7.prog := by
  have := le_cprsize_append_f7Tail cp h
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> rw [e] at this <;> revert this <;> decide

end FourColor.F7Low
