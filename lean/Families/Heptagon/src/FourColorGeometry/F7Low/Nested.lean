import FourColorGeometry.F7Low.Shape

/-! # A nested program for the heptagon family at every hub n ≥ 5 (pilot)

`f7G n = [R 2, H, R 1, H, R n] ++ f7GB (n - 5)`: a fixed head, then one block `[H, R 1, Y, R (-1)]` per extra
pentagon (the block of `f7Prog`), then a fixed core of 14 steps. The program has the orientation of
`f7Prog`, and the hub degree enters only through the number of blocks.
`f7G_shape`: its map has the F7 shape at hubs 5..20. Its map is pointed-isomorphic to that of `f7Prog (n - 8)` for
every n ≥ 8 (`F7Low.NestedIso`); hubs 5, 6, 7 have their own certificates (`F7Low.G5`-`G7`); all n: `F7Low.NestedLow`. -/

namespace FourColor.F7Low
open _root_.List Shape

/-- The fixed core (ring size 8, three kernel faces). -/
def f7GCore : CProg := [.R 1, .H, .R 1, .Y, .H, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .Y]

/-- The core with `k` blocks, each adding one pentagon round the hub. -/
def f7GB : ℕ → CProg
  | 0 => f7GCore
  | k + 1 => [.H, .R 1, .Y, .R (k + 7)] ++ f7GB k

/-- **The F7 member with hub degree `n` (`n ≥ 5`), nested form.** -/
def f7G (n : ℕ) : CProg := [.R 2, .H, .R 1, .H, .R n] ++ f7GB (n - 5)

/-- **`f7G n` has the F7 shape, hubs 5..20.** -/
theorem f7G_shape (n : ℕ) (h1 : 5 ≤ n) (h2 : n ≤ 20) : f7Shape (f7G n) n = true := by
  interval_cases n <;> decide +kernel

/-- Control: a wrong hub degree is refuted. -/
theorem ctl_f7G : f7Shape (f7G 9) 8 = false := by decide +kernel

/-- Boolean form of "an `R`, `Y` or `H` step". -/
def isCfgStep : CpStep → Bool
  | .R _ => true
  | .Y => true
  | .H => true
  | _ => false

/-- `ConfigProg` from two kernel-checkable Boolean facts (`ConfigProg.of_cfquiz` needs a quiz-shaped program,
which `f7G 6`, `f7G 7` are not). -/
theorem configProg_of_bool {cp : CProg} (h1 : cp.all isCfgStep = true) (h2 : cp.getLast? = some .Y) :
    ConfigProg cp :=
  ⟨fun s hs => by
    have := List.all_eq_true.1 h1 s hs
    cases s <;> simp_all [isCfgStep, CpStep.IsConfig], h2⟩

end FourColor.F7Low

