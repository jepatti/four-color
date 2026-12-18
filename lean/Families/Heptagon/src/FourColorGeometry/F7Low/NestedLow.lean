import FourColorGeometry.F7Low.G5
import FourColorGeometry.F7Low.G6
import FourColorGeometry.F7Low.G7
import FourColorGeometry.F7Low.NestedIso

/-! # The nested program `f7G` at every hub n ≥ 5, with its own low hubs

`f7G_low`: hubs 5, 6, 7 of `f7G` from this folder's own bulk certificates (`F7Low.G5`, `G6`, `G7`).
`heptagon_nested_all`: every hub `n ≥ 5`; the only hypothesis left is the even all-n step `heven`, which the root
module `F7Family` discharges (`not_embed_f7_even_all`). -/

namespace FourColor.F7Low
open Hypermap

/-- **Hubs 5, 6, 7 of the nested program do not embed in a minimal counter-example.** -/
theorem f7G_low (n : ℕ) (h1 : 5 ≤ n) (h2 : n ≤ 7) : NotEmbedP (f7G n) := by
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 by omega) with rfl | rfl | rfl
  · intro Dm _ Gm h hmin hpre; exact G5.not_embed hmin hpre
  · intro Dm _ Gm h hmin hpre; exact G6.not_embed hmin hpre
  · intro Dm _ Gm h hmin hpre; exact G7.not_embed hmin hpre

/-- **The heptagon family, one program `f7G n` for every hub `n ≥ 5`**, given the even all-n step. -/
theorem heptagon_nested_all (heven : ∀ V : ℕ, NotEmbedP (f7Prog (2 * V))) (n : ℕ) (hn : 5 ≤ n) :
    NotEmbedP (f7G n) :=
  heptagon_nested heven f7G_low n hn

end FourColor.F7Low

