import FourColorGeometry.F7Low.Family
import F7Even.F7EvenAll
import FourColorGeometry.Sym.F7EAll
import FourColorGeometry.F7Low.NestedLow
/-! # The heptagon family F7 is reducible for every hub degree n ≥ 5

Main statement: `heptagon_family_f7G`, one program `f7G n` for every `n ≥ 5`. -/
namespace FourColor.F7Low
open Hypermap
/-- The even all-length Kempe statement, from the joined even proof. -/
theorem H_even : ∀ et, Sym.WordTr Sym.F7Link.VallJ et → KempeCoclosure (Sym.GoodTr Sym.G0F7.V0) et := by
  have e : Sym.F7ECover.VallJ = Sym.F7Link.VallJ := rfl
  exact e ▸ Sym.F7EAll.H
/-- **Heptagon family F7: for every hub degree `n ≥ 5`, the member `f7At n` does not embed in a minimal
counter-example.** Hubs 5-7 own fixed-size certificates (`F7Low.S5`-`S7`), odd n ≥ 9 `not_embed_f7`,
even n ≥ 8 `not_embed_f7_even_all` (hubs 8-12 fixed-size, n ≥ 14 joined Kempe proof). -/
theorem heptagon_family : ∀ n, 5 ≤ n → NotEmbedP (f7At n) :=
  heptagon_every_hub (fun V => by
    intro Dm _ Gm h hmin hpre; exact not_embed_f7_even_all H_even V hmin hpre)
/-- **Heptagon family F7, one program: for every hub degree `n ≥ 5`, `f7G n` does not embed in a minimal
counter-example.** Hubs 5-7 own certificates (`F7Low.G5`-`G7`); `n ≥ 8` through `f7G_iso` from `f7Prog (n - 8)`. -/
theorem heptagon_family_f7G : ∀ n, 5 ≤ n → NotEmbedP (f7G n) :=
  heptagon_nested_all (fun V => by
    intro Dm _ Gm h hmin hpre; exact not_embed_f7_even_all H_even V hmin hpre)
end FourColor.F7Low
