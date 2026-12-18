import F7Link.F7Even
import F7Even.F7HubSmall
/-! **F7 with any even hub degree 2V + 8 never embeds in a minimal counter-example**, given the all-V word-level
co-closure `H` for `VallJ` (to be supplied by the even class certificates, shape of `Sym.Levels.coclosure_levels`).
V < 3: port bulk certificates (`not_embed_f7_even_small`); V >= 3: `jeKempe_of H` and `not_embed_f7_even`. -/
namespace FourColor
open Hypermap
theorem not_embed_f7_even_all
    (H : ∀ et, Sym.WordTr Sym.F7Link.VallJ et → KempeCoclosure (Sym.GoodTr Sym.G0F7.V0) et) (V : ℕ)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfF7J (2 * V))).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfF7J (2 * V))).map Gm h
      {z | (cfmap (cfF7J (2 * V))).map.Kernel (cfring (cfF7J (2 * V))) z}) : False := by
  by_cases hV : V < 3
  · exact not_embed_f7_even_small V hV hmin hpre
  · exact not_embed_f7_even V (Sym.F7Link.jeKempe_of H V (by omega)) hmin hpre
end FourColor
