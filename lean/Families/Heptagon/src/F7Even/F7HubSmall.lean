import F7Even.F7Hub8
import F7Even.F7Hub10
import F7Even.F7Hub12
/-! F7 with even hub degree 8, 10, 12 (V = 0, 1, 2) never embeds in a minimal counter-example: the port's bulk
certificate for cfF7J (2V) (no `JEKempe` hypothesis). Together with `not_embed_f7_even` (V >= 3, given `JEKempe V`). -/
namespace FourColor
open Hypermap
theorem not_embed_f7_even_small (V : ℕ) (hV : V < 3)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfF7J (2 * V))).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfF7J (2 * V))).map Gm h
      {z | (cfmap (cfF7J (2 * V))).map.Kernel (cfring (cfF7J (2 * V))) z}) : False := by
  rcases V with _ | _ | _ | V
  · exact Bulk.F7Hub8.not_embed hmin hpre
  · exact Bulk.F7Hub10.not_embed hmin hpre
  · exact Bulk.F7Hub12.not_embed hmin hpre
  · omega
end FourColor
