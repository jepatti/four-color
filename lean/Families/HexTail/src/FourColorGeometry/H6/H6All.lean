import FourColorGeometry.H6.H6Final
import FourColorGeometry.Sym.H6OAll
import FourColorGeometry.Sym.H6EAll
/-! # The hexagon-tail family H6 (RSST 8 / 38 / 344 / 583 and their growth), unconditionally

`not_embed_h6 j` : for every `j ≥ 1` (hub degree `j + 9 ≥ 10`), configuration `cfH6 j` does not embed
(as a preembedding with kernel) in a minimal counterexample.  The two Kempe statements come from the
joined class certificates `H6OAll.H` (odd hub) and `H6EAll.H` (even hub); their contract-word automata
`VallJ` are literally the automata `VO` / `VE` of `H6Words`. -/
set_option maxRecDepth 100000
namespace FourColor
open _root_.List Hypermap Sym.H6Link

theorem h6_HO : ∀ et, Sym.WordTr VO et → KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) et :=
  fun et h => Sym.H6OAll.H et (by have e : Sym.H6OCover.VallJ = VO := rfl; rw [e]; exact h)

theorem h6_HE : ∀ et, Sym.WordTr VE et → KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) et :=
  fun et h => Sym.H6EAll.H et (by have e : Sym.H6ECover.VallJ = VE := rfl; rw [e]; exact h)

/-- **H6 for every hub degree ≥ 10.** -/
theorem not_embed_h6 (j : ℕ) (hj0 : j ≠ 0)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfH6 j)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfH6 j)).map Gm h
      {z | (cfmap (cfH6 j)).map.Kernel (cfring (cfH6 j)) z}) : False :=
  not_embed_h6_of h6_HO h6_HE j hj0 hmin hpre

end FourColor
