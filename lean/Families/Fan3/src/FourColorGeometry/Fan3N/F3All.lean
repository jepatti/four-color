import FourColorGeometry.Fan3N.F3Final
import FourColorGeometry.Fan3N.F3Small
import FourColorGeometry.Sym.FanEAll
import FourColorGeometry.Sym.FanOAll
import FourColorGeometry.Fan3N.F3Shape

/-! # The n − 3 fan, every hub degree `n ≥ 12`, unconditional

A hub of degree `n = m + 6 ≥ 12` with `n − 3` consecutive degree-5 neighbours does not embed in a
minimal counter-example.  `FanEAll.H` / `FanOAll.H` are the joined certificate statements. -/

namespace FourColor

theorem f3_HE : ∀ et, Sym.WordTr Sym.Fan3Link.VE et → KempeCoclosure (Sym.GoodTr Sym.G0Fan.V0) et := by
  have h : Sym.Fan3Link.VE = Sym.FanECover.VallJ := rfl
  rw [h]; exact Sym.FanEAll.H

theorem f3_HO : ∀ et, Sym.WordTr Sym.Fan3Link.VO et → KempeCoclosure (Sym.GoodTr Sym.G0Fan.V0) et := by
  have h : Sym.Fan3Link.VO = Sym.FanOCover.VallJ := rfl
  rw [h]; exact Sym.FanOAll.H

/-- **The n − 3 fan (hub degree `m + 6 ≥ 12`) does not embed in a minimal counter-example.** -/
theorem not_embed_fan3 (m : ℕ) (hm : 6 ≤ m)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfFan3N m)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Hypermap.Preembedding (cfmap (cfFan3N m)).map Gm h
      {z | (cfmap (cfFan3N m)).map.Kernel (cfring (cfFan3N m)) z}) : False :=
  not_embed_fan3_of f3_HE f3_HO m hm hmin hpre

/-- **The n − 3 fan, EVERY hub degree `n ≥ 6`**: a hub of degree `n` with `n − 3` consecutive degree-5
neighbours (any configuration built by `fan3N n`, whatever its contract list) does not embed in a minimal
counter-example.  Hubs 6..11: `not_embed_fan3_small` (RSST 2, 24, 324, 567, 622, 633); hubs ≥ 12:
`not_embed_fan3`. -/
theorem not_embed_fan3_allN {n : ℕ} (hn : 6 ≤ n) {cf : Config} (hp : cf.prog = fan3N n)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Hypermap.Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) : False := by
  obtain ⟨b, c, p⟩ := cf
  simp only at hp
  subst hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  by_cases hm : m ≤ 5
  · exact not_embed_fan3_small m hm (h := h) hmin hpre
  · exact not_embed_fan3 m (by omega) (h := h) hmin hpre

end FourColor

