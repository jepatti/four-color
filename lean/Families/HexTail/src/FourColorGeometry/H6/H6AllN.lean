import FourColorGeometry.H6.H6All
import FourColorGeometry.H6.Small.H6S7
import FourColorGeometry.H6.Small.H6S8
import FourColorGeometry.H6.Small.H6S9
import FourColorGeometry.H6.Small.H6U6
import FourColorGeometry.H6.Shape
/-! # The hexagon-tail family H6 for EVERY hub degree n ≥ 7

`h6Prog (n - 7)` builds the member with hub degree `n` (ring `n + 2`).  Hubs 7, 8, 9: legality (H6Small, H6Legal) plus
fixed-size bulk certificates (Small/H6S7-9, the port's exact checker, Bridge6 without `validCtrm`).  Hubs ≥ 10:
`not_embed_h6` (joined class certificates).  The configuration map depends only on the program, so any contract list
in `cf` is irrelevant.  Hub 6 joins in `not_embed_h6_from6`, through the uniform program `h6U` (`H6.Uniform`). -/
namespace FourColor
open Hypermap

/-- **H6 for every hub degree `n ≥ 7`: no member embeds in a minimal counterexample.** -/
theorem not_embed_h6_allN {n : ℕ} (hn : 7 ≤ n) {cf : Config} (hp : cf.prog = h6Prog (n - 7))
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) : False := by
  obtain ⟨b, c, p⟩ := cf
  simp only at hp
  subst hp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  rcases k with _ | _ | k
  · exact H6S7.not_embed (h := h) hmin hpre
  · exact H6S8.not_embed (h := h) hmin hpre
  · rcases k with _ | j
    · exact H6S9.not_embed (h := h) hmin hpre
    · exact not_embed_h6 (j + 1) (by omega) (h := h) hmin hpre


/-- **H6 for every hub degree `n ≥ 6`**, for the one family program `h6U n` (`H6.Uniform`): hub 6 is
`h6U 6` with its own fixed-size certificate (`H6U6`), and `h6U n = h6Prog (n - 7)` for `n ≥ 7` (`h6U_eq`). -/
theorem not_embed_h6_from6 {n : ℕ} (hn : 6 ≤ n) {cf : Config} (hp : cf.prog = h6U n)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) : False := by
  by_cases h6 : n = 6
  · subst h6
    obtain ⟨b, c, p⟩ := cf
    simp only at hp
    subst hp
    exact H6U6.not_embed (h := h) hmin hpre
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
    rw [h6U_eq] at hp
    exact not_embed_h6_allN (n := j + 7) (by omega) (by rw [hp]; rfl) hmin hpre

end FourColor
