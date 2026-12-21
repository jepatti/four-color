import FourColor.Genred.SepMergeCfg
import FourColor.Genred.CtrG34
import FourColor.Genred.ConfigG

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# G3 does not embed in a minimal counterexample

G3 = flips (1,4),(2,5) then contract (1,q8): instance of
`not_embed_sepMergeCfg` on the hexagon-seed program; the coloring side is `G3_hchk`.
-/

namespace FourColor
namespace SepMergeCfgG
open Bulk Hypermap SepMerge

namespace G3

/-- The program prefix: the configuration is `cp1.reverseAux seedS`. -/
def cp1 : CProg := ([.H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1,
  .H, .R 7, .H, .R 7, .Y, .Y]).reverse

theorem h1 : ∀ s ∈ cp1, s.IsConfig := by
  intro s hs
  simp only [cp1, List.mem_reverse] at hs
  repeat (rcases List.mem_cons.mp hs with rfl | hs; · trivial)
  simp at hs

def cf : Config := ⟨false, [], cp1.reverseAux seedS⟩

theorem prog_eq : cp1.reverseAux seedS = ChordG3.cf.prog := by decide
theorem prog2_eq : cp1.reverseAux seed2 = ChordG3.cff.prog := by decide
theorem ctr_eq : [ctrmsize (cp1.reverseAux seed2) - 3] = ChordG3.cff.contract := by decide +kernel

/-- **G3 does not embed in a minimal counterexample.** -/
theorem not_embed {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hemb : (cfmap cf).map.Embeddable (cfring cf)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) :
    False :=
  not_embed_sepMergeCfg cp1 h1 ⟨_, rfl⟩ ⟨_, rfl⟩ (by decide +kernel) (by decide +kernel)
    15 18 12 17 [7, 17] [2, 15]
    (by decide +kernel) (by decide +kernel)
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel)
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rintro p (rfl | rfl) <;> decide +kernel)
    (Or.inl (cface_node_s cp1 h1)) (Or.inl (cface_node_m cp1 h1))
    (by
      intro et htr
      generalize hP : cp1.reverseAux seed2 = P at htr
      generalize hk : ctrmsize P - 3 = k at htr
      generalize hQ : cp1.reverseAux seedS = Q
      have e1 : P = ChordG3.cff.prog := hP.symm.trans prog2_eq
      subst e1
      have e2 : k = 27 := by rw [← hk]; decide +kernel
      subst e2
      have e3 : Q = ChordG3.cf.prog := hQ.symm.trans prog_eq
      subst e3
      exact G3_hchk htr)
    hemb hmin hpre

end G3
end SepMergeCfgG

namespace Hypermap

theorem not_embed_of_eq_G3 (cf : Config) (hcf : cf = SepMergeCfgG.G3.cf) {Dm : Type*} [Finite Dm]
    {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hemb : (cfmap cf).map.Embeddable (cfring cf)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) :
    False := by
  subst hcf
  exact SepMergeCfgG.G3.not_embed hemb hmin hpre

/-- **G3 does not embed in a minimal counter-example** (the tree's configuration). -/
theorem not_embed_cfG3 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfG3).Dart → Dm}
    (hemb : (cfmap cfG3).map.Embeddable (cfring cfG3)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfG3).map Gm h {z | (cfmap cfG3).map.Kernel (cfring cfG3) z}) :
    False :=
  not_embed_of_eq_G3 cfG3 (by unfold cfG3 SepMergeCfgG.G3.cf; rw [SepMergeCfgG.G3.prog_eq]; rfl)
    hemb hmin hpre

end Hypermap
end FourColor
