import FourColor.Genred.SepMergeCfg
import FourColor.Genred.CtrG34
import FourColor.Genred.ConfigG

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# G4 does not embed in a minimal counterexample

G4 = flips (1,3),(4,5) then contract (1,q8): instance of
`not_embed_sepMergeCfg` on the hexagon-seed program; the coloring side is `G4_hchk`.
-/

namespace FourColor
namespace SepMergeCfgG
open Bulk Hypermap SepMerge

namespace G4

/-- The program prefix: the configuration is `cp1.reverseAux seedS`. -/
def cp1 : CProg := ([.H, .R 1, .H, .R 9, .H, .R 1, .H, .R 12, .H, .R 12, .Y, .Y, .R 9, .H, .R 1,
  .H, .R 10, .H, .R 10, .Y, .R 9, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 2]).reverse

theorem h1 : ∀ s ∈ cp1, s.IsConfig := by
  intro s hs
  simp only [cp1, List.mem_reverse] at hs
  repeat (rcases List.mem_cons.mp hs with rfl | hs; · trivial)
  simp at hs

def cf : Config := ⟨false, [], cp1.reverseAux seedS⟩

theorem prog_eq : cp1.reverseAux seedS = ChordG4.cf.prog := by decide
theorem prog2_eq : cp1.reverseAux seed2 = ChordG4.cff.prog := by decide
theorem ctr_eq : [ctrmsize (cp1.reverseAux seed2) - 3] = ChordG4.cff.contract := by decide +kernel

/-- **G4 does not embed in a minimal counterexample.** -/
theorem not_embed {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hemb : (cfmap cf).map.Embeddable (cfring cf)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) :
    False :=
  not_embed_sepMergeCfg cp1 h1 ⟨_, rfl⟩ ⟨_, rfl⟩ (by decide +kernel) (by decide +kernel)
    17 19 13 16 [7, 16] [2, 19]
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
      have e1 : P = ChordG4.cff.prog := hP.symm.trans prog2_eq
      subst e1
      have e2 : k = 31 := by rw [← hk]; decide +kernel
      subst e2
      have e3 : Q = ChordG4.cf.prog := hQ.symm.trans prog_eq
      subst e3
      exact G4_hchk htr)
    hemb hmin hpre

end G4
end SepMergeCfgG

namespace Hypermap

theorem not_embed_of_eq_G4 (cf : Config) (hcf : cf = SepMergeCfgG.G4.cf) {Dm : Type*} [Finite Dm]
    {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hemb : (cfmap cf).map.Embeddable (cfring cf)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) :
    False := by
  subst hcf
  exact SepMergeCfgG.G4.not_embed hemb hmin hpre

/-- **G4 does not embed in a minimal counter-example** (the tree's configuration). -/
theorem not_embed_cfG4 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfG4).Dart → Dm}
    (hemb : (cfmap cfG4).map.Embeddable (cfring cfG4)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfG4).map Gm h {z | (cfmap cfG4).map.Kernel (cfring cfG4) z}) :
    False :=
  not_embed_of_eq_G4 cfG4 (by unfold cfG4 SepMergeCfgG.G4.cf; rw [SepMergeCfgG.G4.prog_eq]; rfl)
    hemb hmin hpre

end Hypermap
end FourColor
