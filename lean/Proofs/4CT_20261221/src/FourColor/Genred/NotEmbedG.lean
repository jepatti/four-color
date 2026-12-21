import FourColor.Genred.FlipChordCfg
import FourColor.Genred.ChordG1
import FourColor.Genred.ChordG2
import FourColor.Genred.ConfigG
import FourColor.Genred.PIso

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# G1 and G2 do not embed in a minimal counterexample

The two flip-then-contract configurations as
instances of `not_embed_flipChord`: every configuration fact is a kernel computation, the
coloring side is the chord certificate of ChordG1 (hybrid) / ChordG2 (bulk).
-/

namespace FourColor
namespace FlipCfg
open Bulk Hypermap

namespace G1

/-- The program prefix: the configuration is `cp1.reverseAux [Y, Y]`. -/
def cp1 : CProg := ([.H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 2, .H, .R 5, .Y, .Y]).reverse

theorem h1 : ∀ s ∈ cp1, s.IsConfig := by
  intro s hs
  simp only [cp1, List.mem_reverse] at hs
  repeat (rcases List.mem_cons.mp hs with rfl | hs; · trivial)
  simp at hs

/-- **G1**, with its chord contract `[9, 11]` (port configuration form). -/
def cf : Config := ⟨false, [9, 11], cp1.reverseAux [.Y, .Y]⟩

theorem prog_eq : cp1.reverseAux [.Y, .Y] = Bulk.ChordG1.cf.prog := by decide

/-- **G1 does not embed in a minimal counterexample.** -/
theorem not_embed {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hemb : (cfmap cf).map.Embeddable (cfring cf)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) :
    False :=
  not_embed_flipChord cp1 [9, 11] h1 ChordG1.dm (knownMask ChordG1.dm ChordG1.R ||| permClose ChordG1.dm (buildMask (resPieces ChordG1.E (pieceCount ChordG1.dm))))
    (adjRows (cp1.reverseAux [.Y, .Y]))
    (nearMatrix4 (cprsize (cp1.reverseAux [.Y, .Y]))
      (cprsize (cp1.reverseAux [.Y, .Y]) + cpksize (cp1.reverseAux [.Y, .Y]))
      (adjRows (cp1.reverseAux [.Y, .Y])))
    ⟨_, rfl⟩ ⟨_, rfl⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 11 16 14 2 (by decide +kernel)
    (by
      intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [prog_eq]; exact ChordG1.known) (by exact ChordG1.hchkK)
    hemb hmin hpre

end G1

namespace G2

/-- The program prefix: the configuration is `cp1.reverseAux [Y, Y]`. -/
def cp1 : CProg := ([.H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 2, .H, .R 5, .Y, .Y]).reverse

theorem h1 : ∀ s ∈ cp1, s.IsConfig := by
  intro s hs
  simp only [cp1, List.mem_reverse] at hs
  repeat (rcases List.mem_cons.mp hs with rfl | hs; · trivial)
  simp at hs

/-- **G2**, with its chord contract `[14, 15]` (port configuration form). -/
def cf : Config := ⟨false, [14, 15], cp1.reverseAux [.Y, .Y]⟩

theorem prog_eq : cp1.reverseAux [.Y, .Y] = Bulk.ChordG2.cf.prog := by decide

/-- **G2 does not embed in a minimal counterexample.** -/
theorem not_embed {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hemb : (cfmap cf).map.Embeddable (cfring cf)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) :
    False :=
  not_embed_flipChord cp1 [14, 15] h1 ChordG2.m (knownMask ChordG2.m ChordG2.R)
    (adjRows (cp1.reverseAux [.Y, .Y]))
    (nearMatrix4 (cprsize (cp1.reverseAux [.Y, .Y]))
      (cprsize (cp1.reverseAux [.Y, .Y]) + cpksize (cp1.reverseAux [.Y, .Y]))
      (adjRows (cp1.reverseAux [.Y, .Y])))
    ⟨_, rfl⟩ ⟨_, rfl⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 12 18 16 2 (by decide +kernel)
    (by
      intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [prog_eq]; exact ChordG2.known) (by rw [← chordCheck_eq]; exact ChordG2.hchk)
    hemb hmin hpre

end G2

end FlipCfg
end FourColor

namespace FourColor
namespace Hypermap

/-- **G1 does not embed in a minimal counter-example.** -/
theorem not_embed_cfG1 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfG1).Dart → Dm}
    (hemb : (cfmap cfG1).map.Embeddable (cfring cfG1)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfG1).map Gm h {z | (cfmap cfG1).map.Kernel (cfring cfG1) z}) :
    False :=
  Seed.not_embed_diag FlipCfg.G1.cp1 FlipCfg.G1.h1 FlipCfg.G1.cf cfG1 rfl (by decide)
    (fun _ he hp => FlipCfg.G1.not_embed he hmin hp) hemb hpre

/-- **G2 does not embed in a minimal counter-example.** -/
theorem not_embed_cfG2 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfG2).Dart → Dm}
    (hemb : (cfmap cfG2).map.Embeddable (cfring cfG2)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfG2).map Gm h {z | (cfmap cfG2).map.Kernel (cfring cfG2) z}) :
    False :=
  Seed.not_embed_diag FlipCfg.G2.cp1 FlipCfg.G2.h1 FlipCfg.G2.cf cfG2 rfl (by decide)
    (fun _ he hp => FlipCfg.G2.not_embed he hmin hp) hemb hpre

end Hypermap
end FourColor
