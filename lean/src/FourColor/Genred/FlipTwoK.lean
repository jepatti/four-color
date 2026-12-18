import FourColor.Genred.FlipTwoEmbed

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Two flips, every hypothesis on the configuration

`not_embed_reducible_flip2_chord_apart` still asks for the two face separations in the minimal
counter-example (`hab₁`, `hab₂`).  Here they are moved onto the configuration, exactly as
`not_embed_reducible_flip_chord_K` does for one flip: for a kernel dart, `cface_embed_iff`
turns a face identity in `Gm` into one in `Gc`.

The result, `not_embed_reducible_flip2_chord_K`, has every hypothesis about the configuration
map alone, so a per-configuration instance is a finite list of checks on its program.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm

section
variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- **Flip twice, then contract, with every hypothesis on the configuration.** -/
theorem not_embed_reducible_flip2_chord_K [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {d₁ d₂ : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (d₁ :: d₂ :: cc), x ∉ rc)
    (hoff₁ : ∀ x ∈ Gc.flipSupp d₁, x ∉ rc) (hoff₂ : ∀ x ∈ Gc.flipSupp d₂, x ∉ rc)
    (hdc₁ : d₁ ∉ Gc.insertE (d₂ :: cc)) (hdc₂ : d₂ ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length)
    (hsp₁ : Gc.Sparse (Gc.insertE [d₁])) (hsp₂ : Gc.Sparse (Gc.insertE [d₂]))
    (ha : Gc.FlipApart d₁ d₂)
    (hkn₁ : Gc.Kernel rc (Gc.node d₁)) (hkn₂ : Gc.Kernel rc (Gc.node d₂))
    (hcf₁ : ¬ Gc.CFace (Gc.node d₁) (Gc.node (Gc.edge d₁)))
    (hcf₂ : ¬ Gc.CFace (Gc.node d₂) (Gc.node (Gc.edge d₂)))
    (hnoring : ∀ q, ¬ ((Gm.flip (embed Gc Gm rc h d₁)).flip (embed Gc Gm rc h d₂)).ContractRing
      (cc.map (embed Gc Gm rc h)) q)
    (hcocl : ∀ et : List Color,
      (Gc.CcRingTraceSep cc rc.reverse
          [(Gc.node d₁, Gc.node (Gc.edge d₁)), (Gc.node d₂, Gc.node (Gc.edge d₂))] et ∨
        Gc.CcRingTraceSep (d₁ :: cc) rc.reverse
          [(Gc.node d₁, Gc.node (Gc.edge d₁)), (Gc.node d₂, Gc.node (Gc.edge d₂))] et ∨
        Gc.CcRingTraceSep (d₂ :: cc) rc.reverse
          [(Gc.node d₁, Gc.node (Gc.edge d₁)), (Gc.node d₂, Gc.node (Gc.edge d₂))] et ∨
        Gc.CcRingTraceSep (d₁ :: d₂ :: cc) rc.reverse
          [(Gc.node d₁, Gc.node (Gc.edge d₁)), (Gc.node d₂, Gc.node (Gc.edge d₂))] et) →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  classical
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hmin.planar hmin.plain hmin.bridgeless hmin.connected
      hmin.plainCubicPentagonal.base.cubic hmin.birkhoffRings hmin.pentagonal hpre
  -- the other end of each flipped E-link is off the ring, because the whole support is
  have hnr₁ : Gc.node (Gc.edge d₁) ∉ rc := hoff₁ _ (by simp [flipSupp, fb1])
  have hnr₂ : Gc.node (Gc.edge d₂) ∉ rc := hoff₂ _ (by simp [flipSupp, fb1])
  have iff₁ := cface_embed_iff hemb hmin.planar hmin.plain hmin.bridgeless hmin.connected
    hmin.plainCubicPentagonal.base.cubic hmin.birkhoffRings hmin.pentagonal hpre hinj hkn₁ hnr₁
  have iff₂ := cface_embed_iff hemb hmin.planar hmin.plain hmin.bridgeless hmin.connected
    hmin.plainCubicPentagonal.base.cubic hmin.birkhoffRings hmin.pentagonal hpre hinj hkn₂ hnr₂
  exact not_embed_reducible_flip2_chord_apart hemb hmin hpre hoff hoff₁ hoff₂ hdc₁ hdc₂ hne1
    hsp₁ hsp₂ ha (fun hc => hcf₁ (iff₁.mp hc)) (fun hc => hcf₂ (iff₂.mp hc)) hnoring hcocl

end
end Hypermap

/-! ### Face separation for the second flip, read on the unflipped map -/

namespace FlipRel
variable {M M₁ : PointedMap} {d₁ : M.Dart}

/-- **The second flip's face separation is a fact about the unflipped map.**  The separation is
checked where the second flip is a diamond diagonal, i.e. in the presentation `M₁` of the once
flipped map (where `Seed.not_cface_apex` applies); this carries it back to `M`. -/
theorem not_cface_apex_transfer (r₁ : FlipRel M M₁ d₁) {e₂ : M₁.Dart}
    (ha : M.map.FlipApart d₁ (r₁.iso.e e₂)) (hf₁ : M.map.FlipOK d₁) (hp : M.map.Plain)
    (hcf : ¬ M₁.map.CFace (M₁.map.node e₂) (M₁.map.node (M₁.map.edge e₂))) :
    ¬ M.map.CFace (M.map.node (r₁.iso.e e₂)) (M.map.node (M.map.edge (r₁.iso.e e₂))) := by
  intro hc
  refine hcf ?_
  -- the separation in `M` is the separation in `M.flip d₁` at the same two darts
  have h1 : (M.map.flip d₁).CFace ((M.map.flip d₁).fa1 (r₁.iso.e e₂))
      ((M.map.flip d₁).fb1 (r₁.iso.e e₂)) := (ha.cface_iff hf₁ hp).mpr hc
  -- and that is the separation in `M₁`, because the isomorphism respects nodes and edges
  have e1 : r₁.iso.e (M₁.map.node e₂) = (M.map.flip d₁).fa1 (r₁.iso.e e₂) := r₁.iso.node e₂
  have e2 : r₁.iso.e (M₁.map.node (M₁.map.edge e₂)) = (M.map.flip d₁).fb1 (r₁.iso.e e₂) := by
    rw [r₁.iso.node, r₁.iso.edge]
    rfl
  rw [← r₁.iso.cface_iff, e1, e2]
  exact h1

end FlipRel
end FourColor
