import FourColor.Genred.FlipCross2

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Apartness of two flips goes into the minimal counter-example

`not_embed_reducible_flip2_chord_core` asks for `Gm.FlipApart` at the two image darts.  Here it
is derived from `Gc.FlipApart` in the configuration: the six darts a flip moves are the images
of the configuration's six (`embed_flipSupp`), and `embed` is injective off the ring.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm

section
variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- **The six darts a flip moves are the images of the configuration's six.** -/
theorem embed_flipSupp (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {d : Dc}
    (hoff : ∀ x ∈ Gc.flipSupp d, x ∉ rc) :
    Gm.flipSupp (embed Gc Gm rc h d) = (Gc.flipSupp d).map (embed Gc Gm rc h) := by
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  set E := embed Gc Gm rc h with hE
  have hN : ∀ x : Dc, x ∉ rc → E (Gc.node x) = Gm.node (E x) :=
    fun x hx => embedN hemb hplainm hcubm hpre hx
  have hEd : ∀ x : Dc, E (Gc.edge x) = Gm.edge (E x) :=
    fun x => embedE hemb hplainm hcubm hpre x
  have m0 : d ∈ Gc.flipSupp d := by simp [flipSupp]
  have m1 : Gc.node d ∈ Gc.flipSupp d := by simp [flipSupp, fa1]
  have m3 : Gc.edge d ∈ Gc.flipSupp d := by simp [flipSupp, fed]
  have m4 : Gc.node (Gc.edge d) ∈ Gc.flipSupp d := by simp [flipSupp, fb1]
  have q1 : Gm.fa1 (E d) = E (Gc.fa1 d) := (hN d (hoff _ m0)).symm
  have q2 : Gm.fa2 (E d) = E (Gc.fa2 d) := by
    show Gm.node (Gm.node (E d)) = E (Gc.node (Gc.node d))
    rw [← hN _ (hoff _ m0)]
    exact (hN _ (hoff _ m1)).symm
  have q3 : Gm.fed (E d) = E (Gc.fed d) := (hEd d).symm
  have q4 : Gm.fb1 (E d) = E (Gc.fb1 d) := by
    show Gm.node (Gm.edge (E d)) = E (Gc.node (Gc.edge d))
    rw [← hEd d]
    exact (hN _ (hoff _ m3)).symm
  have q5 : Gm.fb2 (E d) = E (Gc.fb2 d) := by
    show Gm.node (Gm.node (Gm.edge (E d))) = E (Gc.node (Gc.node (Gc.edge d)))
    rw [← hEd d, ← hN _ (hoff _ m3)]
    exact (hN _ (hoff _ m4)).symm
  simp [flipSupp, q1, q2, q3, q4, q5]

/-- **Apartness of two flips in the minimal counter-example.** -/
theorem embed_flipApart (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {d₁ d₂ : Dc}
    (hoff₁ : ∀ x ∈ Gc.flipSupp d₁, x ∉ rc) (hoff₂ : ∀ x ∈ Gc.flipSupp d₂, x ∉ rc)
    (ha : Gc.FlipApart d₁ d₂) :
    Gm.FlipApart (embed Gc Gm rc h d₁) (embed Gc Gm rc h d₂) := by
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  set E := embed Gc Gm rc h with hE
  intro x hx y hy
  rw [embed_flipSupp hemb hmin hpre hoff₂] at hx
  rw [embed_flipSupp hemb hmin hpre hoff₁] at hy
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
  intro e
  exact ha x' hx' y' hy'
    (embed_inj hemb hplanm hplainm hmin.bridgeless hmin.connected hcubm hmin.birkhoffRings
      hmin.pentagonal hpre (hoff₂ _ hx') (hoff₁ _ hy') e)

/-- **Flip twice, then contract, with apartness and face separation on the configuration.** -/
theorem not_embed_reducible_flip2_chord_apart [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {d₁ d₂ : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (d₁ :: d₂ :: cc), x ∉ rc)
    (hoff₁ : ∀ x ∈ Gc.flipSupp d₁, x ∉ rc) (hoff₂ : ∀ x ∈ Gc.flipSupp d₂, x ∉ rc)
    (hdc₁ : d₁ ∉ Gc.insertE (d₂ :: cc)) (hdc₂ : d₂ ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length)
    (hsp₁ : Gc.Sparse (Gc.insertE [d₁])) (hsp₂ : Gc.Sparse (Gc.insertE [d₂]))
    (ha : Gc.FlipApart d₁ d₂)
    (hab₁ : ¬ Gm.CFace (embed Gc Gm rc h (Gc.node d₁)) (embed Gc Gm rc h (Gc.node (Gc.edge d₁))))
    (hab₂ : ¬ Gm.CFace (embed Gc Gm rc h (Gc.node d₂)) (embed Gc Gm rc h (Gc.node (Gc.edge d₂))))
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
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False :=
  not_embed_reducible_flip2_chord_core hemb hmin hpre hoff hdc₁ hdc₂ hne1 hsp₁ hsp₂
    (embed_flipApart hemb hmin hpre hoff₁ hoff₂ ha) hab₁ hab₂ hnoring hcocl

end

end Hypermap
end FourColor
