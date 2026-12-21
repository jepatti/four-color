import FourColor.Embed
import FourColor.Lean632.ShortContract

/-!
# Short contract rings from a configuration-side condition

A contract ring of the image contract in a minimal counter-example `Gm` is a
face-simple cycle all of whose E-links but one are contracted.  If it had five
darts or more, its first four contracted darts would lift to darts
`y₁ … y₄` of the configuration's contract, consecutive ones linked through a
common face or through two (possibly different) ring faces, and with
`y₁, …, y₄, edge y₄` on pairwise distinct faces.  `NoLongLift` says no such
lift exists; it is checked on the configuration.  Ring faces of the
configuration may coincide in `Gm`, which is why the link is only up to the
ring ("all ring faces merged").
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm

section Defs
variable {D : Type*} (G : Hypermap D)

/-- `a` and `b` are on the same face, or both on faces of the ring `r`. -/
def LiftLink (r : List D) (a b : D) : Prop := G.CFace a b ∨ (G.Fband r a ∧ G.Fband r b)

/-- No four contracted darts form a lifted path: consecutive ones linked up to
the ring, not E-partners, and `y₁ … y₄, edge y₄` on pairwise distinct faces. -/
def NoLongLift (r cc : List D) : Prop :=
  ∀ y₁ y₂ y₃ y₄ : D, y₁ ∈ G.insertE cc → y₂ ∈ G.insertE cc → y₃ ∈ G.insertE cc →
    y₄ ∈ G.insertE cc → y₂ ≠ G.edge y₁ → y₃ ≠ G.edge y₂ → y₄ ≠ G.edge y₃ →
    G.LiftLink r (G.edge y₁) y₂ → G.LiftLink r (G.edge y₂) y₃ →
    G.LiftLink r (G.edge y₃) y₄ → G.Simple [y₁, y₂, y₃, y₄, G.edge y₄] → False

end Defs

section Transfer

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- Lifting a link through the embedding: a face shared in `Gm` is shared in
the configuration unless both darts lie on ring faces. -/
theorem liftLink_of_embed (hemb : Gc.Embeddable rc) (hplanm : Gm.Planar)
    (hplainm : Gm.Plain) (hbridgem : Gm.Bridgeless) (hconnm : Gm.Connected)
    (hcubm : Gm.Cubic) (hBm : Gm.BirkhoffRings) (hpentm : Gm.Pentagonal)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
    (hinj : Function.Injective (embdd Gc Gm rc h)) {a b : Dc} (ha : a ∉ rc) (hb : b ∉ rc)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b)) : Gc.LiftLink rc a b := by
  classical
  by_cases hka : Gc.Kernel rc a
  · exact Or.inl ((cface_embed_iff hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm
      hpre hinj hka hb).mp hab)
  by_cases hkb : Gc.Kernel rc b
  · exact Or.inl ((cface_embed_iff hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm
      hpre hinj hkb ha).mp hab.symm).symm
  exact Or.inr ⟨not_not.mp hka, not_not.mp hkb⟩

/-- **Contract rings of the image of a contract with no long lift have at most
four darts.** -/
theorem contractRing_le_four (hemb : Gc.Embeddable rc) (hplanm : Gm.Planar)
    (hplainm : Gm.Plain) (hbridgem : Gm.Bridgeless) (hconnm : Gm.Connected)
    (hcubm : Gm.Cubic) (hBm : Gm.BirkhoffRings) (hpentm : Gm.Pentagonal)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
    (hinj : Function.Injective (embdd Gc Gm rc h)) {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc) (hnl : Gc.NoLongLift rc cc) {q : List Dm}
    (hcr : Gm.ContractRing (cc.map (embed Gc Gm rc h)) q) : q.length ≤ 4 := by
  classical
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  by_contra hlen
  obtain ⟨x, z₁, z₂, z₃, z₄, rest, rfl⟩ :
      ∃ x z₁ z₂ z₃ z₄ rest, q = x :: z₁ :: z₂ :: z₃ :: z₄ :: rest := by
    match q, hlen with
    | x :: z₁ :: z₂ :: z₃ :: z₄ :: rest, _ => exact ⟨x, z₁, z₂, z₃, z₄, rest, rfl⟩
    | [], hl | [_], hl | [_, _], hl | [_, _, _], hl | [_, _, _, _], hl =>
      exact absurd (by simp) hl
  obtain ⟨⟨hchain, hclose⟩, hsimp⟩ := hcr.scycle
  simp only [List.isChain_cons_cons] at hchain
  obtain ⟨-, h12, h23, h34, hrest⟩ := hchain
  -- the dart after `z₄`
  set w := rest.headD x with hw
  have h4w : Gm.Rlink z₄ w := by
    cases rest with
    | nil =>
      exact hclose z₄ (by simp) x (by simp)
    | cons r0 rest' =>
      exact (List.isChain_cons_cons.mp hrest).1
  -- faces of z₁ … z₄ and w are pairwise distinct
  simp only [Simple, List.pairwise_cons, List.mem_cons] at hsimp
  obtain ⟨hx, h1, h2, h3, h4, -⟩ := hsimp
  have hwx : w = x ∨ w ∈ rest := by
    cases rest with
    | nil => exact Or.inl rfl
    | cons r0 rest' => exact Or.inr (by simp [hw])
  have hzw : ∀ z, (z = z₁ ∨ z = z₂ ∨ z = z₃ ∨ z = z₄) → ¬ Gm.CFace z w := by
    intro z hz hc
    rcases hwx with hwx | hwx
    · rw [hwx] at hc
      rcases hz with rfl | rfl | rfl | rfl
      · exact hx z (by simp) hc.symm
      · exact hx z (by simp) hc.symm
      · exact hx z (by simp) hc.symm
      · exact hx z (by simp) hc.symm
    · rcases hz with rfl | rfl | rfl | rfl
      · exact h1 w (by simp [hwx]) hc
      · exact h2 w (by simp [hwx]) hc
      · exact h3 w (by simp [hwx]) hc
      · exact h4 w (by simp [hwx]) hc
  -- lift the four contracted darts
  have hlift : ∀ z, z ∈ (x :: z₁ :: z₂ :: z₃ :: z₄ :: rest).tail →
      ∃ y ∈ Gc.insertE cc, embed Gc Gm rc h y = z := by
    intro z hz
    have hm := hcr.tail_mem z hz
    rw [insertE_map_embed hemb hplainm hcubm hpre] at hm
    exact List.mem_map.mp hm
  obtain ⟨y₁, hy₁, rfl⟩ := hlift z₁ (by simp)
  obtain ⟨y₂, hy₂, rfl⟩ := hlift z₂ (by simp)
  obtain ⟨y₃, hy₃, rfl⟩ := hlift z₃ (by simp)
  obtain ⟨y₄, hy₄, rfl⟩ := hlift z₄ (by simp)
  have hE : ∀ y, embed Gc Gm rc h (Gc.edge y) = Gm.edge (embed Gc Gm rc h y) :=
    embedE hemb hplainm hcubm hpre
  have hedge : ∀ y ∈ Gc.insertE cc, Gc.edge y ∈ Gc.insertE cc := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := (mem_insertE hplainc).mp hy
    exact (mem_insertE hplainc).mpr ⟨u, hu, sameCycle_apply_left.mpr hyu⟩
  have hlk := fun {a b : Dc} (ha : a ∈ Gc.insertE cc) (hb : b ∈ Gc.insertE cc) =>
    liftLink_of_embed (a := a) (b := b) hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm
      hpre hinj (hoff a ha) (hoff b hb)
  have hcf : ∀ {a b : Dc}, Gc.CFace a b →
      Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b) :=
    fun hab => cface_embed hemb hplainm hcubm hpre hinj hab
  -- E-partners: `y_{i+1} = edge y_i` would put `y_i` on the face after `y_{i+1}`
  have hne : ∀ {a b : Dc} {c : Dm}, Gm.Rlink (embed Gc Gm rc h b) c →
      ¬ Gm.CFace (embed Gc Gm rc h a) c → b ≠ Gc.edge a := by
    intro a b c hbc hac hba
    apply hac
    have : Gm.edge (embed Gc Gm rc h b) = embed Gc Gm rc h a := by
      rw [← hE, hba, hplainc.edge_edge]
    rw [Rlink, this] at hbc
    exact hbc
  refine hnl y₁ y₂ y₃ y₄ hy₁ hy₂ hy₃ hy₄
    (hne h23 (h1 _ (by simp))) (hne h34 (h2 _ (by simp)))
    (hne h4w (hzw _ (by simp))) ?_ ?_ ?_ ?_
  · exact hlk (hedge _ hy₁) hy₂ (by rw [hE]; exact h12)
  · exact hlk (hedge _ hy₂) hy₃ (by rw [hE]; exact h23)
  · exact hlk (hedge _ hy₃) hy₄ (by rw [hE]; exact h34)
  · -- the five faces are distinct in the configuration since they are in `Gm`
    have h4e : ∀ z, (z = embed Gc Gm rc h y₁ ∨ z = embed Gc Gm rc h y₂ ∨
        z = embed Gc Gm rc h y₃ ∨ z = embed Gc Gm rc h y₄) →
        ¬ Gm.CFace z (embed Gc Gm rc h (Gc.edge y₄)) := by
      intro z hz hc
      rw [hE] at hc
      exact hzw z hz (hc.trans h4w)
    simp only [Simple, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨⟨fun hc => h1 _ (by simp) (hcf hc), fun hc => h1 _ (by simp) (hcf hc),
        fun hc => h1 _ (by simp) (hcf hc), fun hc => h4e _ (by simp) (hcf hc)⟩,
      ⟨fun hc => h2 _ (by simp) (hcf hc), fun hc => h2 _ (by simp) (hcf hc),
        fun hc => h4e _ (by simp) (hcf hc)⟩,
      ⟨fun hc => h3 _ (by simp) (hcf hc), fun hc => h4e _ (by simp) (hcf hc)⟩,
      ⟨fun hc => h4e _ (by simp) (hcf hc), fun _ hf => hf.elim⟩⟩

end Transfer

end Hypermap
end FourColor
