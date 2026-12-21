-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Lean632.LiftTransfer

/-!
# Ring faces that stay apart (Lemma A, inner distance at most three)

Two ring faces of a configuration that are both adjacent to one kernel face
("inner distance two"), or adjacent to two adjacent kernel faces ("inner
distance three"), are never sent to the same face of a minimal
counter-example, unless they are the same face of the configuration.

* distance two: the kernel face maps bijectively onto its image, and two faces
  of a minimal counter-example share at most one edge (the port's
  `double_dart`);
* distance three: a face adjacent to both faces of an edge of a minimal
  counter-example is one of the two faces at the ends of that edge (the port's
  `fcard_adj_adj`), and each of those is the image of a face of the
  configuration adjacent to both kernel faces, which brings us back to
  distance two.

`LiftLinkA` is `LiftLink` with this exclusion, and `NoLongLiftA` the matching
weaker no-long-lift condition; `contractRing_le_four_A` is
`contractRing_le_four` for it.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm

/-! ### Facts about one map -/

section Local

variable {D : Type*} {G : Hypermap D}

theorem cface_faceInv_right (x : D) : G.CFace x (G.face⁻¹ x) :=
  show SameCycle G.face x (G.face.symm x) from sameCycle_symm_apply_right.mpr SameCycle.rfl

theorem cface_faceInv_left (x : D) : G.CFace (G.face⁻¹ x) x :=
  (cface_faceInv_right x).symm

/-- A dart is adjacent to its N-link. -/
theorem adj_node_self (hplain : G.Plain) (y : D) : G.Adj y (G.node y) := by
  refine ⟨G.face⁻¹ y, cface_faceInv_right y, ?_⟩
  show G.CFace (G.edge (G.face⁻¹ y)) (G.node y)
  rw [faceInv_eq, hplain.edge_edge]

/-- The E-link of a dart on a cubic node is adjacent to its N-link. -/
theorem adj_edge_node (y : D) (h3 : G.node (G.node (G.node y)) = y) :
    G.Adj (G.edge y) (G.node y) := by
  have hinv : G.node⁻¹ y = G.node (G.node y) := Equiv.Perm.inv_eq_iff_eq.mpr h3.symm
  refine ⟨G.node (G.node y), ?_, ?_⟩
  · rw [← hinv, nodeInv_eq]
    exact G.cface_face _
  · show G.CFace (G.edge (G.node (G.node y))) (G.node y)
    rw [← faceInv_eq]
    exact cface_faceInv_left _

/-- A set meeting exactly two faces, two of whose darts are in different faces,
has every dart in one of those two faces. -/
theorem faceCard_two_cases [Finite D] {A : D → Prop} {z₁ z₂ w : D}
    (hc : G.faceCard A = 2) (h₁ : A z₁) (h₂ : A z₂) (hne : ¬ G.CFace z₁ z₂) (hw : A w) :
    G.CFace w z₁ ∨ G.CFace w z₂ := by
  classical
  have hne' : (Quotient.mk (SameCycle.setoid G.face) z₁ : Quotient (SameCycle.setoid G.face))
      ≠ Quotient.mk (SameCycle.setoid G.face) z₂ := fun h => hne (Quotient.exact h)
  have hsub : ({Quotient.mk (SameCycle.setoid G.face) z₁,
      Quotient.mk (SameCycle.setoid G.face) z₂} : Set (Quotient (SameCycle.setoid G.face)))
      ⊆ Quotient.mk (SameCycle.setoid G.face) '' {x | A x} := by
    rintro c (rfl | rfl)
    · exact ⟨z₁, h₁, rfl⟩
    · exact ⟨z₂, h₂, rfl⟩
  have hcard : (Quotient.mk (SameCycle.setoid G.face) '' {x | A x}).ncard = 2 := hc
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_pair hne', hcard]) (Set.toFinite _)
  have hwm : Quotient.mk (SameCycle.setoid G.face) w ∈
      ({Quotient.mk (SameCycle.setoid G.face) z₁,
        Quotient.mk (SameCycle.setoid G.face) z₂} : Set (Quotient (SameCycle.setoid G.face))) :=
    heq ▸ ⟨w, hw, rfl⟩
  rcases hwm with h | h
  · exact Or.inl (Quotient.exact h)
  · exact Or.inr (Quotient.exact h)

/-- **A face adjacent to both faces of an edge is one of the two faces at its
ends.**  (In a minimal counter-example every triangle bounds a node.) -/
theorem adj_both_ends [Finite D] (hmin : G.MinimalCounterExample) (hB : G.BirkhoffRings)
    {x w : D} (h1 : G.Adj x w) (h2 : G.Adj (G.edge x) w) :
    G.CFace w (G.node x) ∨ G.CFace w (G.node (G.edge x)) := by
  classical
  have hplan := hmin.planar
  have hplain := hmin.plain
  have hbridge := hmin.bridgeless
  have hcubic := hmin.cubic
  have hc := fcard_adj_adj hmin hB (x := x) (y := G.edge x)
    (Rlink.adj (show G.CFace (G.edge x) (G.edge x) from SameCycle.refl _ _))
  have hn3 : ∀ y, G.node (G.node (G.node y)) = y := hcubic.node_node_node
  have hz₁ : G.Adj (G.edge x) (G.node x) ∧ G.Adj x (G.node x) :=
    ⟨adj_edge_node x (hn3 x), adj_node_self hplain x⟩
  have hz₂ : G.Adj (G.edge x) (G.node (G.edge x)) ∧ G.Adj x (G.node (G.edge x)) := by
    refine ⟨adj_node_self hplain _, ?_⟩
    have := adj_edge_node (G.edge x) (hn3 (G.edge x))
    rwa [hplain.edge_edge] at this
  refine faceCard_two_cases hc hz₁ hz₂ ?_ ⟨h2, h1⟩
  intro hcf
  -- the two end faces both meet the face of `x`, along `face⁻¹ x` and `face x`
  have e1 : G.edge (G.face⁻¹ x) = G.node x := by rw [faceInv_eq, hplain.edge_edge]
  have hfx : G.face x = G.node (G.node (G.edge x)) := by
    have h := nodeInv_eq G (G.edge x)
    rw [hplain.edge_edge, hcubic.nodeInv_eq] at h
    exact h.symm
  have e2 : G.CFace (G.edge (G.face x)) (G.node (G.edge x)) := by
    rw [hfx, ← faceInv_eq]
    exact cface_faceInv_left _
  have hff : G.CFace (G.face⁻¹ x) (G.face x) :=
    (cface_faceInv_left _).trans (G.cface_face x)
  have heq := double_dart hplan hplain hbridge hcubic hB hff (by rw [e1]; exact hcf.trans e2.symm)
  have h2x : G.face (G.face x) = x := by
    rw [← heq]; simp
  have hper : Function.IsPeriodicPt G.face 2 x := h2x
  have hle : G.arity x ≤ 2 := hper.minimalPeriod_le (by norm_num)
  have := four_lt_arity hmin hB x
  omega

end Local

/-! ### Near ring faces -/

section Defs

variable {D : Type*} (G : Hypermap D)

/-- `a` and `b` are at inner distance at most three: both adjacent to one
kernel face, or adjacent to the two faces of an edge between kernel faces. -/
def Near (r : List D) (a b : D) : Prop :=
  (∃ u, G.Kernel r u ∧ G.Adj u a ∧ G.Adj u b) ∨
    (∃ u, G.Kernel r u ∧ G.Kernel r (G.edge u) ∧ G.Adj u a ∧ G.Adj (G.edge u) b)

/-- `a` and `b` are on the same face, or on two ring faces that are not near. -/
def LiftLinkA (r : List D) (a b : D) : Prop :=
  G.CFace a b ∨ (G.Fband r a ∧ G.Fband r b ∧ ¬ G.Near r a b)

/-- `NoLongLift` with the finer links of `LiftLinkA`. -/
def NoLongLiftA (r cc : List D) : Prop :=
  ∀ y₁ y₂ y₃ y₄ : D, y₁ ∈ G.insertE cc → y₂ ∈ G.insertE cc → y₃ ∈ G.insertE cc →
    y₄ ∈ G.insertE cc → y₂ ≠ G.edge y₁ → y₃ ≠ G.edge y₂ → y₄ ≠ G.edge y₃ →
    G.LiftLinkA r (G.edge y₁) y₂ → G.LiftLinkA r (G.edge y₂) y₃ →
    G.LiftLinkA r (G.edge y₃) y₄ → G.Simple [y₁, y₂, y₃, y₄, G.edge y₄] → False

/-- The finer condition is weaker. -/
theorem NoLongLift.noLongLiftA {r cc : List D} (h : G.NoLongLift r cc) : G.NoLongLiftA r cc := by
  intro y₁ y₂ y₃ y₄ h₁ h₂ h₃ h₄ n₁ n₂ n₃ l₁ l₂ l₃ hs
  have up : ∀ {a b : D}, G.LiftLinkA r a b → G.LiftLink r a b := by
    rintro a b (h | ⟨ha, hb, -⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ha, hb⟩
  exact h y₁ y₂ y₃ y₄ h₁ h₂ h₃ h₄ n₁ n₂ n₃ (up l₁) (up l₂) (up l₃) hs

end Defs

/-! ### Through the embedding -/

section Transfer

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- The embedding preserves adjacency. -/
theorem adj_embed (hemb : Gc.Embeddable rc) (hplainm : Gm.Plain) (hcubm : Gm.Cubic)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
    (hinj : Function.Injective (embdd Gc Gm rc h)) {p q : Dc} (hpq : Gc.Adj p q) :
    Gm.Adj (embed Gc Gm rc h p) (embed Gc Gm rc h q) := by
  obtain ⟨z, hpz, hzq⟩ := hpq
  refine ⟨embed Gc Gm rc h z, cface_embed hemb hplainm hcubm hpre hinj hpz, ?_⟩
  show Gm.CFace (Gm.edge (embed Gc Gm rc h z)) (embed Gc Gm rc h q)
  rw [← embedE hemb hplainm hcubm hpre]
  exact cface_embed hemb hplainm hcubm hpre hinj hzq

variable (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
  (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
include hemb hmin hpre

/-- Two darts of a kernel face whose E-links land in one face are equal. -/
theorem eq_of_embed_edge_cface {u₁ u₂ : Dc} (hk : Gc.Kernel rc u₁) (hf : Gc.CFace u₁ u₂)
    (hm : Gm.CFace (embed Gc Gm rc h (Gc.edge u₁)) (embed Gc Gm rc h (Gc.edge u₂))) :
    u₁ = u₂ := by
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hbridgem : Gm.Bridgeless := hmin.bridgeless
  have hconnm : Gm.Connected := hmin.connected
  have hBm : Gm.BirkhoffRings := hmin.birkhoffRings
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hpentm : Gm.Pentagonal := hmin.pentagonal
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
  have hk2 : Gc.Kernel rc u₂ := (Kernel.congr hf).mp hk
  rw [embedE hemb hplainm hcubm hpre, embedE hemb hplainm hcubm hpre] at hm
  have heq := double_dart hplanm hplainm hbridgem hcubm hBm
    (cface_embed hemb hplainm hcubm hpre hinj hf) hm
  exact embed_inj hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
    (not_mem_of_kernel hk) (not_mem_of_kernel hk2) heq

/-- **Lemma A, distance two.** -/
theorem cface_of_near2 {u a b : Dc} (hk : Gc.Kernel rc u) (ha : Gc.Adj u a) (hb : Gc.Adj u b)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b)) : Gc.CFace a b := by
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hmin.planar hplainm hmin.bridgeless hmin.connected hcubm hmin.birkhoffRings
      hmin.pentagonal hpre
  obtain ⟨z₁, hz₁, hr₁⟩ := ha
  obtain ⟨z₂, hz₂, hr₂⟩ := hb
  have hk1 : Gc.Kernel rc z₁ := (Kernel.congr hz₁).mp hk
  have he := eq_of_embed_edge_cface hemb hmin hpre hk1 (hz₁.symm.trans hz₂)
    ((cface_embed hemb hplainm hcubm hpre hinj hr₁).trans
      (hab.trans (cface_embed hemb hplainm hcubm hpre hinj hr₂).symm))
  subst he
  exact (show Gc.CFace (Gc.edge z₁) a from hr₁).symm.trans hr₂

/-- Lemma A, distance three, when the common face is at the node of `u`. -/
theorem cface_of_near3_case {u a b : Dc} (hku : Gc.Kernel rc u)
    (hkv : Gc.Kernel rc (Gc.edge u)) (ha : Gc.Adj u a) (hb : Gc.Adj (Gc.edge u) b)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b))
    (hcase : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h (Gc.node u))) :
    Gc.CFace a b := by
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  have hqc : Gc.Quasicubic rc := hemb.base.base.base.base.quasicubic
  have h3 : Gc.node (Gc.node (Gc.node u)) = u := hqc.node_node_node (not_mem_of_kernel hku)
  have hac := cface_of_near2 hemb hmin hpre hku ha (adj_node_self hplainc u) hcase
  have hbc := cface_of_near2 hemb hmin hpre hkv hb (adj_edge_node u h3) (hab.symm.trans hcase)
  exact hac.trans hbc.symm

/-- **Lemma A, distance three.** -/
theorem cface_of_near3 {u a b : Dc} (hku : Gc.Kernel rc u)
    (hkv : Gc.Kernel rc (Gc.edge u)) (ha : Gc.Adj u a) (hb : Gc.Adj (Gc.edge u) b)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b)) : Gc.CFace a b := by
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hmin.planar hplainm hmin.bridgeless hmin.connected hcubm hmin.birkhoffRings
      hmin.pentagonal hpre
  have h1 : Gm.Adj (embed Gc Gm rc h u) (embed Gc Gm rc h a) :=
    adj_embed hemb hplainm hcubm hpre hinj ha
  have h2 : Gm.Adj (Gm.edge (embed Gc Gm rc h u)) (embed Gc Gm rc h a) := by
    rw [← embedE hemb hplainm hcubm hpre]
    exact (adj_congr_right hab.symm _).mp (adj_embed hemb hplainm hcubm hpre hinj hb)
  rcases adj_both_ends hmin hmin.birkhoffRings h1 h2 with hc | hc
  · rw [← embedN hemb hplainm hcubm hpre (not_mem_of_kernel hku)] at hc
    exact cface_of_near3_case hemb hmin hpre hku hkv ha hb hab hc
  · rw [← embedE hemb hplainm hcubm hpre,
      ← embedN hemb hplainm hcubm hpre (not_mem_of_kernel hkv)] at hc
    have hku' : Gc.Kernel rc (Gc.edge (Gc.edge u)) := by rw [hplainc.edge_edge]; exact hku
    have ha' : Gc.Adj (Gc.edge (Gc.edge u)) a := by rw [hplainc.edge_edge]; exact ha
    exact (cface_of_near3_case hemb hmin hpre hkv hku' hb ha' hab.symm
      (hab.symm.trans hc)).symm

/-- **Lemma A**: near faces of the configuration with a common image are the
same face. -/
theorem cface_of_near {a b : Dc} (hn : Gc.Near rc a b)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b)) : Gc.CFace a b := by
  rcases hn with ⟨u, hk, ha, hb⟩ | ⟨u, hku, hkv, ha, hb⟩
  · exact cface_of_near2 hemb hmin hpre hk ha hb hab
  · exact cface_of_near3 hemb hmin hpre hku hkv ha hb hab

/-- Lifting a link through the embedding, with near ring faces kept apart. -/
theorem liftLinkA_of_embed {a b : Dc} (ha : a ∉ rc) (hb : b ∉ rc)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b)) : Gc.LiftLinkA rc a b := by
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hmin.planar hplainm hmin.bridgeless hmin.connected hcubm hmin.birkhoffRings
      hmin.pentagonal hpre
  by_cases hc : Gc.CFace a b
  · exact Or.inl hc
  rcases liftLink_of_embed hemb hmin.planar hplainm hmin.bridgeless hmin.connected hcubm
      hmin.birkhoffRings hmin.pentagonal hpre hinj ha hb hab with h' | ⟨hra, hrb⟩
  · exact absurd h' hc
  · exact Or.inr ⟨hra, hrb, fun hn => hc (cface_of_near hemb hmin hpre hn hab)⟩

end Transfer

end Hypermap
end FourColor
