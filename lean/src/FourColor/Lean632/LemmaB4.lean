-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Lean632.EmbedLiftA
import FourColor.Lean632.FiveRing
import FourColor.Lean632.NearFour
import FourColor.Lean632.LemmaB

/-!
# Lemma B with the links of Lemma A to distance four (`NearFour`)

A copy of `LemmaB` with `LiftLinkA` replaced by `LiftLinkA4` (names suffixed ₄).

## Lemma B: contracts whose lifted paths have four darts

`NoLongLiftA` rules out every lifted path of four contracted darts, which
bounds contract rings by four darts.  `NoLongLiftB₄` allows four-dart paths but
asks two things instead:

* no lifted path of five contracted darts (so a contract ring has at most five
  darts), and
* no four-dart path has an *apex choice*: a dart `bᵢ` at one end of each
  contracted edge (`node yᵢ` or `node (edge yᵢ)`) such that the `bᵢ` may all lie
  on one face of the target (pairwise `LiftLinkA4`) and none lies on a face of
  the path.

A five-dart contract ring of a minimal counter-example is the ring of
neighbours of one face `y₀` (`five_ring_center`); each of its four contracted
edges then has `y₀` at one end (`adj_both_ends`), and lifting those ends gives
an apex choice.  So `NoLongLiftB₄` bounds contract rings by four darts as well
(`contractRing_le_four_B₄`), and the rest is `EmbedLiftA` again.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm
open private edge_mem_insertE from FourColor.Embed

section Defs
variable {D : Type*} (G : Hypermap D)

/-- `b` is at one end of the edge of `y`. -/
def Apex₄ (y b : D) : Prop := b = G.node y ∨ b = G.node (G.edge y)

/-- No five contracted darts form a lifted path. -/
def NoLongLift5A₄ (r cc : List D) : Prop :=
  ∀ y₁ y₂ y₃ y₄ y₅ : D, y₁ ∈ G.insertE cc → y₂ ∈ G.insertE cc → y₃ ∈ G.insertE cc →
    y₄ ∈ G.insertE cc → y₅ ∈ G.insertE cc →
    y₂ ≠ G.edge y₁ → y₃ ≠ G.edge y₂ → y₄ ≠ G.edge y₃ → y₅ ≠ G.edge y₄ →
    G.LiftLinkA4 r (G.edge y₁) y₂ → G.LiftLinkA4 r (G.edge y₂) y₃ →
    G.LiftLinkA4 r (G.edge y₃) y₄ → G.LiftLinkA4 r (G.edge y₄) y₅ →
    G.Simple [y₁, y₂, y₃, y₄, y₅, G.edge y₅] → False

/-- No four-dart lifted path has an apex choice. -/
def NoApexRing₄ (r cc : List D) : Prop :=
  ∀ y₁ y₂ y₃ y₄ : D, y₁ ∈ G.insertE cc → y₂ ∈ G.insertE cc → y₃ ∈ G.insertE cc →
    y₄ ∈ G.insertE cc → y₂ ≠ G.edge y₁ → y₃ ≠ G.edge y₂ → y₄ ≠ G.edge y₃ →
    G.LiftLinkA4 r (G.edge y₁) y₂ → G.LiftLinkA4 r (G.edge y₂) y₃ →
    G.LiftLinkA4 r (G.edge y₃) y₄ → G.Simple [y₁, y₂, y₃, y₄, G.edge y₄] →
    ∀ b₁ b₂ b₃ b₄ : D, G.Apex₄ y₁ b₁ → G.Apex₄ y₂ b₂ → G.Apex₄ y₃ b₃ → G.Apex₄ y₄ b₄ →
    (∀ a ∈ [b₁, b₂, b₃, b₄], ∀ b ∈ [b₁, b₂, b₃, b₄], G.LiftLinkA4 r a b) →
    (∀ a ∈ [b₁, b₂, b₃, b₄], ∀ y ∈ [y₁, y₂, y₃, y₄, G.edge y₄], ¬ G.CFace a y) → False

/-- The contract condition of Lemma B. -/
def NoLongLiftB₄ (r cc : List D) : Prop := G.NoLongLift5A₄ r cc ∧ G.NoApexRing₄ r cc

end Defs

section Transfer

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

omit [Finite Dc] [Finite Dm] in
/-- Face-simplicity pulls back along a map that preserves faces. -/
theorem simple_of_map₄ (f : Dc → Dm) (hf : ∀ {a b : Dc}, Gc.CFace a b → Gm.CFace (f a) (f b))
    {l : List Dc} (hl : Gm.Simple (l.map f)) : Gc.Simple l :=
  List.Pairwise.of_map f (fun _ _ hab hc => hab (hf hc)) hl

omit [Finite Dm] in
/-- Replacing the last entry of a simple list by a dart on the same face. -/
theorem simple_replace_last₄ {l : List Dm} {u w : Dm} (hs : Gm.Simple (l ++ [w]))
    (huw : Gm.CFace u w) : Gm.Simple (l ++ [u]) := by
  unfold Simple at hs ⊢
  rw [List.pairwise_append] at hs ⊢
  refine ⟨hs.1, by simp, fun a ha b hb hc => ?_⟩
  rw [List.mem_singleton] at hb
  subst hb
  exact hs.2.2 a ha w (by simp) (hc.trans huw)

variable (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
  (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
include hemb hmin hpre

/-- **Contract rings of a contract with no five-dart lifted path have at most
five darts.** -/
theorem contractRing_le_five_B₄ {cc : List Dc} (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc)
    (hnl : Gc.NoLongLift5A₄ rc cc) {q : List Dm}
    (hcr : Gm.ContractRing (cc.map (embed Gc Gm rc h)) q) : q.length ≤ 5 := by
  classical
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hmin.planar hplainm hmin.bridgeless hmin.connected hcubm hmin.birkhoffRings
      hmin.pentagonal hpre
  by_contra hlen
  obtain ⟨x, z₁, z₂, z₃, z₄, z₅, rest, rfl⟩ :
      ∃ x z₁ z₂ z₃ z₄ z₅ rest, q = x :: z₁ :: z₂ :: z₃ :: z₄ :: z₅ :: rest := by
    match q, hlen with
    | x :: z₁ :: z₂ :: z₃ :: z₄ :: z₅ :: rest, _ => exact ⟨x, z₁, z₂, z₃, z₄, z₅, rest, rfl⟩
    | [], hl | [_], hl | [_, _], hl | [_, _, _], hl | [_, _, _, _], hl | [_, _, _, _, _], hl =>
      exact absurd (by simp) hl
  obtain ⟨⟨hchain, hclose⟩, hsimp⟩ := hcr.scycle
  simp only [List.isChain_cons_cons] at hchain
  obtain ⟨-, h12, h23, h34, h45, hrest⟩ := hchain
  set w := rest.headD x with hw
  have h5w : Gm.Rlink z₅ w := by
    cases rest with
    | nil => exact hclose z₅ (by simp) x (by simp)
    | cons r0 rest' => exact (List.isChain_cons_cons.mp hrest).1
  have hS : Gm.Simple [z₁, z₂, z₃, z₄, z₅, w] := by
    cases rest with
    | nil =>
      have := ((List.rotate_perm (x :: z₁ :: z₂ :: z₃ :: z₄ :: z₅ :: []) 1).pairwise_iff
        (R := fun a b => ¬ Gm.CFace a b) (by intro a b hn hc; exact hn hc.symm)).mpr hsimp
      exact this
    | cons r0 rest' =>
      refine List.Pairwise.sublist ?_ hsimp
      exact List.Sublist.cons x (List.Sublist.cons_cons z₁ (List.Sublist.cons_cons z₂
        (List.Sublist.cons_cons z₃ (List.Sublist.cons_cons z₄ (List.Sublist.cons_cons z₅
          (List.Sublist.cons_cons r0 (List.nil_sublist rest')))))))
  have hp := List.pairwise_iff_getElem.mp hS
  have hlift : ∀ z, z ∈ (x :: z₁ :: z₂ :: z₃ :: z₄ :: z₅ :: rest).tail →
      ∃ y ∈ Gc.insertE cc, embed Gc Gm rc h y = z := by
    intro z hz
    have hm := hcr.tail_mem z hz
    rw [insertE_map_embed hemb hplainm hcubm hpre] at hm
    exact List.mem_map.mp hm
  obtain ⟨y₁, hy₁, rfl⟩ := hlift z₁ (by simp)
  obtain ⟨y₂, hy₂, rfl⟩ := hlift z₂ (by simp)
  obtain ⟨y₃, hy₃, rfl⟩ := hlift z₃ (by simp)
  obtain ⟨y₄, hy₄, rfl⟩ := hlift z₄ (by simp)
  obtain ⟨y₅, hy₅, rfl⟩ := hlift z₅ (by simp)
  have hE : ∀ y, embed Gc Gm rc h (Gc.edge y) = Gm.edge (embed Gc Gm rc h y) :=
    embedE hemb hplainm hcubm hpre
  have hedge : ∀ y ∈ Gc.insertE cc, Gc.edge y ∈ Gc.insertE cc := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := (mem_insertE hplainc).mp hy
    exact (mem_insertE hplainc).mpr ⟨u, hu, sameCycle_apply_left.mpr hyu⟩
  have hlk := fun {a b : Dc} (ha : a ∈ Gc.insertE cc) (hb : b ∈ Gc.insertE cc) =>
    liftLinkA4_of_embed (a := a) (b := b) hemb hmin hpre (hoff a ha) (hoff b hb)
  have hcf : ∀ {a b : Dc}, Gc.CFace a b →
      Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b) :=
    fun hab => cface_embed hemb hplainm hcubm hpre hinj hab
  have hne : ∀ {a b : Dc} {c : Dm}, Gm.Rlink (embed Gc Gm rc h b) c →
      ¬ Gm.CFace (embed Gc Gm rc h a) c → b ≠ Gc.edge a := by
    intro a b c hbc hac hba
    apply hac
    have : Gm.edge (embed Gc Gm rc h b) = embed Gc Gm rc h a := by
      rw [← hE, hba, hplainc.edge_edge]
    rw [Rlink, this] at hbc
    exact hbc
  refine hnl y₁ y₂ y₃ y₄ y₅ hy₁ hy₂ hy₃ hy₄ hy₅
    (hne h23 (hp 0 2 (by simp) (by simp) (by decide)))
    (hne h34 (hp 1 3 (by simp) (by simp) (by decide)))
    (hne h45 (hp 2 4 (by simp) (by simp) (by decide)))
    (hne h5w (hp 3 5 (by simp) (by simp) (by decide))) ?_ ?_ ?_ ?_ ?_
  · exact hlk (hedge _ hy₁) hy₂ (by rw [hE]; exact h12)
  · exact hlk (hedge _ hy₂) hy₃ (by rw [hE]; exact h23)
  · exact hlk (hedge _ hy₃) hy₄ (by rw [hE]; exact h34)
  · exact hlk (hedge _ hy₄) hy₅ (by rw [hE]; exact h45)
  · refine simple_of_map₄ (embed Gc Gm rc h) hcf ?_
    have := simple_replace_last₄ (l := [embed Gc Gm rc h y₁, embed Gc Gm rc h y₂,
      embed Gc Gm rc h y₃, embed Gc Gm rc h y₄, embed Gc Gm rc h y₅]) hS h5w
    simpa [hE] using this

/-- **A contract with no apex choice has no five-dart contract ring.** -/
theorem contractRing_ne_five_B₄ {cc : List Dc} (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc)
    (hsp : Gc.Sparse (Gc.insertE cc)) (hnl : Gc.NoApexRing₄ rc cc) {q : List Dm}
    (hcr : Gm.ContractRing (cc.map (embed Gc Gm rc h)) q) : q.length ≠ 5 := by
  classical
  intro hlen5
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hBm : Gm.BirkhoffRings := hmin.birkhoffRings
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hmin.planar hplainm hmin.bridgeless hmin.connected hcubm hBm
      hmin.pentagonal hpre
  have hspm : Gm.Sparse (Gm.insertE (cc.map (embed Gc Gm rc h))) :=
    embed_sparse_off hemb hmin.planar hplainm hmin.bridgeless hmin.connected hcubm hBm
      hmin.pentagonal hpre hoff hsp
  obtain ⟨y0, hy0n, hfba⟩ := five_ring_center hmin hBm hspm hcr hlen5
  obtain ⟨x, z₁, z₂, z₃, z₄, rfl⟩ : ∃ x z₁ z₂ z₃ z₄, q = [x, z₁, z₂, z₃, z₄] := by
    match q, hlen5 with
    | [x, z₁, z₂, z₃, z₄], _ => exact ⟨x, z₁, z₂, z₃, z₄, rfl⟩
  obtain ⟨⟨hchain, hclose⟩, hsimp⟩ := hcr.scycle
  simp only [List.isChain_cons_cons] at hchain
  obtain ⟨-, h12, h23, h34, -⟩ := hchain
  have h4x : Gm.Rlink z₄ x := hclose z₄ (by simp) x (by simp)
  have hS : Gm.Simple [z₁, z₂, z₃, z₄, x] :=
    ((List.rotate_perm [x, z₁, z₂, z₃, z₄] 1).pairwise_iff
      (R := fun a b => ¬ Gm.CFace a b) (by intro a b hn hc; exact hn hc.symm)).mpr hsimp
  have hp := List.pairwise_iff_getElem.mp hS
  have hlift : ∀ z, z ∈ [x, z₁, z₂, z₃, z₄].tail →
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
    liftLinkA4_of_embed (a := a) (b := b) hemb hmin hpre (hoff a ha) (hoff b hb)
  have hcf : ∀ {a b : Dc}, Gc.CFace a b →
      Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b) :=
    fun hab => cface_embed hemb hplainm hcubm hpre hinj hab
  have hne : ∀ {a b : Dc} {c : Dm}, Gm.Rlink (embed Gc Gm rc h b) c →
      ¬ Gm.CFace (embed Gc Gm rc h a) c → b ≠ Gc.edge a := by
    intro a b c hbc hac hba
    apply hac
    have : Gm.edge (embed Gc Gm rc h b) = embed Gc Gm rc h a := by
      rw [← hE, hba, hplainc.edge_edge]
    rw [Rlink, this] at hbc
    exact hbc
  -- the faces of the path lie on the ring
  have hband : ∀ y ∈ [y₁, y₂, y₃, y₄, Gc.edge y₄],
      Gm.Fband [x, embed Gc Gm rc h y₁, embed Gc Gm rc h y₂, embed Gc Gm rc h y₃,
        embed Gc Gm rc h y₄] (embed Gc Gm rc h y) := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact fband_of_mem (by simp)
    · exact fband_of_mem (by simp)
    · exact fband_of_mem (by simp)
    · exact fband_of_mem (by simp)
    · rw [hE]; exact (Fband.congr h4x).mpr (fband_of_mem (by simp))
  -- each contracted edge of the path has `y0` at one end
  have hapex : ∀ y ∈ Gc.insertE cc,
      Gm.Fband [x, embed Gc Gm rc h y₁, embed Gc Gm rc h y₂, embed Gc Gm rc h y₃,
        embed Gc Gm rc h y₄] (embed Gc Gm rc h y) →
      Gm.Fband [x, embed Gc Gm rc h y₁, embed Gc Gm rc h y₂, embed Gc Gm rc h y₃,
        embed Gc Gm rc h y₄] (embed Gc Gm rc h (Gc.edge y)) →
      ∃ b, Gc.Apex₄ y b ∧ b ∉ rc ∧ Gm.CFace y0 (embed Gc Gm rc h b) := by
    intro y hy hb1 hb2
    have a1 := hplainm.adj_symm (hfba _ hb1)
    have a2 := hplainm.adj_symm (hfba _ hb2)
    rw [hE] at a2
    rcases adj_both_ends hmin hBm a1 a2 with hc | hc
    · refine ⟨Gc.node y, Or.inl rfl, fun hm => hoff y hy ((node_mem_ring_iff hemb y).mp hm), ?_⟩
      rw [embedN hemb hplainm hcubm hpre (hoff y hy)]
      exact hc
    · refine ⟨Gc.node (Gc.edge y), Or.inr rfl,
        fun hm => hoff _ (hedge y hy) ((node_mem_ring_iff hemb _).mp hm), ?_⟩
      rw [embedN hemb hplainm hcubm hpre (hoff _ (hedge y hy)), hE]
      exact hc
  have hb1 := hband y₁ (by simp)
  have hb2 := hband y₂ (by simp)
  have hb3 := hband y₃ (by simp)
  have hb4 := hband y₄ (by simp)
  have hb5 := hband (Gc.edge y₄) (by simp)
  have he1 : Gm.Fband [x, embed Gc Gm rc h y₁, embed Gc Gm rc h y₂, embed Gc Gm rc h y₃,
      embed Gc Gm rc h y₄] (embed Gc Gm rc h (Gc.edge y₁)) := by
    rw [hE]; exact (Fband.congr h12).mpr hb2
  have he2 : Gm.Fband [x, embed Gc Gm rc h y₁, embed Gc Gm rc h y₂, embed Gc Gm rc h y₃,
      embed Gc Gm rc h y₄] (embed Gc Gm rc h (Gc.edge y₂)) := by
    rw [hE]; exact (Fband.congr h23).mpr hb3
  have he3 : Gm.Fband [x, embed Gc Gm rc h y₁, embed Gc Gm rc h y₂, embed Gc Gm rc h y₃,
      embed Gc Gm rc h y₄] (embed Gc Gm rc h (Gc.edge y₃)) := by
    rw [hE]; exact (Fband.congr h34).mpr hb4
  obtain ⟨b₁, ha₁, hr₁, hc₁⟩ := hapex y₁ hy₁ hb1 he1
  obtain ⟨b₂, ha₂, hr₂, hc₂⟩ := hapex y₂ hy₂ hb2 he2
  obtain ⟨b₃, ha₃, hr₃, hc₃⟩ := hapex y₃ hy₃ hb3 he3
  obtain ⟨b₄, ha₄, hr₄, hc₄⟩ := hapex y₄ hy₄ hb4 hb5
  have key : ∀ a ∈ [b₁, b₂, b₃, b₄], a ∉ rc ∧ Gm.CFace y0 (embed Gc Gm rc h a) := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨hr₁, hc₁⟩
    · exact ⟨hr₂, hc₂⟩
    · exact ⟨hr₃, hc₃⟩
    · exact ⟨hr₄, hc₄⟩
  refine hnl y₁ y₂ y₃ y₄ hy₁ hy₂ hy₃ hy₄
    (hne h23 (hp 0 2 (by simp) (by simp) (by decide)))
    (hne h34 (hp 1 3 (by simp) (by simp) (by decide)))
    (hne h4x (hp 2 4 (by simp) (by simp) (by decide))) ?_ ?_ ?_ ?_
    b₁ b₂ b₃ b₄ ha₁ ha₂ ha₃ ha₄ ?_ ?_
  · exact hlk (hedge _ hy₁) hy₂ (by rw [hE]; exact h12)
  · exact hlk (hedge _ hy₂) hy₃ (by rw [hE]; exact h23)
  · exact hlk (hedge _ hy₃) hy₄ (by rw [hE]; exact h34)
  · refine simple_of_map₄ (embed Gc Gm rc h) hcf ?_
    have := simple_replace_last₄ (l := [embed Gc Gm rc h y₁, embed Gc Gm rc h y₂,
      embed Gc Gm rc h y₃, embed Gc Gm rc h y₄]) hS h4x
    simpa [hE] using this
  · intro a ha b hb
    obtain ⟨hra, hca⟩ := key a ha
    obtain ⟨hrb, hcb⟩ := key b hb
    exact liftLinkA4_of_embed hemb hmin hpre hra hrb (hca.symm.trans hcb)
  · intro a ha y hy hc
    obtain ⟨-, hca⟩ := key a ha
    exact hy0n ((Fband.congr (hca.trans (hcf hc))).mpr (hband y hy))

/-- **Contract rings of a contract satisfying Lemma B's condition have at most
four darts.** -/
theorem contractRing_le_four_B₄ {cc : List Dc} (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc)
    (hsp : Gc.Sparse (Gc.insertE cc)) (hnl : Gc.NoLongLiftB₄ rc cc) {q : List Dm}
    (hcr : Gm.ContractRing (cc.map (embed Gc Gm rc h)) q) : q.length ≤ 4 := by
  have h5 := contractRing_le_five_B₄ hemb hmin hpre hoff hnl.1 hcr
  have h5' := contractRing_ne_five_B₄ hemb hmin hpre hoff hsp hnl.2 hcr
  omega

end Transfer

section Defs2
variable {D : Type*} [Finite D] (G : Hypermap D)

/-- `CReducibleLift` with the contract condition of Lemma B. -/
structure CReducibleLiftB₄ (r cc : List D) : Prop where
  off_ring : ∀ x ∈ G.insertE cc, x ∉ r
  sparse : G.Sparse (G.insertE cc)
  one_le_size : 1 ≤ cc.length
  no_long_lift : G.NoLongLiftB₄ r cc
  coclosure : ∀ et : List Color, G.CcRingTrace cc r.reverse et →
    KempeCoclosure (G.RingTrace r.reverse) et

end Defs2

section Main

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

theorem not_embed_reducible_liftB₄ (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {cc : List Dc}
    (hcred : Gc.CReducibleLiftB₄ rc cc) : False := by
  classical
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hbridgem : Gm.Bridgeless := hmin.bridgeless
  have hconnm : Gm.Connected := hmin.connected
  have hBm : Gm.BirkhoffRings := hmin.birkhoffRings
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hpentm : Gm.Pentagonal := hmin.pentagonal
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
  -- the image of the contract is valid for the remainder map, so it is colored
  obtain ⟨k, hk⟩ := hmin.contract_coloring_short hBm
    (embed_sparse_off hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
      hcred.off_ring hcred.sparse)
    (by rw [List.length_map]; exact hcred.one_le_size)
    (fun q hq => contractRing_le_four_B₄ hemb hmin hpre hcred.off_ring hcred.sparse
      hcred.no_long_lift hq)
  obtain ⟨et, hetc, hetr⟩ :=
    embed_contract_off hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre hinj
      hcred.off_ring hk
  -- C-reducibility turns that into a genuine coloring of the configuration
  obtain ⟨et', hetc', hetr'⟩ := hcred.coclosure et hetc _
    (embed_closure hemb hplanm hplainm hcubm hpre hinj) hetr
  obtain ⟨kc, hkc, hetceq⟩ := hetc'
  obtain ⟨kr, hkr, hetreq⟩ := hetr'
  -- both sides of the patch are colored, so the target is four-colorable
  refine hmin.noncolorable ?_
  refine ((embed_patch hemb hplainm hcubm hpre hinj).colorable_patch).mpr
    ⟨trace ((embdRing Gc rc hemb).map (fun u => kc (embd rc u))),
      ⟨fun u => kc (embd rc u), ⟨?_, ?_⟩, rfl⟩, ⟨kr, hkr, ?_⟩⟩
  · -- the disk coloring separates E-links
    intro u
    change kc (embdEdge Gc rc u.1) ≠ kc u.1
    by_cases hu : Gc.edge u.1 ∈ rc
    · rw [embdEdge_of_mem hu, ← hkc.face (Gc.edge (Gc.node (Gc.edge u.1))), Gc.nodeK]
      exact hkc.edge u.1
    · rw [embdEdge_of_not_mem hu]
      exact hkc.edge u.1
  · -- the disk coloring is constant on faces
    intro u
    exact (hkc.cface ((cface_embd hemb).mp
      ((embedDisk Gc rc hemb).cface_face u))).symm
  · -- the two ring traces match
    have hEc : (embdRing Gc rc hemb).map (fun u => kc (embd rc u))
        = (rc.map Gc.edge).map kc := by
      have h1 : (fun u => kc (embd rc u)) = kc ∘ (embd rc) := rfl
      rw [h1, ← List.map_map, map_embd_ring hemb]
    rw [hEc, ← trace_reverse]
    rw [map_reverse_ring_rotate hemb hkc.face, trace_rotate] at hetceq
    rw [List.map_rotate, trace_rotate, length_embr_ring hemb hinj] at hetreq
    exact (List.rotate_injective (rc.length - 1) (hetreq.symm.trans hetceq)).symm

end Main

end Hypermap
end FourColor
