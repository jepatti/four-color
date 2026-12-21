-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Lean632.RingApart
import FourColor.Lean632.EmbedLift

/-!
# Lemma A plugged in: contracts whose long lifts only pass near ring faces

`CReducibleLiftA` is `CReducibleLift` with `NoLongLift` weakened to
`NoLongLiftA`: two ring faces that are near each other inside the
configuration (inner distance at most three) cannot be the same face of a
minimal counter-example, so lifts through them need not be ruled out.
`contractRing_le_four_A` and `not_embed_reducible_liftA` are copies of
`contractRing_le_four` and `not_embed_reducible_lift` with only the link
lemma swapped for `liftLinkA_of_embed`.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm
open private edge_mem_insertE from FourColor.Embed

section Defs
variable {D : Type*} [Finite D] (G : Hypermap D)

structure CReducibleLiftA (r cc : List D) : Prop where
  off_ring : ∀ x ∈ G.insertE cc, x ∉ r
  sparse : G.Sparse (G.insertE cc)
  one_le_size : 1 ≤ cc.length
  no_long_lift : G.NoLongLiftA r cc
  coclosure : ∀ et : List Color, G.CcRingTrace cc r.reverse et →
    KempeCoclosure (G.RingTrace r.reverse) et

theorem CReducibleLift.toA {r cc : List D} (h : G.CReducibleLift r cc) :
    G.CReducibleLiftA r cc :=
  ⟨h.off_ring, h.sparse, h.one_le_size, h.no_long_lift.noLongLiftA, h.coclosure⟩

end Defs

section Main

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

theorem contractRing_le_four_A (hemb : Gc.Embeddable rc) (hplanm : Gm.Planar)
    (hplainm : Gm.Plain) (hbridgem : Gm.Bridgeless) (hconnm : Gm.Connected)
    (hcubm : Gm.Cubic) (hBm : Gm.BirkhoffRings) (hpentm : Gm.Pentagonal)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
    (hinj : Function.Injective (embdd Gc Gm rc h)) {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc) (hnl : Gc.NoLongLiftA rc cc)
    (hmin : Gm.MinimalCounterExample) {q : List Dm}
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
    liftLinkA_of_embed (a := a) (b := b) hemb hmin hpre (hoff a ha) (hoff b hb)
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

theorem not_embed_reducible_liftA (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {cc : List Dc}
    (hcred : Gc.CReducibleLiftA rc cc) : False := by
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
    (fun q hq => contractRing_le_four_A hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm
      hpre hinj hcred.off_ring hcred.no_long_lift hmin hq)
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
