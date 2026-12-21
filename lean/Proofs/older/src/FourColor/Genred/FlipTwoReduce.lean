-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Genred.FlipTwo

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Two flips through the embedding

The embedding half for the reducers G3, G4: two flips then a sparse contract.
`CcRingTraceSep` generalises `CcRingTraceNe` of `FlipChordReduce` to a LIST of pairs of darts
that the coloring must separate, one pair per flip.

* `CcRingTraceSep`: contract ring traces of colorings separating every given pair.
* `embed_contract_off_sep`, `not_embed_of_ccColoring_sep`: the one-inequality lemmas of
  `FlipChordReduce` with a list of inequalities.
* `not_embed_reducible_flip2_chord`: flip twice, then contract; the Kempe coclosure is needed
  only for the traces of colorings separating both chords, in all four contract cases.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm
open private edge_mem_insertE from FourColor.Embed

section Defs
variable {D : Type*} (G : Hypermap D)

/-- Contract ring traces of contract colorings that separate every pair in `ps`. -/
def CcRingTraceSep (cc r : List D) (ps : List (D × D)) (et : List Color) : Prop :=
  ∃ k, G.CcColoring cc k ∧ (∀ p ∈ ps, k p.1 ≠ k p.2) ∧ et = trace (r.map k)

variable {G}

theorem CcRingTraceSep.ccRingTrace {cc r : List D} {ps : List (D × D)} {et : List Color}
    (h : G.CcRingTraceSep cc r ps et) : G.CcRingTrace cc r et :=
  let ⟨k, hk, _, e⟩ := h; ⟨k, hk, e⟩

end Defs

section EmbedSep

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- `embed_contract_off`, remembering that the pulled-back coloring separates `x` and `y`. -/
theorem embed_contract_off_sep (hemb : Gc.Embeddable rc) (hplanm : Gm.Planar) (hplainm : Gm.Plain)
    (hbridgem : Gm.Bridgeless) (hconnm : Gm.Connected) (hcubm : Gm.Cubic)
    (hBm : Gm.BirkhoffRings) (hpentm : Gm.Pentagonal)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
    (hinj : Function.Injective (embdd Gc Gm rc h)) {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc) {k : Dm → Color}
    (hk : Gm.CcColoring (cc.map (embed Gc Gm rc h)) k) {ps : List (Dc × Dc)}
    (hxy : ∀ p ∈ ps, k (embed Gc Gm rc h p.1) ≠ k (embed Gc Gm rc h p.2)) :
    ∃ et, Gc.CcRingTraceSep cc rc.reverse ps et ∧
      embedCotrace Gc Gm rc h hemb hplainm hcubm hpre hinj et := by
  classical
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  have hk1face : ∀ z : Dc,
      k (embed Gc Gm rc h (Gc.face z)) = k (embed Gc Gm rc h z) :=
    fun z => (hk.cface (cface_embed hemb hplainm hcubm hpre hinj (Gc.cface_face z))).symm
  have hmapinsert : Gm.insertE (cc.map (embed Gc Gm rc h))
      = (Gc.insertE cc).map (embed Gc Gm rc h) :=
    insertE_map_embed hemb hplainm hcubm hpre cc
  have hk1cc : Gc.CcColoring cc (fun z => k (embed Gc Gm rc h z)) := by
    refine ⟨?_, hk1face⟩
    have key : ∀ z : Dc, z ∉ rc →
        (k (embed Gc Gm rc h (Gc.edge z)) = k (embed Gc Gm rc h z) ↔ z ∈ Gc.insertE cc) := by
      intro z hz
      rw [embedE hemb hplainm hcubm hpre z, hk.edge, hmapinsert]
      constructor
      · intro hm
        obtain ⟨y, hy, hyz⟩ := List.mem_map.mp hm
        rwa [embed_inj hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
          (hoff y hy) hz hyz] at hy
      · intro hm
        exact List.mem_map.mpr ⟨z, hm, rfl⟩
    intro z
    by_cases hz : z ∈ rc
    · have hez : Gc.edge z ∉ rc := (edge_perimeter hemb z).resolve_left (not_not_intro hz)
      have h2 := key (Gc.edge z) hez
      rw [hplainc.edge_edge] at h2
      constructor
      · intro hcon
        have h4 := edge_mem_insertE hplainc (h2.mp hcon.symm)
        rwa [hplainc.edge_edge] at h4
      · intro hcon
        exact (h2.mpr (edge_mem_insertE hplainc hcon)).symm
    · exact key z hz
  refine ⟨trace ((rc.reverse).map (fun z => k (embed Gc Gm rc h z))),
    ⟨_, hk1cc, hxy, rfl⟩, ⟨fun w => k (embr Gc Gm rc h hemb w), ⟨?_, ?_⟩, ?_⟩⟩
  · intro w
    change k (Gm.edge (embr Gc Gm rc h hemb w)) ≠ k (embr Gc Gm rc h hemb w)
    intro hcon
    rw [hk.edge, hmapinsert] at hcon
    obtain ⟨y, hy, hyw⟩ := List.mem_map.mp hcon
    have hey : Gc.edge y ∈ Gc.insertE cc := edge_mem_insertE hplainc hy
    have heybc : Gc.edge y ∉ rc := hoff _ hey
    refine w.2 ⟨⟨y, hoff y hy⟩, ?_, hyw⟩
    intro hmem
    rw [mem_embd_ring_iff hemb] at hmem
    obtain ⟨z, hzrc, hzy⟩ := List.mem_map.mp hmem
    have hzy' : Gc.edge z = y := hzy
    exact heybc (by rw [← hzy', hplainc.edge_edge]; exact hzrc)
  · intro w
    exact (hk.cface ((embed_patch hemb hplainm hcubm hpre hinj).cface_hr w)).symm
  · rw [map_reverse_ring_eq hemb hinj hk1face]

/-- **The coloring half of reducibility, with one inequality.**  As
`not_embed_of_ccColoring`, but the coloring of `Gm` separates the images of `x` and `y`,
and the coclosure is only asked for the traces of such colorings. -/
theorem not_embed_of_ccColoring_sep (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {cc : List Dc} {ps : List (Dc × Dc)}
    (hoff : ∀ z ∈ Gc.insertE cc, z ∉ rc)
    (hcocl : ∀ et : List Color, Gc.CcRingTraceSep cc rc.reverse ps et →
      KempeCoclosure (Gc.RingTrace rc.reverse) et)
    {k : Dm → Color} (hk : Gm.CcColoring (cc.map (embed Gc Gm rc h)) k)
    (hxy : ∀ p ∈ ps, k (embed Gc Gm rc h p.1) ≠ k (embed Gc Gm rc h p.2)) : False := by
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
  obtain ⟨et, hetc, hetr⟩ :=
    embed_contract_off_sep hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre hinj
      hoff hk hxy
  obtain ⟨et', hetc', hetr'⟩ := hcocl et hetc _
    (embed_closure hemb hplanm hplainm hcubm hpre hinj) hetr
  obtain ⟨kc, hkc, hetceq⟩ := hetc'
  obtain ⟨kr, hkr, hetreq⟩ := hetr'
  refine hmin.noncolorable ?_
  refine ((embed_patch hemb hplainm hcubm hpre hinj).colorable_patch).mpr
    ⟨trace ((embdRing Gc rc hemb).map (fun u => kc (embd rc u))),
      ⟨fun u => kc (embd rc u), ⟨?_, ?_⟩, rfl⟩, ⟨kr, hkr, ?_⟩⟩
  · intro u
    change kc (embdEdge Gc rc u.1) ≠ kc u.1
    by_cases hu : Gc.edge u.1 ∈ rc
    · rw [embdEdge_of_mem hu, ← hkc.face (Gc.edge (Gc.node (Gc.edge u.1))), Gc.nodeK]
      exact hkc.edge u.1
    · rw [embdEdge_of_not_mem hu]
      exact hkc.edge u.1
  · intro u
    exact (hkc.cface ((cface_embd hemb).mp
      ((embedDisk Gc rc hemb).cface_face u))).symm
  · have hEc : (embdRing Gc rc hemb).map (fun u => kc (embd rc u))
        = (rc.map Gc.edge).map kc := by
      have h1 : (fun u => kc (embd rc u)) = kc ∘ (embd rc) := rfl
      rw [h1, ← List.map_map, map_embd_ring hemb]
    rw [hEc, ← trace_reverse]
    rw [map_reverse_ring_rotate hemb hkc.face, trace_rotate] at hetceq
    rw [List.map_rotate, trace_rotate, length_embr_ring hemb hinj] at hetreq
    exact (List.rotate_injective (rc.length - 1) (hetreq.symm.trans hetceq)).symm


/-- **Flip twice, then contract.**  As `not_embed_reducible_flip_chord_core`, but with two
flips: the Kempe coclosure is needed only for the contract ring traces of colorings that
separate both pairs of faces joined by the two new E-links, in all four contract cases. -/
theorem not_embed_reducible_flip2_chord_core [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {d₁ d₂ : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (d₁ :: d₂ :: cc), x ∉ rc)
    (hdc₁ : d₁ ∉ Gc.insertE (d₂ :: cc)) (hdc₂ : d₂ ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length)
    (hsp₁ : Gc.Sparse (Gc.insertE [d₁])) (hsp₂ : Gc.Sparse (Gc.insertE [d₂]))
    (hapart : Gm.FlipApart (embed Gc Gm rc h d₁) (embed Gc Gm rc h d₂))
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
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  classical
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  set E := embed Gc Gm rc h with hE
  -- the two flips are legal
  have legal : ∀ {d : Dc}, Gc.Sparse (Gc.insertE [d]) → (∀ x ∈ Gc.insertE [d], x ∉ rc) →
      Gm.FlipOK (E d) := by
    intro d hsp hoffd
    have hsp' := embed_sparse_off hemb hplanm hplainm hmin.bridgeless hmin.connected hcubm
      hmin.birkhoffRings hmin.pentagonal hpre (cc := [d]) hoffd hsp
    have hnc : ¬ Gm.CNode (E d) (Gm.edge (E d)) := by
      simp only [List.map_cons, List.map_nil, insertE_cons, insertE_nil, Sparse,
        List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsp'
      exact hsp'.1 _ rfl
    exact flipOK_of_cubic hcubm hnc
  have hoff₁ : ∀ x ∈ Gc.insertE [d₁], x ∉ rc := by
    intro x hx
    simp only [insertE_cons, insertE_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hoff _ (by simp)
    · exact hoff _ (by simp [insertE_cons])
  have hoff₂ : ∀ x ∈ Gc.insertE [d₂], x ∉ rc := by
    intro x hx
    simp only [insertE_cons, insertE_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hoff _ (by simp [insertE_cons])
    · exact hoff _ (by simp [insertE_cons])
  have hf₁ : Gm.FlipOK (E d₁) := legal hsp₁ hoff₁
  have hf₂ : Gm.FlipOK (E d₂) := legal hsp₂ hoff₂
  -- the apexes are images
  have apex : ∀ {d : Dc}, d ∉ rc → Gc.edge d ∉ rc →
      Gm.fa1 (E d) = E (Gc.node d) ∧ Gm.fb1 (E d) = E (Gc.node (Gc.edge d)) := by
    intro d h0 h1
    refine ⟨(embedN hemb hplainm hcubm hpre h0).symm, ?_⟩
    rw [hE, embedN hemb hplainm hcubm hpre h1, embedE hemb hplainm hcubm hpre]; rfl
  obtain ⟨ha₁, hb₁⟩ := apex (hoff₁ d₁ (by simp)) (hoff₁ _ (by simp [insertE_cons]))
  obtain ⟨ha₂, hb₂⟩ := apex (hoff₂ d₂ (by simp)) (hoff₂ _ (by simp [insertE_cons]))
  -- color the twice flipped map and read it back
  have hlen : 1 ≤ (cc.map E).length := by rw [List.length_map]; exact hne1
  obtain ⟨k, hk⟩ := hmin.ccColorable_flip2' hapart hf₁ hf₂
    (by rw [ha₁, hb₁]; exact hab₁) (by rw [ha₂, hb₂]; exact hab₂) hlen hnoring
  have hoffA : ∀ x ∈ Gc.insertE cc, x ∉ rc := by
    intro x hx; refine hoff x ?_
    simp only [insertE_cons, List.mem_cons] at hx ⊢; tauto
  have hoffB : ∀ x ∈ Gc.insertE (d₁ :: cc), x ∉ rc := by
    intro x hx; refine hoff x ?_
    simp only [insertE_cons, List.mem_cons] at hx ⊢; tauto
  have hoffC : ∀ x ∈ Gc.insertE (d₂ :: cc), x ∉ rc := by
    intro x hx; refine hoff x ?_
    simp only [insertE_cons, List.mem_cons] at hx ⊢; tauto
  have hm₂ : E d₂ ∉ Gm.insertE (cc.map E) :=
    embed_not_mem_insertE hemb hmin hpre hoffC hdc₂
  have hm₁ : E d₁ ∉ Gm.insertE ((d₂ :: cc).map E) :=
    embed_not_mem_insertE hemb hmin hpre hoff hdc₁
  obtain ⟨k', hcase, hne₁, hne₂⟩ :=
    hapart.ccColoring_unflip2 hf₁ hf₂ hplainm hk (by simpa using hm₁) hm₂
  rw [ha₁, hb₁] at hne₁
  rw [ha₂, hb₂] at hne₂
  have hxy : ∀ p ∈ [(Gc.node d₁, Gc.node (Gc.edge d₁)), (Gc.node d₂, Gc.node (Gc.edge d₂))],
      k' (E p.1) ≠ k' (E p.2) := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hne₁
    · exact hne₂
  rcases hcase with hc | hc | hc | hc
  · exact not_embed_of_ccColoring_sep hemb hmin hpre hoffA
      (fun et het => hcocl et (Or.inl het)) (by simpa using hc) hxy
  · exact not_embed_of_ccColoring_sep hemb hmin hpre hoffB
      (fun et het => hcocl et (Or.inr (Or.inl het))) (by simpa using hc) hxy
  · exact not_embed_of_ccColoring_sep hemb hmin hpre hoffC
      (fun et het => hcocl et (Or.inr (Or.inr (Or.inl het)))) (by simpa using hc) hxy
  · exact not_embed_of_ccColoring_sep hemb hmin hpre hoff
      (fun et het => hcocl et (Or.inr (Or.inr (Or.inr het)))) (by simpa using hc) hxy


end EmbedSep

end Hypermap
end FourColor
