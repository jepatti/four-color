import FourColor.Genred.FlipChordReduce

set_option autoImplicit false

/-!
# Chord reduction step with every ring obligation on the configuration

The Lean step for reducers "flip one edge, then a sparse contraction that does not
touch one of the two faces joined by the new E-link" (G1, G2).

* the image contract has no contract ring in the minimal counter-example (`no_contractRing_B4`:
  sparse, off the ring, Lemma B's condition), so `hG` is vacuous;
* a contract path between the two faces joined by the new E-link would start or end with a
  contracted dart in the KERNEL one of the two faces; `hfar` says there is none.

Two forms, for the kernel face at `node dc` (`_K`) or at `node (edge dc)` (`_K'`).
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm

section
variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- The flip-then-contract step with the chord, with the separation of the two new neighbours
given in the minimal counter-example. -/
theorem not_embed_reducible_flip_chord_core [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length)
    (hsp1 : Gc.Sparse (Gc.insertE [dc]))
    (hab' : ¬ Gm.CFace (embed Gc Gm rc h (Gc.node dc)) (embed Gc Gm rc h (Gc.node (Gc.edge dc))))
    (hnoring : ∀ q, ¬ (Gm.flip (embed Gc Gm rc h dc)).ContractRing
      (cc.map (embed Gc Gm rc h)) q)
    (hcocl : ∀ et : List Color,
      (Gc.CcRingTraceNe (dc :: cc) rc.reverse (Gc.node dc) (Gc.node (Gc.edge dc)) et ∨
        Gc.CcRingTraceNe cc rc.reverse (Gc.node dc) (Gc.node (Gc.edge dc)) et) →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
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
  have hd0 : dc ∉ rc := hoff dc (by simp)
  have hd1 : Gc.edge dc ∉ rc := hoff _ (by simp)
  have hsp := embed_sparse_off hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
    (cc := [dc]) (fun x hx => hoff x (by simp only [insertE_cons, insertE_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> simp)) hsp1
  have hnc : ¬ Gm.CNode (embed Gc Gm rc h dc) (Gm.edge (embed Gc Gm rc h dc)) := by
    simp only [List.map_cons, List.map_nil, insertE_cons, insertE_nil, Sparse,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsp
    exact hsp.1 _ rfl
  have hflip := flipOK_of_cubic hcubm hnc
  have ha1 : Gm.fa1 (embed Gc Gm rc h dc) = embed Gc Gm rc h (Gc.node dc) :=
    (embedN hemb hplainm hcubm hpre hd0).symm
  have hb1 : Gm.fb1 (embed Gc Gm rc h dc) = embed Gc Gm rc h (Gc.node (Gc.edge dc)) := by
    rw [embedN hemb hplainm hcubm hpre hd1, embedE hemb hplainm hcubm hpre]; rfl
  have hab : ¬ Gm.CFace (Gm.fa1 (embed Gc Gm rc h dc)) (Gm.fb1 (embed Gc Gm rc h dc)) := by
    rw [ha1, hb1]; exact hab'
  have hd := embed_not_mem_insertE hemb hmin hpre hoff hdc
  obtain ⟨k, hk⟩ := hmin.ccColorable_flip hflip hab (by rw [List.length_map]; exact hne1) hnoring
  obtain ⟨hcase, hne⟩ := hflip.ccColoring_unflip_chord hplainm hk hd
  rw [ha1, hb1] at hne
  rcases hcase with hk' | hk'
  · exact not_embed_of_ccColoring_ne hemb hmin hpre hoff (fun et het => hcocl et (Or.inl het))
      (cc := dc :: cc) (by simpa using hk') hne
  · exact not_embed_of_ccColoring_ne hemb hmin hpre
      (fun x hx => hoff x (by simp only [insertE_cons, List.mem_cons]; exact Or.inr (Or.inr hx)))
      (fun et het => hcocl et (Or.inr het)) hk' hne


/-- Shared body of the two forms: `kf` is the kernel one of the two faces. -/
private theorem chord_K_aux [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length) (hsp1 : Gc.Sparse (Gc.insertE [dc]))
    (hsp : Gc.Sparse (Gc.insertE cc)) (hnl : Gc.NoLongLiftB₄ rc cc)
    (hab' : ¬ Gm.CFace (embed Gc Gm rc h (Gc.node dc)) (embed Gc Gm rc h (Gc.node (Gc.edge dc))))
    (hside : (∀ c ∈ Gc.insertE cc, ¬ Gm.CFace (embed Gc Gm rc h (Gc.node dc)) (embed Gc Gm rc h c)) ∨
      (∀ c ∈ Gc.insertE cc,
        ¬ Gm.CFace (embed Gc Gm rc h (Gc.node (Gc.edge dc))) (embed Gc Gm rc h c)))
    (hcocl : ∀ et : List Color,
      (Gc.CcRingTraceNe (dc :: cc) rc.reverse (Gc.node dc) (Gc.node (Gc.edge dc)) et ∨
        Gc.CcRingTraceNe cc rc.reverse (Gc.node dc) (Gc.node (Gc.edge dc)) et) →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  classical
  have : Fintype Dm := Fintype.ofFinite Dm
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  have hoffcc : ∀ x ∈ Gc.insertE cc, x ∉ rc := fun x hx => hoff x (by
    simp only [insertE_cons, List.mem_cons]; exact Or.inr (Or.inr hx))
  have hd0 : dc ∉ rc := hoff dc (by simp)
  have hd1 : Gc.edge dc ∉ rc := hoff _ (by simp)
  set E := embed Gc Gm rc h with hE
  have ha1 : Gm.fa1 (E dc) = E (Gc.node dc) := (embedN hemb hplainm hcubm hpre hd0).symm
  have hb1 : Gm.fb1 (E dc) = E (Gc.node (Gc.edge dc)) := by
    rw [hE, embedN hemb hplainm hcubm hpre hd1, embedE hemb hplainm hcubm hpre]; rfl
  have hmapI : Gm.insertE (cc.map E) = (Gc.insertE cc).map E :=
    insertE_map_embed hemb hplainm hcubm hpre cc
  -- the flip is legal
  have hsp' := embed_sparse_off hemb hmin.planar hplainm hmin.bridgeless hmin.connected hcubm
    hmin.birkhoffRings hmin.pentagonal hpre
    (cc := [dc]) (fun x hx => hoff x (by simp only [insertE_cons, insertE_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> simp)) hsp1
  have hnc : ¬ Gm.CNode (E dc) (Gm.edge (E dc)) := by
    simp only [List.map_cons, List.map_nil, insertE_cons, insertE_nil, Sparse,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsp'
    exact hsp'.1 _ rfl
  have hflip := flipOK_of_cubic hcubm hnc
  have hd := embed_not_mem_insertE hemb hmin hpre hoff hdc
  -- no contract ring at all in `Gm`
  have hG : ∀ q, Gm.ContractRing (cc.map E) q → E dc ∈ q ∨ Gm.fed (E dc) ∈ q :=
    fun q hq => absurd hq (no_contractRing_B4 hemb hmin hpre hoffcc hsp hnl q)
  -- a contracted dart of `Gm` and its edge mate are images of contracted darts
  have hmem : ∀ z ∈ Gm.insertE (cc.map E), ∃ c ∈ Gc.insertE cc, z = E c ∧
      ∃ c' ∈ Gc.insertE cc, Gm.edge z = E c' := by
    intro z hz
    rw [hmapI] at hz
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
    exact ⟨c, hc, rfl, Gc.edge c, edge_mem_insertE' hplainc hc,
      (embedE hemb hplainm hcubm hpre c).symm⟩
  have hnoring : ∀ q, ¬ (Gm.flip (E dc)).ContractRing (cc.map E) q := by
    refine hflip.noContractRing_flip hplainm hd hG (fun t hP => ?_) (fun t hP => ?_)
    · -- path from `fb1` to `fa1`
      obtain ⟨hne, -, hin, hhead, hlast, -, -⟩ := hP
      rcases hside with hs | hs
      · obtain ⟨x, hx⟩ : ∃ x, t.getLast? = some x := by
          cases hl : t.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hne
          | some x => exact ⟨x, rfl⟩
        obtain ⟨c, -, -, c', hc', e'⟩ := hmem x (hin x (List.mem_of_getLast? hx))
        have := hlast x hx
        rw [e', ha1] at this
        exact hs c' hc' this.symm
      · obtain ⟨x, hx⟩ : ∃ x, t.head? = some x := by
          cases t with
          | nil => exact absurd rfl hne
          | cons x t => exact ⟨x, rfl⟩
        obtain ⟨c, hc, e, -⟩ := hmem x (hin x (List.mem_of_head? hx))
        have := hhead x hx
        rw [e, hb1] at this
        exact hs c hc this
    · -- path from `fa1` to `fb1`
      obtain ⟨hne, -, hin, hhead, hlast, -, -⟩ := hP
      rcases hside with hs | hs
      · obtain ⟨x, hx⟩ : ∃ x, t.head? = some x := by
          cases t with
          | nil => exact absurd rfl hne
          | cons x t => exact ⟨x, rfl⟩
        obtain ⟨c, hc, e, -⟩ := hmem x (hin x (List.mem_of_head? hx))
        have := hhead x hx
        rw [e, ha1] at this
        exact hs c hc this
      · obtain ⟨x, hx⟩ : ∃ x, t.getLast? = some x := by
          cases hl : t.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hne
          | some x => exact ⟨x, rfl⟩
        obtain ⟨c, -, -, c', hc', e'⟩ := hmem x (hin x (List.mem_of_getLast? hx))
        have := hlast x hx
        rw [e', hb1] at this
        exact hs c' hc' this.symm
  exact not_embed_reducible_flip_chord_core hemb hmin hpre hoff hdc hne1 hsp1 hab' hnoring hcocl

/-- **Chord reduction step, all hypotheses on the configuration; kernel face at `node dc`.** -/
theorem not_embed_reducible_flip_chord_K [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length) (hsp1 : Gc.Sparse (Gc.insertE [dc]))
    (hsp : Gc.Sparse (Gc.insertE cc)) (hnl : Gc.NoLongLiftB₄ rc cc)
    (hkn : Gc.Kernel rc (Gc.node dc)) (hnr : Gc.node (Gc.edge dc) ∉ rc)
    (hcf : ¬ Gc.CFace (Gc.node dc) (Gc.node (Gc.edge dc)))
    (hfar : ∀ c ∈ Gc.insertE cc, ¬ Gc.CFace (Gc.node dc) c)
    (hcocl : ∀ et : List Color,
      (Gc.CcRingTraceNe (dc :: cc) rc.reverse (Gc.node dc) (Gc.node (Gc.edge dc)) et ∨
        Gc.CcRingTraceNe cc rc.reverse (Gc.node dc) (Gc.node (Gc.edge dc)) et) →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  classical
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hmin.planar hmin.plain hmin.bridgeless hmin.connected
      hmin.plainCubicPentagonal.base.cubic hmin.birkhoffRings hmin.pentagonal hpre
  have iff := fun {w : Dc} (hw : w ∉ rc) =>
    cface_embed_iff hemb hmin.planar hmin.plain hmin.bridgeless hmin.connected
      hmin.plainCubicPentagonal.base.cubic hmin.birkhoffRings hmin.pentagonal hpre hinj hkn hw
  have hoffcc : ∀ x ∈ Gc.insertE cc, x ∉ rc := fun x hx => hoff x (by
    simp only [insertE_cons, List.mem_cons]; exact Or.inr (Or.inr hx))
  exact chord_K_aux hemb hmin hpre hoff hdc hne1 hsp1 hsp hnl
    (fun hc => hcf ((iff hnr).mp hc))
    (Or.inl fun c hc hcf' => hfar c hc ((iff (hoffcc c hc)).mp hcf')) hcocl

/-- **Chord reduction step, all hypotheses on the configuration; kernel face at
`node (edge dc)`.** -/
theorem not_embed_reducible_flip_chord_K' [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length) (hsp1 : Gc.Sparse (Gc.insertE [dc]))
    (hsp : Gc.Sparse (Gc.insertE cc)) (hnl : Gc.NoLongLiftB₄ rc cc)
    (hkn : Gc.Kernel rc (Gc.node (Gc.edge dc))) (hnr : Gc.node dc ∉ rc)
    (hcf : ¬ Gc.CFace (Gc.node (Gc.edge dc)) (Gc.node dc))
    (hfar : ∀ c ∈ Gc.insertE cc, ¬ Gc.CFace (Gc.node (Gc.edge dc)) c)
    (hcocl : ∀ et : List Color,
      (Gc.CcRingTraceNe (dc :: cc) rc.reverse (Gc.node dc) (Gc.node (Gc.edge dc)) et ∨
        Gc.CcRingTraceNe cc rc.reverse (Gc.node dc) (Gc.node (Gc.edge dc)) et) →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  classical
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hmin.planar hmin.plain hmin.bridgeless hmin.connected
      hmin.plainCubicPentagonal.base.cubic hmin.birkhoffRings hmin.pentagonal hpre
  have iff := fun {w : Dc} (hw : w ∉ rc) =>
    cface_embed_iff hemb hmin.planar hmin.plain hmin.bridgeless hmin.connected
      hmin.plainCubicPentagonal.base.cubic hmin.birkhoffRings hmin.pentagonal hpre hinj hkn hw
  have hoffcc : ∀ x ∈ Gc.insertE cc, x ∉ rc := fun x hx => hoff x (by
    simp only [insertE_cons, List.mem_cons]; exact Or.inr (Or.inr hx))
  exact chord_K_aux hemb hmin hpre hoff hdc hne1 hsp1 hsp hnl
    (fun hc => hcf ((iff hnr).mp hc.symm))
    (Or.inr fun c hc hcf' => hfar c hc ((iff (hoffcc c hc)).mp hcf')) hcocl

end
end Hypermap
end FourColor
