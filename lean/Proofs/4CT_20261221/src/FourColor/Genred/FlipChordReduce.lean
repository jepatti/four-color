-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Genred.FlipChord
import FourColor.Genred.FlipReduce

set_option autoImplicit false

/-!
# Flip, then contract, keeping the chord

The reduction step for "delete and refill" reducers with chords.  `not_embed_reducible_flip` asks for the Kempe coclosure of EVERY contract ring
trace for `dc :: cc` and for `cc`.  The new reducible configurations G1, G2, G3 do not have
that: they only have it for the traces of colorings in which the two faces joined by the new
E-link of the flip (`node dc` and `node (edge dc)`) get different colors.  That inequality
holds for every coloring read back from the flipped map (`FlipOK.unflip_chord`); this file
carries it through the embedding.

* `CcRingTraceNe`: contract ring traces of colorings with `k x ≠ k y`.
* `embed_contract_off_ne`: `embed_contract_off` keeping one inequality between two darts.
* `not_embed_of_ccColoring_ne`: the coloring half of reducibility with that inequality.
* `not_embed_reducible_flip_chord`: flip-then-contract with the coclosure needed only for
  `CcRingTraceNe` traces.
* `not_embed_reducible_flip_chord_G`: the same with the no-contract-ring obligation stated
  in the minimal counter-example itself.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm
open private edge_mem_insertE from FourColor.Embed

section Defs
variable {D : Type*} (G : Hypermap D)

/-- Contract ring traces of the contract colorings that give the darts `x` and `y`
different colors. -/
def CcRingTraceNe (cc r : List D) (x y : D) (et : List Color) : Prop :=
  ∃ k, G.CcColoring cc k ∧ k x ≠ k y ∧ et = trace (r.map k)

variable {G}

theorem CcRingTraceNe.ccRingTrace {cc r : List D} {x y : D} {et : List Color}
    (h : G.CcRingTraceNe cc r x y et) : G.CcRingTrace cc r et :=
  let ⟨k, hk, _, e⟩ := h; ⟨k, hk, e⟩

end Defs

section EmbedNe

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- `embed_contract_off`, remembering that the pulled-back coloring separates `x` and `y`. -/
theorem embed_contract_off_ne (hemb : Gc.Embeddable rc) (hplanm : Gm.Planar) (hplainm : Gm.Plain)
    (hbridgem : Gm.Bridgeless) (hconnm : Gm.Connected) (hcubm : Gm.Cubic)
    (hBm : Gm.BirkhoffRings) (hpentm : Gm.Pentagonal)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
    (hinj : Function.Injective (embdd Gc Gm rc h)) {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc) {k : Dm → Color}
    (hk : Gm.CcColoring (cc.map (embed Gc Gm rc h)) k) {x y : Dc}
    (hxy : k (embed Gc Gm rc h x) ≠ k (embed Gc Gm rc h y)) :
    ∃ et, Gc.CcRingTraceNe cc rc.reverse x y et ∧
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
theorem not_embed_of_ccColoring_ne (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {cc : List Dc} {x y : Dc}
    (hoff : ∀ z ∈ Gc.insertE cc, z ∉ rc)
    (hcocl : ∀ et : List Color, Gc.CcRingTraceNe cc rc.reverse x y et →
      KempeCoclosure (Gc.RingTrace rc.reverse) et)
    {k : Dm → Color} (hk : Gm.CcColoring (cc.map (embed Gc Gm rc h)) k)
    (hxy : k (embed Gc Gm rc h x) ≠ k (embed Gc Gm rc h y)) : False := by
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
    embed_contract_off_ne hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre hinj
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

/-- **Flip-then-contract with the chord.**  As `not_embed_reducible_flip'`, but the Kempe
coclosure is only needed for the contract ring traces (for `dc :: cc` and for `cc`) of
colorings that separate the two faces joined by the new E-link, `node dc` and
`node (edge dc)`.  This is the reduction step of a "delete and refill" reducer whose filling
has a chord. -/
theorem not_embed_reducible_flip_chord [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length)
    (hsp1 : Gc.Sparse (Gc.insertE [dc]))
    (hkn : Gc.Kernel rc (Gc.node dc)) (hnr : Gc.node (Gc.edge dc) ∉ rc)
    (hcf : ¬ Gc.CFace (Gc.node dc) (Gc.node (Gc.edge dc)))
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
    rw [ha1, hb1, cface_embed_iff hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
      hinj hkn hnr]
    exact hcf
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

/-- **Flip-then-contract with the chord, ring obligation in the minimal counter-example.**
(`hG`) every contract ring of the image contract in `Gm` runs through the flipped E-link,
and (`hP1`, `hP2`) the image contract has no contract path between the two faces that the
new E-link joins. -/
theorem not_embed_reducible_flip_chord_G [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length)
    (hsp1 : Gc.Sparse (Gc.insertE [dc]))
    (hkn : Gc.Kernel rc (Gc.node dc)) (hnr : Gc.node (Gc.edge dc) ∉ rc)
    (hcf : ¬ Gc.CFace (Gc.node dc) (Gc.node (Gc.edge dc)))
    (hG : ∀ q, Gm.ContractRing (cc.map (embed Gc Gm rc h)) q →
      embed Gc Gm rc h dc ∈ q ∨ Gm.fed (embed Gc Gm rc h dc) ∈ q)
    (hP1 : ∀ t, ¬ Gm.ContractPath (cc.map (embed Gc Gm rc h))
      (Gm.fb1 (embed Gc Gm rc h dc)) (Gm.fa1 (embed Gc Gm rc h dc)) t)
    (hP2 : ∀ t, ¬ Gm.ContractPath (cc.map (embed Gc Gm rc h))
      (Gm.fa1 (embed Gc Gm rc h dc)) (Gm.fb1 (embed Gc Gm rc h dc)) t)
    (hcocl : ∀ et : List Color,
      (Gc.CcRingTraceNe (dc :: cc) rc.reverse (Gc.node dc) (Gc.node (Gc.edge dc)) et ∨
        Gc.CcRingTraceNe cc rc.reverse (Gc.node dc) (Gc.node (Gc.edge dc)) et) →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  classical
  have : Fintype Dm := Fintype.ofFinite Dm
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hsp := embed_sparse_off hemb hmin.planar hmin.plain hmin.bridgeless hmin.connected hcubm
    hmin.birkhoffRings hmin.pentagonal hpre
    (cc := [dc]) (fun x hx => hoff x (by simp only [insertE_cons, insertE_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> simp)) hsp1
  have hnc : ¬ Gm.CNode (embed Gc Gm rc h dc) (Gm.edge (embed Gc Gm rc h dc)) := by
    simp only [List.map_cons, List.map_nil, insertE_cons, insertE_nil, Sparse,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsp
    exact hsp.1 _ rfl
  have hflip := flipOK_of_cubic hcubm hnc
  have hd := embed_not_mem_insertE hemb hmin hpre hoff hdc
  have hnoring := hflip.noContractRing_flip hmin.plain hd hG hP1 hP2
  exact not_embed_reducible_flip_chord hemb hmin hpre hoff hdc hne1 hsp1 hkn hnr hcf hnoring hcocl

end EmbedNe

end Hypermap
end FourColor
