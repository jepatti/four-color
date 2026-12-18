-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Lean632.LiftTransfer

/-!
# A C-reducible configuration with a long, safe contract does not embed

`CReducibleLift` is the port's `CReducible` with the four-dart cap of
`ValidContract` (`size_le`, `triad`) replaced by `NoLongLift`.  The three
theorems below are the port's `embed_sparse`, `embed_contract` and
`not_embed_reducible` (Embed.lean), copied with only the hypothesis changed:
the first two only ever used the `sparse`/`off_ring` fields, and the third
gets its contract coloring from `contract_coloring_short` and
`contractRing_le_four` instead of `contract_coloring`.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm
open private edge_mem_insertE from FourColor.Embed

section Defs
variable {D : Type*} [Finite D] (G : Hypermap D)

/-- `G` is C-reducible with contract `cc` for the ring `r`, with the
four-dart cap replaced by the no-long-lift condition. -/
structure CReducibleLift (r cc : List D) : Prop where
  off_ring : ∀ x ∈ G.insertE cc, x ∉ r
  sparse : G.Sparse (G.insertE cc)
  one_le_size : 1 ≤ cc.length
  no_long_lift : G.NoLongLift r cc
  coclosure : ∀ et : List Color, G.CcRingTrace cc r.reverse et →
    KempeCoclosure (G.RingTrace r.reverse) et

end Defs

section EmbedContract

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- **The image of the contract is node-simple.**  This is the reference's
`embed_sparse`. -/
theorem embed_sparse_off (hemb : Gc.Embeddable rc) (hplanm : Gm.Planar) (hplainm : Gm.Plain)
    (hbridgem : Gm.Bridgeless) (hconnm : Gm.Connected) (hcubm : Gm.Cubic)
    (hBm : Gm.BirkhoffRings) (hpentm : Gm.Pentagonal)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc) (hsp : Gc.Sparse (Gc.insertE cc)) :
    Gm.Sparse (Gm.insertE (cc.map (embed Gc Gm rc h))) := by
  rw [insertE_map_embed hemb hplainm hcubm hpre]
  refine List.pairwise_map.mpr (hsp.imp_of_mem ?_)
  intro x y hx hy hxy hcn
  exact hxy (cnode_of_embed hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
    (hoff x hx) (hoff y hy) hcn)

/-- **The contract coloring of the target gives a contract ring trace matching
a coloring of the remainder map.**  This is the reference's `embed_contract`. -/
theorem embed_contract_off (hemb : Gc.Embeddable rc) (hplanm : Gm.Planar) (hplainm : Gm.Plain)
    (hbridgem : Gm.Bridgeless) (hconnm : Gm.Connected) (hcubm : Gm.Cubic)
    (hBm : Gm.BirkhoffRings) (hpentm : Gm.Pentagonal)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
    (hinj : Function.Injective (embdd Gc Gm rc h)) {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc) {k : Dm → Color}
    (hk : Gm.CcColoring (cc.map (embed Gc Gm rc h)) k) :
    ∃ et, Gc.CcRingTrace cc rc.reverse et ∧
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
    ⟨_, hk1cc, rfl⟩, ⟨fun w => k (embr Gc Gm rc h hemb w), ⟨?_, ?_⟩, ?_⟩⟩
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

/-- **A C-reducible configuration cannot be embedded in a minimal
counter-example.**  This is the reference's `not_embed_reducible`, and the last
link of the Four Color Theorem's reducibility half. -/
theorem not_embed_reducible_lift (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {cc : List Dc}
    (hcred : Gc.CReducibleLift rc cc) : False := by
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
    (fun q hq => contractRing_le_four hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm
      hpre hinj hcred.off_ring hcred.no_long_lift hq)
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

end EmbedContract

end Hypermap
end FourColor
