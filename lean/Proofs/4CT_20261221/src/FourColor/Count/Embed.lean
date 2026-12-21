-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Count.Closed
import FourColor.Embed

/-!
# Counting-reducible configurations do not embed

`CountReducible Gc rc cc`: the contract `cc` is valid and every contract ring trace lies in the
*count* co-closure of the ring traces (weaker than the port's Kempe co-closure, so every
C-reducible configuration is count-reducible).  `not_embed_count_reducible` is the port's
`not_embed_reducible` (FourColor/Embed.lean) with `Kempe_count` in place of `Kempe_map`; the proof
text is the port's, line for line, apart from that one step.
-/

namespace FourColor
namespace Count

open Hypermap

/-- Count-reducibility of a configuration map with contract `cc`. -/
structure CountReducible {D : Type*} (G : Hypermap D) (r cc : List D) : Prop where
  base : G.ValidContract r cc
  coclosure : ∀ et : List Color, G.CcRingTrace cc r.reverse et →
    CountCoclosure (G.RingTrace r.reverse) et

theorem CReducible.countReducible {D : Type*} {G : Hypermap D} {r cc : List D}
    (h : G.CReducible r cc) : CountReducible G r cc :=
  ⟨h.base, fun et het => KempeCoclosure.countCoclosure (h.coclosure et het)⟩

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- The cotrace of the remainder map is count-closed (the port's `embed_closure`, counting form). -/
theorem embed_count_closure (hemb : Gc.Embeddable rc) (hplanm : Gm.Planar) (hplainm : Gm.Plain)
    (hcubm : Gm.Cubic) (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
    (hinj : Function.Injective (embdd Gc Gm rc h)) :
    CountClosed (embedCotrace Gc Gm rc h hemb hplainm hcubm hpre hinj) := by
  classical
  have : Fintype {x : Dm // x ∉ embdInner Gc Gm rc h hemb} := Fintype.ofFinite _
  refine Kempe_count _ _ ⟨⟨⟨plain_embr hemb hplainm hcubm hpre hinj,
    (cubic_embr hemb hplainm hcubm hpre hinj).rotate _⟩, ?_, ?_⟩,
    planar_embr hemb hplanm hplainm hcubm hpre hinj⟩
  · exact isCyclicChain_rotate.mpr (cycle_embr_ring hemb hplainm hcubm hpre hinj)
  · exact List.nodup_rotate.mpr (nodup_embr_ring hemb hinj)

/-- **A count-reducible configuration cannot be embedded in a minimal counter-example.** -/
theorem not_embed_count_reducible (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {cc : List Dc}
    (hcred : CountReducible Gc rc cc) : False := by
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
  obtain ⟨k, hk⟩ := hmin.contract_coloring hBm
    (embed_valid_contract hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre hinj
      hcred.base)
  obtain ⟨et, hetc, hetr⟩ :=
    embed_contract hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre hinj
      hcred.base hk
  -- C-reducibility turns that into a genuine coloring of the configuration
  obtain ⟨et', hetc', hetr'⟩ := hcred.coclosure et hetc _
    (embed_count_closure hemb hplanm hplainm hcubm hpre hinj) hetr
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


end Count
end FourColor
