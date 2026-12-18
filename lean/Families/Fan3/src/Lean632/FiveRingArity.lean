-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import Lean632.FiveRing

/-!
# The centre of a five-dart contract ring is a pentagon

`five_ring_center` with one more conclusion: the central face `y₀` has exactly five sides
(its neighbours are exactly the five faces of the ring).  Used by the arity-aware apex
condition of `LemmaB5X`.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm
open private diskFC_congr diskF_face_edge from FourColor.Contract

variable {D : Type*} [Finite D] {G : Hypermap D}

/-- **The centre of a five-dart contract ring is a pentagon.** -/
theorem five_ring_center_arity (hmin : G.MinimalCounterExample) (hB : G.BirkhoffRings)
    {cc : List D} (hsp : G.Sparse (G.insertE cc)) {p : List D} (hcr : G.ContractRing cc p)
    (hsize : p.length = 5) :
    ∃ y0 : D, ¬ G.Fband p y0 ∧ (∀ z : D, G.Fband p z → G.Adj y0 z) ∧ G.arity y0 = 5 := by
  classical
  have hplan := hmin.planar
  have hplain := hmin.plain
  have hbridge := hmin.bridgeless
  have hcubic := hmin.cubic
  have hconn := hmin.connected
  have hpent := hmin.pentagonal_of_birkhoff hB
  have hnt0 : G.NontrivialRing 0 p :=
    sparse_contract_ring hplan hplain hbridge hcubic hconn hsp hcr
  have hlen5 : p.length ≤ 5 := by omega
  have htriv1 : ¬ G.NontrivialRing 1 p := by
    have h := hB p hlen5 hcr.scycle
    have hif : (if p.length = 5 then (1 : ℕ) else 0) = 1 := by simp [hsize]
    rwa [hif] at h
  -- some face has all its neighbours in the band of the ring
  obtain ⟨y0, hy0⟩ : ∃ y0 : D, ∀ y : D, G.Adj y0 y → G.Fband p y := by
    by_contra hcon
    simp only [not_exists] at hcon
    have hne : ∀ y : D, ∃ w, G.Adj y w ∧ ¬ G.Fband p w := by
      intro y
      by_contra hc
      refine hcon y (fun w hw => ?_)
      by_contra hb
      exact hc ⟨w, hw, hb⟩
    obtain ⟨⟨u0, hu0⟩, ⟨u1, hu1⟩⟩ := nontrivialRing_zero_iff.mp hnt0
    refine htriv1 (nontrivialRing_one_iff.mpr ⟨?_, ?_⟩)
    · obtain ⟨w, ⟨z, huz, hzw⟩, hnb⟩ := hne u0
      obtain ⟨h1, h2⟩ := diskF_face_edge hbridge hu0 huz hzw hnb
      exact ⟨u0, G.face (G.edge z), hu0, h1, h2⟩
    · obtain ⟨w, ⟨z, huz, hzw⟩, hnb⟩ := hne u1
      have hz : G.DiskFC p z := (diskFC_congr huz).mp hu1
      refine ⟨u1, G.face (G.edge z), hu1, ⟨?_, ?_⟩, ?_⟩
      · intro hc
        exact hz.1 (by rw [← G.edgeK z]; exact diskN_node_iff.mpr hc)
      · rw [fband_face]
        exact fun hc => hnb ((Fband.congr hzw).mp hc)
      · intro hc
        have h1 : G.CFace z (G.face (G.edge z)) := huz.symm.trans hc
        exact hbridge z (h1.trans (G.cface_face (G.edge z)).symm)
  -- conversely every dart in the band of the ring is adjacent to that face
  have hfba : ∀ z : D, G.Fband p z → G.Adj y0 z := by
    intro z hz
    by_contra hnadj
    have hlt : G.faceCard (G.Fband (G.spokeRing y0)) < G.faceCard (G.Fband p) := by
      refine faceCard_lt_faceCard (fun w hw => hy0 w (fband_spokeRing.mp hw)) hz ?_
      intro w hw hcf
      exact hnadj ((adj_congr_right hcf y0).mp (fband_spokeRing.mp hw))
    rw [faceCard_fband_of_simple (scycle_spokeRing hplan hplain hbridge hcubic hB y0).simple,
      faceCard_fband_of_simple hcr.scycle.simple, length_spokeRing, hsize] at hlt
    have := hpent y0
    omega
  have har : G.arity y0 = 5 := by
    have hc : G.faceCard (G.Fband (G.spokeRing y0)) = G.faceCard (G.Fband p) :=
      faceCard_congr (fun z => ⟨fun hw => hy0 z (fband_spokeRing.mp hw),
        fun hz => fband_spokeRing.mpr (hfba z hz)⟩)
    rw [faceCard_fband_of_simple (scycle_spokeRing hplan hplain hbridge hcubic hB y0).simple,
      faceCard_fband_of_simple hcr.scycle.simple, length_spokeRing, hsize] at hc
    exact hc
  refine ⟨y0, fun hy => ?_, hfba, har⟩
  -- `y0` on the ring would be adjacent to itself: a bridge
  obtain ⟨z, hyz, hzy⟩ := hfba y0 hy
  exact hbridge z (hyz.symm.trans hzy.symm)

end Hypermap
end FourColor

#print axioms FourColor.Hypermap.five_ring_center_arity
