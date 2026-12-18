import FourColor.Genred.FlipSepMergeChain
import FourColor.Genred.FlipApex

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The apex faces of both flips are different, for every program on the hexagon seed

`hcfm` and `hcfs` of `SepMerge.not_embed_sepMerge` for every prefix program: the faces of
`node d` and `node (edge d)` differ, for `d = mD cp1` (the merged E-link) and `d = sD cp1`
(the separating one).  Both come from bridgelessness of a flipped configuration map, as in
`Seed.not_cface_apex`: the once flipped map is presented by `seedA`, the twice flipped one by
`seed2`.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

namespace SepMerge
open Seed2

variable (cp1 : CProg) (h1 : ∀ s ∈ cp1, s.IsConfig)
include h1

theorem cubic_of {seed : CProg} (hs : CubicProg seed) : CubicProg (cp1.reverseAux seed) := by
  rw [List.reverseAux_eq]
  intro s hm
  rcases List.mem_append.mp hm with hm | hm
  · exact (h1 s (List.mem_reverse.mp hm)).isCubic
  · exact hs s hm

/-- **`hcfm`**: the faces at the two ends of the merged E-link are different. -/
theorem not_cface_apex_m :
    ¬ (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1))
      ((cpmap (cp1.reverseAux seedS)).map.node ((cpmap (cp1.reverseAux seedS)).map.edge (mD cp1))) := by
  classical
  have : Fintype (cpmap (cp1.reverseAux seedS)).Dart := Fintype.ofFinite _
  have hS : CubicProg seedS := by simp [CubicProg, CpStep.IsCubic]
  have hA : CubicProg seedA := by simp [CubicProg, CpStep.IsCubic]
  exact (flipOK_m cp1 h1).not_cface_apex (cpmap_plain (cubic_of cp1 h1 hS))
    ((rA.run cp1 h1).iso.bridgeless (cpmap_bridgeless (cubic_of cp1 h1 hA)))

/-- **`hcfs`**: the faces at the two ends of the separating E-link are different. -/
theorem not_cface_apex_s :
    ¬ (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node (sD cp1))
      ((cpmap (cp1.reverseAux seedS)).map.node ((cpmap (cp1.reverseAux seedS)).map.edge (sD cp1))) := by
  classical
  set G := (cpmap (cp1.reverseAux seedS)).map
  have : Fintype (cpmap (cp1.reverseAux seedS)).Dart := Fintype.ofFinite _
  have hS : CubicProg seedS := by simp [CubicProg, CpStep.IsCubic]
  have h2 : CubicProg seed2 := by simp [CubicProg, CpStep.IsCubic]
  have hp : G.Plain := cpmap_plain (cubic_of cp1 h1 hS)
  have ha := apart cp1 h1
  have hfm := flipOK_m cp1 h1
  have hfs' : (G.flip (mD cp1)).FlipOK (sD cp1) := ha.flipOK (flipOK_s cp1 h1)
  obtain ⟨j, -, -⟩ := exists_iso cp1 h1 false
  have hb : ((G.flip (mD cp1)).flip (sD cp1)).Bridgeless :=
    j.bridgeless (cpmap_bridgeless (cubic_of cp1 h1 h2))
  have := hfs'.not_cface_apex (flip_plain _ _ hp) hb
  intro hc
  exact this ((ha.cface_iff hfm hp).mpr hc)

omit h1 in
/-- `not_embed_sepMerge` with `hcfs` and `hcfm` discharged. -/
theorem not_embed_sepMerge' (cp1 : CProg) (h1 : ∀ s ∈ cp1, s.IsConfig) (b : Bool)
    (hcfg : ConfigProg (cp1.reverseAux seedS))
    {Dm : Type*} [Finite Dm] [DecidableEq Dm] {Gm : Hypermap Dm}
    {h : (cpmap (cp1.reverseAux seedS)).Dart → Dm}
    (hemb : (cpmap (cp1.reverseAux seedS)).map.Embeddable
      (cpmap (cp1.reverseAux seedS)).cpring.reverse)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cpmap (cp1.reverseAux seedS)).map Gm h
      {z | (cpmap (cp1.reverseAux seedS)).map.Kernel
        (cpmap (cp1.reverseAux seedS)).cpring.reverse z})
    (hoffs : ∀ x ∈ (cpmap (cp1.reverseAux seedS)).map.flipSupp (sD cp1),
      x ∉ (cpmap (cp1.reverseAux seedS)).cpring.reverse)
    (hoffm : ∀ x ∈ (cpmap (cp1.reverseAux seedS)).map.flipSupp (mD cp1),
      x ∉ (cpmap (cp1.reverseAux seedS)).cpring.reverse)
    (hsps : (cpmap (cp1.reverseAux seedS)).map.Sparse
      ((cpmap (cp1.reverseAux seedS)).map.insertE [sD cp1]))
    (hspm : (cpmap (cp1.reverseAux seedS)).map.Sparse
      ((cpmap (cp1.reverseAux seedS)).map.insertE [mD cp1]))
    (hkns : (cpmap (cp1.reverseAux seedS)).map.Kernel (cpmap (cp1.reverseAux seedS)).cpring.reverse
      ((cpmap (cp1.reverseAux seedS)).map.node (sD cp1)))
    (hknm : (cpmap (cp1.reverseAux seedS)).map.Kernel (cpmap (cp1.reverseAux seedS)).cpring.reverse
      ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1)))
    (hkA : (cpmap (cp1.reverseAux seedS)).map.Kernel (cpmap (cp1.reverseAux seedS)).cpring.reverse
      (mD cp1))
    (hoffZ : (cpmap (cp1.reverseAux seedS)).map.edge
        ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1))
      ∉ (cpmap (cp1.reverseAux seedS)).cpring.reverse)
    (hDZ : ¬ (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node ((cpmap (cp1.reverseAux seedS)).map.edge (mD cp1)))
      ((cpmap (cp1.reverseAux seedS)).map.node ((cpmap (cp1.reverseAux seedS)).map.edge
        ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1)))))
    (hC1 : ¬ (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1))
      ((cpmap (cp1.reverseAux seedS)).map.node (sD cp1)))
    (hC2 : ¬ (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1))
      ((cpmap (cp1.reverseAux seedS)).map.node ((cpmap (cp1.reverseAux seedS)).map.edge (sD cp1))))
    (hchk : ∀ et : List Color,
      (cpmap (cp1.reverseAux seed2)).map.CcRingTrace
        (cfcontract ⟨b, [ctrmsize (cp1.reverseAux seed2) - 3], cp1.reverseAux seed2⟩)
        (cpmap (cp1.reverseAux seed2)).cpring et →
      KempeCoclosure ((cpmap (cp1.reverseAux seedS)).map.RingTrace
        (cpmap (cp1.reverseAux seedS)).cpring) et) : False :=
  not_embed_sepMerge cp1 h1 b hcfg hemb hmin hpre hoffs hoffm hsps hspm hkns
    (not_cface_apex_s cp1 h1) hknm (not_cface_apex_m cp1 h1) hkA hoffZ hDZ hC1 hC2 hchk

omit h1 in
/-- `edge (node x)` lies in the face of `x`. -/
theorem cface_edge_node' {D : Type*} [Finite D] (G : Hypermap D) (x : D) :
    G.CFace (G.edge (G.node x)) x := ⟨1, by rw [zpow_one]; exact G.nodeK x⟩

omit h1 in
/-- Seed: the face of `node d2S` contains `d1S`, and the face of `node d1S` contains `d2S`. -/
theorem seed_cface_ns : MS.map.CFace (MS.map.node d2S) d1S := by
  have key : ∀ G : Hypermap T4, (∀ u, G.node u = n4s u) → (∀ u, G.edge u = e4 u) →
      G.CFace (G.node d2S) d1S := by
    intro G hn he
    have c := fun x => cface_edge_node' G x
    have e1 : G.edge (G.node (G.node d2S)) = e4 (n4s (n4s d2S)) := by rw [hn, hn, he]
    have e2 : G.edge (G.node (e4 (n4s (n4s d2S)))) = e4 (n4s (e4 (n4s (n4s d2S)))) := by rw [hn, he]
    have e3 : G.edge (G.node (e4 (n4s (e4 (n4s (n4s d2S)))))) = d1S := by
      rw [hn, he]; decide
    have h1 := c (G.node d2S); rw [e1] at h1
    have h2 := c (e4 (n4s (n4s d2S))); rw [e2] at h2
    have h3 := c (e4 (n4s (e4 (n4s (n4s d2S))))); rw [e3] at h3
    exact ((h3.trans h2).trans h1).symm
  exact key MS.map nodeS edgeS

omit h1 in
theorem seed_cface_nm : MS.map.CFace (MS.map.node d1S) d2S := by
  have key : ∀ G : Hypermap T4, (∀ u, G.node u = n4s u) → (∀ u, G.edge u = e4 u) →
      G.CFace (G.node d1S) d2S := by
    intro G hn he
    have c := fun x => cface_edge_node' G x
    have e1 : G.edge (G.node (G.node d1S)) = e4 (n4s (n4s d1S)) := by rw [hn, hn, he]
    have e2 : G.edge (G.node (e4 (n4s (n4s d1S)))) = e4 (n4s (e4 (n4s (n4s d1S)))) := by rw [hn, he]
    have e3 : G.edge (G.node (e4 (n4s (e4 (n4s (n4s d1S)))))) = d2S := by
      rw [hn, he]; decide
    have h1 := c (G.node d1S); rw [e1] at h1
    have h2 := c (e4 (n4s (n4s d1S))); rw [e2] at h2
    have h3 := c (e4 (n4s (e4 (n4s (n4s d1S))))); rw [e3] at h3
    exact ((h3.trans h2).trans h1).symm
  exact key MS.map nodeS edgeS

/-- **The kernel apex of the separating flip is the face of `mD`**: `node (sD cp1)` and
`mD cp1` lie in the same face. -/
theorem cface_node_s :
    (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node (sD cp1)) (mD cp1) := by
  have hc : CubicProg cp1 := fun s hs => (h1 s hs).isCubic
  rw [sD, ← node_injcp cp1 hc seedS _ offRing_d2S.off1]
  exact (cface_injcp cp1 hc seedS _ _).mpr seed_cface_ns

/-- **The kernel apex of the merged flip is the face of `sD`**: `node (mD cp1)` and `sD cp1`
lie in the same face. -/
theorem cface_node_m :
    (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1)) (sD cp1) := by
  have hc : CubicProg cp1 := fun s hs => (h1 s hs).isCubic
  rw [mD, ← node_injcp cp1 hc seedS _ offRing_d1S.off1]
  exact (cface_injcp cp1 hc seedS _ _).mpr seed_cface_nm

end SepMerge
end FourColor
