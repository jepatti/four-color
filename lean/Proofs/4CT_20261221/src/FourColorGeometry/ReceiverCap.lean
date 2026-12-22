-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColorGeometry.HubCapL
import FourColorGeometry.SlackHubcap

/-!
# Receiver hubcaps: bounding a face's charge PLUS the share units it may receive

For the native share rule, a receiver face `r` must absorb every `+1` neighbour. Let `Ds` be a list of
donor patterns (e.g. every box rotated to every spoke, masked). The port's converse turns each donor into a
target pattern seen from the receiver. This file proves: if a hubcap passes the port's check with the target list
extended by the converses of `Ds`, then at every hub `y` fitting the part

  `dscore y + Σ_{darts z of y} #(converses of Ds fitting at z) ≤ 0`.

Combined with `dcount_le_dbound1_target` (a donor fitting at a sender dart gives a target fit at the receiver
dart, the port's converse lemma for an arbitrary rule list) this bounds `dscore r + #(+1 neighbours of r)`.
Only `hubcapFit` is replaced by `hubcapFitL` (same checker, plain rule lists); no new kernel semantics.
-/

namespace FourColor.L

open FourColor FourColor.Hypermap

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D}

omit [Finite D] in
theorem dbound1_append (a b : List Part) (x : D) :
    G.dbound1 (a ++ b) x = G.dbound1 a x + G.dbound1 b x := by
  simp [dbound1, dcount, List.countP_append]

omit [Finite D] in
/-- the port's converse step for any donor list: donors fitting exactly at the sender dart `y` are matched by
their converses fitting at the receiver dart `x` -/
theorem dcount_le_dbound1_target {conv : Part → PRange × Part} (hplain : G.Plain)
    (hconv : G.ConverseSpec conv) {x : D} {n : ℕ} (hx : G.arity x = n) (Ds : List Part) :
    dcount (G.ExactFitp (G.invFace2 (G.edge (G.face (G.face x))))) Ds
      ≤ G.dbound1 (pickTargetDrules conv n Ds) x := by
  set y := G.invFace2 (G.edge (G.face (G.face x))) with hy
  have hkey : G.invFace2 (G.edge (G.face (G.face y))) = x := by
    rw [hy, G.face_face_invFace2, hplain.edge_edge, G.invFace2_face_face]
  induction Ds with
  | nil => simp [pickTargetDrules, dbound1]
  | cons r rs ih =>
    by_cases hr : G.ExactFitp y r
    · obtain ⟨hu, hfit⟩ := hconv r y hr
      rw [hkey, hx] at hu
      rw [hkey] at hfit
      rw [dcount_cons_pos hr, pickTargetDrules_cons_pos hu, dbound1,
        dcount_cons_pos hfit, ← dbound1]
      omega
    · rw [dcount_cons_neg hr]
      refine ih.trans ?_
      by_cases hu : (conv r).1.Mem n
      · rw [pickTargetDrules_cons_pos hu, dbound1, dbound1]
        exact dcount_le_cons _ _ _
      · rw [pickTargetDrules_cons_neg hu]

variable {redp : Part → Bool}

/-- the extended rule lists of a receiver check -/
def recvLists (conv : Part → PRange × Part) (n : ℕ) (Ds : List Part) : RuleLists n :=
  ⟨pickSourceDrules n theDrules, pickTargetDrules conv n theDrules ++ pickTargetDrules conv n Ds⟩

/-- **Receiver hubcap.** A passing hubcap for the extended target list bounds the charge of the hub plus the
converse fits of `Ds` around it by `0`. -/
theorem recv_le_of_hubcap {conv : Part → PRange × Part} {nhub : ℕ} (Ds : List Part)
    (hplain : G.Plain) (hconv : G.ConverseSpec conv)
    (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q)
    {x : D} {p : Part} {hc : Hubcap} (hsize : p.size = nhub) (h2 : 2 ≤ nhub)
    (hcover : hubcapCover nhub hc = true)
    (hfitc : hubcapFitL redp (recvLists conv nhub Ds) p hc = true) (hfit : G.ExactFitp x p) :
    G.dscore x + ((orbitList G.face x).map fun z => (G.dbound1 (pickTargetDrules conv nhub Ds) z : ℤ)).sum ≤ 0 := by
  have hx : G.arity x = nhub := by rw [hfit.1, hsize]
  set v := tallyHubcap hc with hv
  rw [hubcapCover, Bool.and_eq_true, Bool.and_eq_true] at hcover
  obtain ⟨⟨hvlen, hv0⟩, hcov⟩ := hcover
  have hvlen' : v.length = nhub := by simpa using hvlen
  have hvpos : ∀ k, k < nhub → 1 ≤ v.getD k 0 := by
    intro k hk
    have hk' : k < v.length := by omega
    have hmem : v[k] ∈ v := List.getElem_mem hk'
    have hne : v[k] ≠ 0 := by
      intro h0
      rw [h0] at hmem
      have hcontains : v.contains 0 = true := List.contains_iff_mem.mpr hmem
      rw [hcontains] at hv0
      simp at hv0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    omega
  have hx₁ : G.arity (G.invFace2 x) = nhub := by
    rw [invFace2_eq_iterate G x (by omega), G.arity_iterate_face, hx]
  have hbound := hubcapCoverRec_leL hredp hx h2 hfit hvlen' hc _ hcov hfitc (fun _ => le_rfl)
  set rf := recvLists conv nhub Ds with hrf
  have hfull : G.sumDb2 rf.target rf.source nhub v v (G.invFace2 x)
      = 2 * ∑ i ∈ Finset.range nhub, G.dbound2 rf.target rf.source (G.face^[i] (G.invFace2 x)) := by
    rw [sumDb2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := hvpos k (Finset.mem_range.mp hk)
    have hw : hubWeight (v.getD k 0) (v.getD k 0) = 2 := by
      unfold hubWeight
      split_ifs <;> omega
    rw [hw]
    push_cast
    ring
  rw [hfull] at hbound
  -- split the extended targets
  have hsplit : ∀ z, G.dbound2 rf.target rf.source z
      = G.dbound2 (pickTargetDrules conv nhub theDrules) (pickSourceDrules nhub theDrules) z
        + G.dbound1 (pickTargetDrules conv nhub Ds) z := by
    intro z; simp only [hrf, recvLists, dbound2, dbound1_append]; push_cast; ring
  simp only [hsplit, Finset.sum_add_distrib] at hbound
  -- the port's bound on the charge, at `s = dscore - 1`
  have hcf : G.CFace x (G.invFace2 x) := by
    rw [invFace2_eq_iterate G x (by omega)]
    exact ⟨(G.arity x - 2 : ℕ), by simp [Equiv.Perm.coe_pow]⟩
  have hcap := G.dscore_cap2S hplain hconv hx₁ (G.dscore x - 1) (by rw [← G.dscore_cface hcf]; omega)
  rw [sum_orbitList_face, hx₁] at hcap
  have horb : ((orbitList G.face x).map fun z => (G.dbound1 (pickTargetDrules conv nhub Ds) z : ℤ)).sum
      = ∑ i ∈ Finset.range nhub, (G.dbound1 (pickTargetDrules conv nhub Ds) (G.face^[i] (G.invFace2 x)) : ℤ) := by
    have hperm := G.perm_orbitList hcf
    rw [(hperm.map _).sum_eq, sum_orbitList_face, hx₁]
  rw [horb]
  omega

end Hypermap

end FourColor.L
