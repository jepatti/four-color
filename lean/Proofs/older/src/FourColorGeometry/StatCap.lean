-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColorGeometry.ReceiverCap

/-!
# Static hubcaps with extra donors, split into what leaves and what arrives

`statLists conv n Ds` = the port's rules of arity `n` with the donors `Ds` added as sources and their converses
added as targets (the static form of a share bundle). A passing hubcap bounds
`dscore x + Σ_{darts z} (#converses fitting at z − #donors fitting at z) ≤ 0`.
`zLists` puts the donor converses in the source slot, so `checkDbound1L` on it bounds the inflow at one dart.
-/

namespace FourColor.L

open FourColor FourColor.Hypermap

/-- the static lists: port rules plus donors as sources and their converses as targets -/
def statLists (conv : Part → PRange × Part) (n : ℕ) (Ds : List Part) : RuleLists n :=
  ⟨pickSourceDrules n theDrules ++ pickSourceDrules n Ds, pickTargetDrules conv n theDrules ++ pickTargetDrules conv n Ds⟩

/-- the donor converses -/
def zLists (conv : Part → PRange × Part) (n : ℕ) (Ds : List Part) : List Part :=
  pickTargetDrules conv n Ds

/-- no rule of `T` can fit at a dart fitting `p`: none is forced, and each straddling one makes `p` reducible -/
def zeroCheck (redp : Part → Bool) (T : List Part) (p : Part) : Bool :=
  (sortDrules p T).nbForced == 0 &&
    checkDbound1Rec redp ((sortDrules p T).straddling.length + 1) p (sortDrules p T).straddling 0

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D}

omit [Finite D] in
theorem dbound1_pickSource {x : D} {n : ℕ} (hx : G.arity x = n) (rs : List Part) :
    G.dbound1 (pickSourceDrules n rs) x = dcount (G.ExactFitp x) rs := by
  rw [dbound1, pickSourceDrules, ← dcount_filter (fun p => decide (p.size = n)) (G.Fitp x) rs]
  refine dcount_congr (fun p => ?_) rs
  simp only [ExactFitp, hx, decide_eq_true_eq]
  exact and_congr_left' eq_comm

variable {redp : Part → Bool}

/-- **Static hubcap, split.** -/
theorem stat_le_of_hubcap {conv : Part → PRange × Part} {nhub : ℕ} (Ds : List Part)
    (hplain : G.Plain) (hconv : G.ConverseSpec conv)
    (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q)
    {x : D} {p : Part} {hc : Hubcap} (hsize : p.size = nhub) (h2 : 2 ≤ nhub)
    (hcover : hubcapCover nhub hc = true)
    (hfitc : hubcapFitL redp (statLists conv nhub Ds) p hc = true) (hfit : G.ExactFitp x p) :
    G.dscore x + ((orbitList G.face x).map fun z => (G.dbound1 (pickTargetDrules conv nhub Ds) z : ℤ)
      - G.dbound1 (pickSourceDrules nhub Ds) z).sum ≤ 0 := by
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
  set rf := statLists conv nhub Ds with hrf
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
  have hsplit : ∀ z, G.dbound2 rf.target rf.source z
      = G.dbound2 (pickTargetDrules conv nhub theDrules) (pickSourceDrules nhub theDrules) z
        + ((G.dbound1 (pickTargetDrules conv nhub Ds) z : ℤ) - G.dbound1 (pickSourceDrules nhub Ds) z) := by
    intro z; simp only [hrf, statLists, dbound2, dbound1_append]; push_cast; ring
  simp only [hsplit, Finset.sum_add_distrib] at hbound
  have hcf : G.CFace x (G.invFace2 x) := by
    rw [invFace2_eq_iterate G x (by omega)]
    exact ⟨(G.arity x - 2 : ℕ), by simp [Equiv.Perm.coe_pow]⟩
  have hcap := G.dscore_cap2S hplain hconv hx₁ (G.dscore x - 1) (by rw [← G.dscore_cface hcf]; omega)
  rw [sum_orbitList_face, hx₁] at hcap
  have horb : ((orbitList G.face x).map fun z => (G.dbound1 (pickTargetDrules conv nhub Ds) z : ℤ)
      - G.dbound1 (pickSourceDrules nhub Ds) z).sum
      = ∑ i ∈ Finset.range nhub, ((G.dbound1 (pickTargetDrules conv nhub Ds) (G.face^[i] (G.invFace2 x)) : ℤ)
        - G.dbound1 (pickSourceDrules nhub Ds) (G.face^[i] (G.invFace2 x))) := by
    have hperm := G.perm_orbitList hcf
    rw [(hperm.map _).sum_eq, sum_orbitList_face, hx₁]
  rw [horb]
  omega

omit [Finite D] in
theorem dbound1_zero_of_zeroCheck (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q)
    {T : List Part} {x : D} {p : Part} (hfit : G.ExactFitp x p) (h : zeroCheck redp T p = true) :
    G.dbound1 T x = 0 := by
  rw [zeroCheck, Bool.and_eq_true, beq_iff_eq] at h
  have h2 := checkDbound1Rec_le hredp _ _ _ p x hfit h.2
  rw [G.sort_dbound1_eq hfit.2 T, h.1]
  omega

/-- **Zero inflow.** If no donor converse can fit at any rotation of the part, none fits around the hub. -/
theorem sum_target_zero {conv : Part → PRange × Part} {nhub : ℕ} (Ds : List Part)
    (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q)
    {x : D} {p : Part} (hsize : p.size = nhub) (hfit : G.ExactFitp x p)
    (hz : (List.range nhub).all (fun i => zeroCheck redp (zLists conv nhub Ds) (Part.rot i p)) = true) :
    ((orbitList G.face x).map fun z => (G.dbound1 (pickTargetDrules conv nhub Ds) z : ℤ)).sum ≤ 0 := by
  have hx : G.arity x = nhub := by rw [hfit.1, hsize]
  rw [sum_orbitList_face, hx]
  refine Finset.sum_nonpos fun i hi => ?_
  have hi' : i < nhub := Finset.mem_range.mp hi
  have hc := List.all_eq_true.mp hz i (List.mem_range.mpr hi')
  have hfi : G.ExactFitp (G.face^[i] x) (Part.rot i p) :=
    (G.exact_fitp_rot (by rw [hsize]; omega) x).mp hfit
  have := dbound1_zero_of_zeroCheck hredp hfi hc
  simp only [zLists] at this ⊢
  omega

end Hypermap

end FourColor.L
