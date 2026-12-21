-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.HubCap

/-!
# Hubcaps with slack: certifying `dscore ≤ s` with the port's own checker

The port's hubcap step shows `dscore x ≤ 0` at a hub fitting a part. For the native share rule we need
`dscore x ≤ 1` everywhere (phase 1 leaves at most one unit on a face). The only change is the starting budget of
the cover check: `2 * dboundK n - 1 - 2 * s` instead of `2 * dboundK n - 1`. The rule checks themselves
(`hubcapFit`) are unchanged, so every existing presentation tool applies with one constant changed.
-/

namespace FourColor

/-- the cover check with slack `s`: the hubcap's bounds leave the hub with charge at most `s` -/
def hubcapCoverS (nhub : ℕ) (s : ℤ) (hc : Hubcap) : Bool :=
  (tallyHubcap hc).length == nhub && !(tallyHubcap hc).contains 0 &&
    hubcapCoverRec (tallyHubcap hc) (2 * dboundK nhub - 1 - 2 * s) hc

theorem hubcapCoverS_zero (nhub : ℕ) (hc : Hubcap) : hubcapCoverS nhub 0 hc = hubcapCover nhub hc := by
  simp [hubcapCoverS, hubcapCover]

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D}

private theorem sum_map_le' {α : Type*} {l : List α} {f g : α → ℤ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- `dscore_cap2` with slack: a charge above `s` stays above `s` when transfers are replaced by their bounds -/
theorem dscore_cap2S {conv : Part → PRange × Part} (hplain : G.Plain) (hconv : G.ConverseSpec conv)
    {x : D} {n : ℕ} (hx : G.arity x = n) (s : ℤ) (hpos : s < G.dscore x) :
    s < dboundK n + ((orbitList G.face x).map
      (G.dbound2 (pickTargetDrules conv n theDrules) (pickSourceDrules n theDrules))).sum := by
  have hstep : ((orbitList G.face x).map G.dscore2).sum
      ≤ ((orbitList G.face x).map
        (G.dbound2 (pickTargetDrules conv n theDrules)
          (pickSourceDrules n theDrules))).sum := by
    rw [← G.sum_map_face_face x G.dscore2]
    refine sum_map_le' fun z hz => ?_
    exact G.dbound2_le hplain hconv (by rw [← G.arity_cface (mem_orbitList.mp hz)]; exact hx)
  rw [dscore] at hpos
  rw [G.dboundK_eq hx]
  linarith

variable {redp : Part → Bool}

/-- **Hubcap with slack.** If the slack-`s` cover and the unchanged fit check pass, no hub of charge `> s`
fits the part. With `s = 0` this is the port's `not_exactFitp_of_hubcap`. -/
theorem not_exactFitp_of_hubcapS {conv : Part → PRange × Part} {nhub : ℕ}
    {rf : DruleFork conv nhub} (hplain : G.Plain) (hconv : G.ConverseSpec conv)
    (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q)
    {x : D} {p : Part} {hc : Hubcap} (hsize : p.size = nhub) (h2 : 2 ≤ nhub)
    (s : ℤ) (hpos : s < G.dscore x) (hcover : hubcapCoverS nhub s hc = true)
    (hfitc : hubcapFit redp rf p hc = true) : ¬ G.ExactFitp x p := by
  intro hfit
  have hx : G.arity x = nhub := by rw [hfit.1, hsize]
  set v := tallyHubcap hc with hv
  rw [hubcapCoverS, Bool.and_eq_true, Bool.and_eq_true] at hcover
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
  have hbound := hubcapCoverRec_le hredp hx h2 hfit hvlen' hc _ hcov hfitc (fun _ => le_rfl)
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
  have hposx₁ : s < G.dscore (G.invFace2 x) := by
    have hcf : G.CFace x (G.invFace2 x) := by
      rw [invFace2_eq_iterate G x (by omega)]
      exact ⟨(G.arity x - 2 : ℕ), by simp [Equiv.Perm.coe_pow]⟩
    rwa [← G.dscore_cface hcf]
  have hcap := G.dscore_cap2S hplain hconv hx₁ s hposx₁
  rw [sum_orbitList_face, hx₁] at hcap
  rw [← rf.target_eq, ← rf.source_eq] at hcap
  rw [hfull] at hbound
  omega

end Hypermap

end FourColor
