import FourColorGeometry.TwoPhase

/-!
# The share rule stated once: local safety implies the second phase works

Phase 1 is the port's discharging (`dscore`). Phase 2 is ONE rule: every face left at charge `+1` gives its unit
to an adjacent face of negative charge, chosen by a matching. This file proves that the following two LOCAL facts
are enough to contradict the total charge 120:

* `hone`  : every face has charge at most `1` after phase 1;
* `hsafe` : every face at `+1` has an adjacent face `r` of negative charge whose deficit `-fscore r` is at least
  the number of `+1` faces adjacent to `r` (a *safe* receiver).

No rule list appears: the receiver is any adjacent negative face, and Hall's theorem does the bookkeeping.
A pinned variant (`false_of_local_safe_or_pinned`) allows faces without a safe neighbour, provided their pinned
receivers are never overfilled.
-/

namespace FourColor.Hypermap

open Finset

variable {D : Type*} [Finite D] (G : Hypermap D)

/-- two faces are adjacent when some dart of the first has its edge-mate in the second -/
def FAdj (q r : G.Face) : Prop := ∃ x : D, Quotient.mk _ x = q ∧ Quotient.mk _ (G.edge x) = r

section
variable [Fintype G.Face] [DecidableEq G.Face]
open Classical in
/-- the `+1` faces adjacent to `r` -/
noncomputable def plusNbrs (r : G.Face) : Finset G.Face :=
  univ.filter fun s => G.FAdj s r ∧ G.fscore s = 1

open Classical in
/-- the options of a face: its adjacent faces of negative charge -/
noncomputable def negOpts (q : G.Face) : Finset G.Face :=
  univ.filter fun r => G.FAdj q r ∧ G.fscore r < 0

/-- **The share rule, native form.** Charges at most `1` everywhere and a safe negative neighbour for every `+1`
face contradict planarity (total charge 120). -/
theorem false_of_local_safe (hG : G.PlanarPlainCubicConnected)
    (hone : ∀ q, G.fscore q ≤ 1)
    (hsafe : ∀ q, G.fscore q = 1 → ∃ r, G.FAdj q r ∧ G.fscore r < 0 ∧
      ((G.plusNbrs r).card : ℤ) ≤ - G.fscore r) : False := by
  classical
  refine G.false_of_hall hG (G.negOpts) (fun q hq => le_antisymm (hone q) hq)
    (fun q _ r hr => by simp only [negOpts, mem_filter] at hr; exact hr.2.2) ?_
  apply hall_of_safe
  intro s hs
  simp only [mem_filter, mem_univ, true_and] at hs
  obtain ⟨r, hadj, hneg, hcard⟩ := hsafe s (le_antisymm (hone s) hs)
  refine ⟨r, by simp [negOpts, hadj, hneg], ?_⟩
  have hsub : ((univ.filter fun q => 0 < G.fscore q).filter fun s' => r ∈ G.negOpts s') ⊆ G.plusNbrs r := by
    intro s' h; simp only [mem_filter, mem_univ, true_and, negOpts, plusNbrs] at h ⊢
    exact ⟨h.2.1, le_antisymm (hone s') h.1⟩
  have := card_le_card hsub
  unfold deficit; simp only [zero_sub]
  omega

/-- **Pinned variant.** A `+1` face either has a safe negative neighbour or is pinned to an adjacent negative face
`π q`; pinned faces never overfill their receiver. (The 608 check: 2,393 of 2,397 boxes safe, 4 pinned.) -/
theorem false_of_local_safe_or_pinned (hG : G.PlanarPlainCubicConnected)
    (π : G.Face → G.Face)
    (hone : ∀ q, G.fscore q ≤ 1)
    (hcase : ∀ q, G.fscore q = 1 →
      (∃ r, G.FAdj q r ∧ G.fscore r < 0 ∧ ((G.plusNbrs r).card : ℤ) ≤ - G.fscore r) ∨
      (G.FAdj q (π q) ∧ G.fscore (π q) < 0))
    (hpin : ∀ r, ((univ.filter fun q => G.fscore q = 1 ∧ π q = r).card : ℤ) ≤ - G.fscore r ∨
      0 ≤ G.fscore r ∧ ∀ q, G.fscore q = 1 → π q = r →
        ∃ r', G.FAdj q r' ∧ G.fscore r' < 0 ∧ ((G.plusNbrs r').card : ℤ) ≤ - G.fscore r') : False := by
  classical
  let S := univ.filter fun q => 0 < G.fscore q
  have h1 : ∀ q ∈ S, G.fscore q = 1 := fun q hq => by
    simp only [S, mem_filter, mem_univ, true_and] at hq; exact le_antisymm (hone q) hq
  -- a safe option in the sense of the abstract lemma
  have hsafe_abs : ∀ q r, G.FAdj q r → G.fscore r < 0 → ((G.plusNbrs r).card : ℤ) ≤ - G.fscore r →
      r ∈ G.negOpts q ∧ load S G.negOpts r ≤ deficit G.fscore (fun _ => 0) r := by
    intro q r hadj hneg hcard
    refine ⟨by simp [negOpts, hadj, hneg], ?_⟩
    have hsub : S.filter (fun s' => r ∈ G.negOpts s') ⊆ G.plusNbrs r := by
      intro s' h; simp only [S, mem_filter, mem_univ, true_and, negOpts, plusNbrs] at h ⊢
      exact ⟨h.2.1, le_antisymm (hone s') h.1⟩
    have := card_le_card hsub
    unfold load deficit; simp only [zero_sub]; omega
  refine G.false_of_hall hG (G.negOpts) (fun q hq => le_antisymm (hone q) hq)
    (fun q _ r hr => by simp only [negOpts, mem_filter] at hr; exact hr.2.2) ?_
  apply hall_of_safe_or_pinned G.fscore (fun _ => 0) S G.negOpts π
  · intro s hs
    rcases hcase s (h1 s hs) with ⟨r, ha, hn, hc⟩ | ⟨ha, hn⟩
    · exact Or.inl ⟨r, hsafe_abs s r ha hn hc⟩
    · exact Or.inr (by simp [negOpts, ha, hn])
  · intro r
    rcases hpin r with hc | ⟨hnn, hall⟩
    · have hsub : S.filter (fun s => (¬ ∃ r' ∈ G.negOpts s, load S G.negOpts r' ≤ deficit G.fscore (fun _ => 0) r')
          ∧ π s = r) ⊆ univ.filter fun q => G.fscore q = 1 ∧ π q = r := by
        intro s h; simp only [mem_filter, mem_univ, true_and] at h ⊢
        exact ⟨h1 s (by simp [S, h.1]), h.2.2⟩
      refine le_trans (card_le_card hsub) ?_
      unfold deficit; simp only [zero_sub]; omega
    · have hempty : S.filter (fun s => (¬ ∃ r' ∈ G.negOpts s, load S G.negOpts r' ≤ deficit G.fscore (fun _ => 0) r')
          ∧ π s = r) = ∅ := by
        apply filter_eq_empty_iff.2
        intro s hs ⟨hns, hπ⟩
        obtain ⟨r', ha, hn, hc⟩ := hall s (h1 s hs) hπ
        exact hns ⟨r', hsafe_abs s r' ha hn hc⟩
      rw [hempty]; simp
end

end FourColor.Hypermap
