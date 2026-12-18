import FourColorGeometry.TH2.T2Ext

/-! # A hub of odd degree surrounded by two hexagons, an even and an odd run of pentagons is reducible

Wheel `6 5^(2α) 6 5^(2β+3)` (hub degree `2α + 2β + 5`, every odd degree `≥ 5`).  Contract: a spider
(hub, legs, one foot each) plus a four-edge chain from the ring through the second hexagon and the
next two pentagons back to the ring; no Kempe change.  With `TH.not_embed_two_six` (both runs odd)
and the block-word theorem `MW.not_embed_mixed`, this covers every wheel of two hexagons and
pentagons in which some pentagon run has length `≥ 3` or both runs are odd: the case of Winn's
theorem (1938) that a hub whose neighbors are pentagons and fewer than three hexagons is
reducible. -/

namespace FourColor
namespace TH2

open _root_.List Hypermap StromquistPort MW Color

variable (α β : ℕ)

/-- ring conditions in positions, from a coloring of the contracted map -/
theorem t2_pos {g : ℕ → Color}
    (hleg : ∀ j < (t2Mid α β).length + 2, LB α β j = true → ∀ x < rq (t2Mid α β) false + 1,
      FB α β x = true → WAdj (t2Mid α β) false (rq (t2Mid α β) false + 1) j x →
      g x = g (rq (t2Mid α β) false + 1 + ((t2Mid α β).length + 2)))
    (hch : ∀ k < 4, g (ch α β k) = g (ch α β (k + 1)))
    (hadj : ∀ x, 1 ≤ x → x < rq (t2Mid α β) false + 1 → g x ≠ g (x - 1))
    (hwr : g 0 ≠ g (rq (t2Mid α β) false + 1 - 1)) :
    let R := 2 * α + 2 * β + 7
    let f := fun p => g (posn R p)
    (∀ p < R, Foot α β p → f p = f 0) ∧ f (2 * α + 6) = f (2 * α + 3) ∧
      (∀ p, p + 1 < R → f p ≠ f (p + 1)) ∧ f (2 * α + 2 * β + 6) ≠ f 0 := by
  intro R f
  have hR : rq (t2Mid α β) false + 1 = R := by rw [rq_t2]
  have hL := t2Mid_len α β
  rw [hR] at hleg hadj hwr
  rw [hL] at hleg
  have leg0 : LB α β 0 = true := (LB_iff α β 0).mpr (Or.inl rfl)
  -- every foot position has the hub color
  have foot : ∀ p < R, Foot α β p → f p = g (R + (2 * α + 2 * β + 3 + 2)) := by
    intro p hp hf
    unfold Foot at hf
    simp only [f, posn]
    by_cases h0 : p = 0
    · subst h0
      exact hleg 0 (by omega) leg0 2 (by omega) ((FB_iff α β 2).mpr (Or.inr (Or.inl rfl)))
        ⟨by omega, Or.inl ⟨rfl, le_refl _⟩⟩
    by_cases h2 : p = 2
    · subst h2
      exact hleg 0 (by omega) leg0 0 (by omega) ((FB_iff α β 0).mpr (Or.inl rfl))
        ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩
    rw [if_neg (by omega)]
    refine hleg (p - 2) (by omega) ((LB_iff α β _).mpr (by unfold LP; omega)) _ (by omega)
      ((FB_iff α β _).mpr (by unfold FP; omega)) (wadj_t2' α β (by omega) (by omega) (Or.inr ⟨by omega,
        R + 2 - p, Or.inr ⟨by omega, rfl⟩, ?_, ?_⟩)) <;> split_ifs <;> omega
  refine ⟨fun p hp hf => (foot p hp hf).trans (foot 0 (by omega) (by unfold Foot; omega)).symm, ?_, ?_, ?_⟩
  · simp only [f, posn, if_neg (show ¬ (2 * α + 6 ≤ 2) by omega), if_neg (show ¬ (2 * α + 3 ≤ 2) by omega)]
    have e0 : ch α β 0 = R + 2 - (2 * α + 3) := by simp [ch]; omega
    have e4 : ch α β 4 = R + 2 - (2 * α + 6) := by simp [ch]; omega
    rw [← e0, ← e4]
    exact ((((hch 0 (by omega)).trans (hch 1 (by omega))).trans (hch 2 (by omega))).trans (hch 3 (by omega))).symm
  · intro p hp
    simp only [f, posn]
    by_cases h0 : p = 0
    · subst h0; simpa using hadj 2 (by omega) (by omega)
    by_cases h1 : p = 1
    · subst h1; simpa using hadj 1 (by omega) (by omega)
    by_cases h2 : p = 2
    · subst h2; simp only [show (2 : ℕ) ≤ 2 from le_refl _, if_true, show ¬ (2 + 1 ≤ 2) by omega,
        if_false, Nat.sub_self]
      rw [show R + 2 - (2 + 1) = R - 1 by omega]; exact hwr
    rw [if_neg (by omega), if_neg (by omega)]
    have := hadj (R + 2 - p) (by omega) (by omega)
    rwa [show R + 2 - p - 1 = R + 2 - (p + 1) by omega] at this
  · simp only [f, posn, if_neg (show ¬ (2 * α + 2 * β + 6 ≤ 2) by omega), show (0 : ℕ) ≤ 2 by omega,
      if_true]
    rw [show R + 2 - (2 * α + 2 * β + 6) = 3 by omega]
    simpa using hadj 3 (by omega) (by omega)

theorem hchR_t2 : ∀ k < 4, rq (t2Mid α β) false + 1 ≤ ch α β k ∨ rq (t2Mid α β) false + 1 ≤ ch α β (k + 1) := by
  intro k hk
  have := rq_t2 α β
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [ch] <;> omega

theorem hchC_t2 : ∀ k < 4, (ch α β k, ch α β (k + 1)) ∈ mwC (t2Mid α β) false ∨
    (ch α β (k + 1), ch α β k) ∈ mwC (t2Mid α β) false := by
  intro k hk
  have hR := rq_t2 α β
  have hL := t2Mid_len α β
  have hm := t2Mid_ne α β
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · left
    have e0 : ch α β 0 = 2 * β + 6 := by simp [ch]
    have e1 : ch α β (0 + 1) = rq (t2Mid α β) false + 1 + (2 * α + 1) := by simp [ch]; omega
    rw [e0, e1]
    apply mem_mwC_wheel hm (by omega)
    rw [show rq (t2Mid α β) false + 1 = 2 * α + 2 * β + 7 by omega]
    exact wadj_t2' α β (by omega) (by omega) (Or.inr ⟨by omega, 2 * β + 6, Or.inr ⟨by omega, rfl⟩,
      by split_ifs <;> omega, by split_ifs <;> omega⟩)
  · left
    have e1 : ch α β 1 = rq (t2Mid α β) false + 1 + (2 * α + 1) := by simp [ch]; omega
    have e2 : ch α β (1 + 1) = rq (t2Mid α β) false + 1 + (2 * α + 1) + 1 := by simp [ch]; omega
    rw [e1, e2]; exact mem_mwC_ww (by omega)
  · left
    have e1 : ch α β 2 = rq (t2Mid α β) false + 1 + (2 * α + 2) := by simp [ch]; omega
    have e2 : ch α β (2 + 1) = rq (t2Mid α β) false + 1 + (2 * α + 2) + 1 := by simp [ch]; omega
    rw [e1, e2]; exact mem_mwC_ww (by omega)
  · right
    have e0 : ch α β (3 + 1) = 2 * β + 3 := by simp [ch]
    have e1 : ch α β 3 = rq (t2Mid α β) false + 1 + (2 * α + 3) := by simp [ch]; omega
    rw [e0, e1]
    apply mem_mwC_wheel hm (by omega)
    rw [show rq (t2Mid α β) false + 1 = 2 * α + 2 * β + 7 by omega]
    exact wadj_t2' α β (by omega) (by omega) (Or.inr ⟨by omega, 2 * β + 3, Or.inr ⟨by omega, rfl⟩,
      by split_ifs <;> omega, by split_ifs <;> omega⟩)

/-- **The coclosure condition: every coloring of the contracted map extends (no Kempe change).** -/
theorem t2_hco : ∀ et : List Color,
    (cfmap (cfTwoSixOdd α β)).map.CcRingTrace (cfcontract (cfTwoSixOdd α β)) (cfring (cfTwoSixOdd α β)).reverse et →
    KempeCoclosure ((cfmap (cfTwoSixOdd α β)).map.RingTrace (cfring (cfTwoSixOdd α β)).reverse) et := by
  intro et ⟨k, hk', het⟩
  change (cpmap (mwProg (t2Mid α β) false)).map.CcColoring
    (listMask (cfcontractMask (cfT2 (t2Mid α β) false (LB α β) (FB α β) (ch α β)))
      (ctrenum (mwProg (t2Mid α β) false))) k at hk'
  change et = trace ((cpmap (mwProg (t2Mid α β) false)).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (mwProg (t2Mid α β) false)).map.RingTrace
    (cpmap (mwProg (t2Mid α β) false)).cpring.reverse.reverse) et
  rw [List.reverse_reverse, het]
  obtain ⟨g, hmap, hleg, hch, hadj, hwr⟩ := t2_cc_ring (t2Mid_ne α β) (hchR_t2 α β) (hchC_t2 α β) hk'
  erw [hmap]
  obtain ⟨hP1, hP2, hP3, hP4⟩ := t2_pos α β hleg hch hadj hwr
  have hR : rq (t2Mid α β) false + 1 = 2 * α + 2 * β + 7 := by rw [rq_t2]
  have hN := ntf_of_ext (colU_proper hP1 hP2 hP3 hP4)
  rw [hR, map_posn _ (by omega)] at hN
  rw [hR]
  intro P' _ hP'
  exact ⟨_, ringTrace_of_NTf (mw_isConfig _ _ (t2Mid_ne α β)) hN, hP'⟩

/-- **A face of odd degree `2α + 2β + 5` whose neighbors are two hexagons separated by an even
run `5^(2α)` and an odd run `5^(2β+3)` of pentagons does not embed in a minimal
counter-example.** -/
theorem not_embed_two_six_odd
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfTwoSixOdd α β)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfTwoSixOdd α β)).map Gm h
      {z | (cfmap (cfTwoSixOdd α β)).map.Kernel (cfring (cfTwoSixOdd α β)) z}) : False :=
  not_embed_t2_of_coclosure (good_t2 α β) (t2_hco α β) hmin hpre

end TH2
end FourColor

