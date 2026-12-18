import FourColorGeometry.TH.THExt

/-! # A hub surrounded by two hexagons and two odd runs of pentagons is reducible

Wheel `6 5^a 6 5^b`, `a = 2α+1`, `b = 2β+1` (hub degree `a + b + 2`, every even degree `≥ 4`).
Contract: the spider plus the satellite on the second hexagon; no Kempe change.  This is the case
"both pentagon runs odd" of Winn's theorem (1938) that a hub whose neighbors are all pentagons and
hexagons, with fewer than three hexagons, is reducible. -/

namespace FourColor
namespace TH

open _root_.List Hypermap StromquistPort MW Color

/-- **The two-hexagon wheel with its contract.** -/
def cfTwoSix (α β : ℕ) : Config := cfTH (thMid α β) false (2 * α + 2)

variable (α β : ℕ)

theorem hs_th : 2 * α + 2 < (thMid α β).length + 2 := by rw [thMid_len]; omega

/-- ring conditions in positions, from a coloring of the contracted map -/
theorem th_pos {g : ℕ → Color}
    (hleg : ∀ j < (thMid α β).length + 2, legB (thMid α β) false j = true →
      ∀ x < rq (thMid α β) false + 1, x % 2 = 0 →
      WAdj (thMid α β) false (rq (thMid α β) false + 1) j x →
      g x = g (rq (thMid α β) false + 1 + ((thMid α β).length + 2)))
    (hsat : ∀ x y, x < rq (thMid α β) false + 1 → y < rq (thMid α β) false + 1 → x % 2 = 1 → y % 2 = 1 →
      WAdj (thMid α β) false (rq (thMid α β) false + 1) (2 * α + 2) x →
      WAdj (thMid α β) false (rq (thMid α β) false + 1) (2 * α + 2) y →
      2 * α + 2 < (thMid α β).length + 2 → g x = g y)
    (hadj : ∀ x, 1 ≤ x → x < rq (thMid α β) false + 1 → g x ≠ g (x - 1))
    (hwr : g 0 ≠ g (rq (thMid α β) false + 1 - 1)) :
    let R := 2 * α + 2 * β + 6
    let f := fun p => g (posn R p)
    (∀ p < R, p % 2 = 0 → p ≠ 2 * α + 4 → f p = f 0) ∧ f (2 * α + 5) = f (2 * α + 3) ∧
      (∀ p, p + 1 < R → f p ≠ f (p + 1)) := by
  intro R f
  have hR : rq (thMid α β) false + 1 = R := by rw [rq_th]
  have hL := thMid_len α β
  rw [hR] at hleg hsat hadj hwr
  rw [hL] at hleg hsat
  have spv := sp_th α β
  -- every even position except `2α+4` is a foot
  have foot : ∀ p < R, p % 2 = 0 → p ≠ 2 * α + 4 → f p = g (R + (2 * α + 2 * β + 2 + 2)) := by
    intro p hp he h4
    simp only [f, posn]
    by_cases h0 : p = 0
    · subst h0
      exact hleg 0 (by omega) (by simp [legB]) 2 (by omega) rfl ⟨by omega, Or.inl ⟨rfl, le_refl _⟩⟩
    by_cases h2 : p = 2
    · subst h2
      exact hleg 0 (by omega) (by simp [legB]) 0 (by omega) rfl ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩
    rw [if_neg (by omega)]
    by_cases hlo : p ≤ 2 * α + 2
    · refine hleg (p - 1) (by omega) ((legB_th α β _ (by omega)).mpr (by unfold LegP; omega)) _
        (by omega) (by omega) ⟨by omega, Or.inr ⟨by omega, ?_, ?_⟩⟩ <;>
        simp only [xe, show R + 2 - p ≠ 0 by omega, if_false] <;>
        rw [spv _ (by omega)] <;> split_ifs <;> omega
    · refine hleg (p - 2) (by omega) ((legB_th α β _ (by omega)).mpr (by unfold LegP; omega)) _
        (by omega) (by omega) ⟨by omega, Or.inr ⟨by omega, ?_, ?_⟩⟩ <;>
        simp only [xe, show R + 2 - p ≠ 0 by omega, if_false] <;>
        rw [spv _ (by omega)] <;> split_ifs <;> omega
  refine ⟨fun p hp he h4 => (foot p hp he h4).trans (foot 0 (by omega) rfl (by omega)).symm, ?_, ?_⟩
  · simp only [f, posn, if_neg (show ¬ (2 * α + 5 ≤ 2) by omega), if_neg (show ¬ (2 * α + 3 ≤ 2) by omega)]
    refine hsat _ _ (by omega) (by omega) (by omega) (by omega) ⟨by omega, Or.inr ⟨by omega, ?_, ?_⟩⟩
      ⟨by omega, Or.inr ⟨by omega, ?_, ?_⟩⟩ (by omega) <;>
      simp only [xe, show R + 2 - (2 * α + 5) ≠ 0 by omega, show R + 2 - (2 * α + 3) ≠ 0 by omega,
        if_false] <;>
      rw [spv _ (by omega)] <;> split_ifs <;> omega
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

/-- **The coclosure condition: every coloring of the contracted map extends (no Kempe change).** -/
theorem th_hco : ∀ et : List Color,
    (cfmap (cfTwoSix α β)).map.CcRingTrace (cfcontract (cfTwoSix α β)) (cfring (cfTwoSix α β)).reverse et →
    KempeCoclosure ((cfmap (cfTwoSix α β)).map.RingTrace (cfring (cfTwoSix α β)).reverse) et := by
  intro et ⟨k, hk', het⟩
  change (cpmap (mwProg (thMid α β) false)).map.CcColoring
    (listMask (cfcontractMask (cfTH (thMid α β) false (2 * α + 2))) (ctrenum (mwProg (thMid α β) false))) k at hk'
  change et = trace ((cpmap (mwProg (thMid α β) false)).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (mwProg (thMid α β) false)).map.RingTrace
    (cpmap (mwProg (thMid α β) false)).cpring.reverse.reverse) et
  rw [List.reverse_reverse, het]
  obtain ⟨g, hmap, hleg, hsat, hadj, hwr⟩ := th_cc_ring (thMid_ne α β) hk'
  erw [hmap]
  obtain ⟨hP1, hP2, hP3⟩ := th_pos α β hleg hsat hadj hwr
  have hR : rq (thMid α β) false + 1 = 2 * α + 2 * β + 6 := by rw [rq_th]
  have hN := ntf_of_ext (colT_proper hP1 hP2 hP3)
  rw [hR, map_posn _ (by omega)] at hN
  rw [hR]
  intro P' _ hP'
  exact ⟨_, ringTrace_of_NTf (mw_isConfig _ _ (thMid_ne α β)) hN, hP'⟩

/-- **A face whose neighbors are two hexagons separated by two odd runs of pentagons
(`6 5^(2α+1) 6 5^(2β+1)`, every even degree `≥ 4`) does not embed in a minimal
counter-example.** -/
theorem not_embed_two_six
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfTwoSix α β)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfTwoSix α β)).map Gm h
      {z | (cfmap (cfTwoSix α β)).map.Kernel (cfring (cfTwoSix α β)) z}) : False :=
  not_embed_th_of_coclosure (thMid_ne α β) (hbw_th α β) (hlw_th α β) (hs_th α β) (hls_th α β)
    (th_hco α β) hmin hpre

end TH
end FourColor
