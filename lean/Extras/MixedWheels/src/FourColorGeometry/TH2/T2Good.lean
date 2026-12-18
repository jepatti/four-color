import FourColorGeometry.TH2.T2Word

/-! # The odd-hub two-hexagon wheel: the contract satisfies the legality conditions -/

namespace FourColor
namespace TH2

open _root_.List MW

variable (α β : ℕ)

theorem hR_t2 : rq (t2Mid α β) false + 1 = 2 * α + 2 * β + 7 := by rw [rq_t2]
theorem hN_t2 : (t2Mid α β).length + 2 = 2 * α + 2 * β + 5 := by rw [t2Mid_len]

theorem str_bound {mid : List Bool} {last : Bool} {R n x y : ℕ} (h : Str mid last R n x y) :
    x ≤ R + n ∧ y ≤ R + n := by
  str_split h <;> omega

theorem ex_t2 (i : ℕ) (hi : i = 0 ∨ i = 2 * α + 1) :
    rq (t2Mid α β) false + 1 + i ∈ mwEx (t2Mid α β) false := by
  simp only [mwEx, mem_map, mem_filter, mem_range]
  refine ⟨i, ⟨?_, ?_⟩, rfl⟩
  · rw [t2Mid_len]; omega
  · rcases hi with rfl | rfl
    · rfl
    · rw [cons_append, getD_cons_succ]
      have := t2Mid_getD α β (2 * α) (by omega)
      rw [getD_eq_getElem?_getD] at this ⊢
      rcases h : (t2Mid α β ++ [false])[2 * α]? with _ | b
      · simp [t2Mid] at h
      · rw [h] at this; simp at this; simp [this]

theorem good_t2 : Good (t2Mid α β) false (LB α β) (FB α β) (ch α β) where
  hm := t2Mid_ne α β
  hLL := by
    intro i j hi hj li lj hs
    have := str_wheel_wheel hi hj hs
    rw [LB_iff] at li lj; unfold LP at li lj
    rw [hN_t2] at this hi hj
    omega
  hF1 := by
    intro x i j hx fx hi hj li lj wi wj
    rw [LB_iff] at li lj; rw [FB_iff] at fx; unfold LP at li lj; unfold FP at fx
    rw [hN_t2] at hi hj; rw [hR_t2] at hx wi wj
    obtain ⟨-, A⟩ := wadj_t2 α β hi wi
    obtain ⟨-, B⟩ := wadj_t2 α β hj wj
    rcases A with ⟨a1, a2⟩ | ⟨a1, e, he, a2, a3⟩ <;>
    rcases B with ⟨b1, b2⟩ | ⟨b1, e', he', b2, b3⟩
    · omega
    · split_ifs at b2 b3 <;> omega
    · split_ifs at a2 a3 <;> omega
    · split_ifs at a2 a3 <;> split_ifs at b2 b3 <;> omega
  hFF := by
    intro x y hx hy fx fy hs
    have := str_ring_ring hx hy hs
    rw [FB_iff] at fx fy; unfold FP at fx fy
    rw [hR_t2] at this hx hy
    omega
  hAp := by
    intro c x y hc hx hy fx fy hxy sx sy sh
    obtain ⟨hc1, hc2⟩ := str_hub_iff sh
    obtain ⟨i, rfl⟩ : ∃ i, c = rq (t2Mid α β) false + 1 + i := ⟨c - (rq (t2Mid α β) false + 1), by omega⟩
    have hi : i < (t2Mid α β).length + 2 := by omega
    have wx := str_wheel_ring hi hx (str_symm (str_symm sx))
    have wy := str_wheel_ring hi hy sy
    have h0 : i ≠ 0 := fun e => hc (ex_t2 α β i (Or.inl e))
    have h1 : i ≠ 2 * α + 1 := fun e => hc (ex_t2 α β i (Or.inr e))
    rw [FB_iff] at fx fy; unfold FP at fx fy
    rw [hN_t2] at hi; rw [hR_t2] at hx hy wx wy
    obtain ⟨-, A⟩ := wadj_t2 α β hi wx
    obtain ⟨-, B⟩ := wadj_t2 α β hi wy
    rcases A with ⟨a1, a2⟩ | ⟨a1, e, he, a2, a3⟩
    · omega
    rcases B with ⟨b1, b2⟩ | ⟨b1, e', he', b2, b3⟩
    · omega
    split_ifs at a2 a3 b2 b3 <;> omega
  hai := by
    intro i j hi hj h
    simp only [ch] at h
    split_ifs at h <;> omega
  hCsp := by
    intro i hi hS
    simp only [SpF, IsLeg, LB_iff, FB_iff, LP, FP, ch] at hS
    rw [hR_t2, hN_t2] at hS
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp only [if_true, if_false, show (1 = 0) = False by simp, show (2 = 0) = False by simp,
        show (3 = 0) = False by simp, show (4 = 0) = False by simp, show (1 = 4) = False by simp,
        show (2 = 4) = False by simp, show (3 = 4) = False by simp] at hS <;> omega
  hCt := by
    intro i hi hs
    have hR := hR_t2 α β
    have hN := hN_t2 α β
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simp only [ch, show (0 + 2 = 0) = False by simp, show (0 + 2 = 4) = False by simp, if_true,
        if_false] at hs
      rw [show 2 * α + 2 * β + 7 + 2 * α + (0 + 2) = rq (t2Mid α β) false + 1 + (2 * α + 2) by omega] at hs
      have w := str_wheel_ring (by omega) (by omega) (str_symm hs)
      rw [hR] at w
      obtain ⟨-, A⟩ := wadj_t2 α β (by omega) w
      rcases A with ⟨a1, a2⟩ | ⟨a1, e, he, a2, a3⟩
      · omega
      · split_ifs at a2 a3 <;> omega
    · simp only [ch] at hs
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs
      rw [show 2 * α + 2 * β + 7 + 2 * α + 1 = rq (t2Mid α β) false + 1 + (2 * α + 1) by omega,
        show 2 * α + 2 * β + 7 + 2 * α + (1 + 2) = rq (t2Mid α β) false + 1 + (2 * α + 3) by omega] at hs
      have := str_wheel_wheel (by omega) (by omega) hs
      omega
    · have e2 : ch α β 2 = rq (t2Mid α β) false + 1 + (2 * α + 2) := by simp [ch]; omega
      have e4 : ch α β (2 + 2) = 2 * β + 3 := by simp [ch]
      rw [e2, e4] at hs
      have w := str_wheel_ring (mid := t2Mid α β) (last := false) (i := 2 * α + 2) (x := 2 * β + 3) (by omega) (by omega) hs
      rw [hR] at w
      obtain ⟨-, A⟩ := wadj_t2 α β (by omega) w
      rcases A with ⟨a1, a2⟩ | ⟨a1, e, he, a2, a3⟩
      · omega
      · split_ifs at a2 a3 <;> omega
  hCa := by
    intro c _ s0 _ s4
    have hR := hR_t2 α β
    have hN := hN_t2 α β
    simp only [ch, if_true, show (4 = 0) = False by simp, if_false] at s0 s4
    have b0 := str_bound s0
    by_cases hcR : c < rq (t2Mid α β) false + 1
    · have r0 := str_ring_ring hcR (by omega) s0
      have r4 := str_ring_ring hcR (by omega) s4
      omega
    by_cases hcH : c = rq (t2Mid α β) false + 1 + ((t2Mid α β).length + 2)
    · subst hcH; exact str_hub_ring (by omega) s0
    obtain ⟨i, rfl⟩ : ∃ i, c = rq (t2Mid α β) false + 1 + i := ⟨c - (rq (t2Mid α β) false + 1), by omega⟩
    have hi : i < (t2Mid α β).length + 2 := by omega
    have w0 := str_wheel_ring hi (by omega) s0
    have w4 := str_wheel_ring hi (by omega) s4
    rw [hR] at w0 w4; rw [hN] at hi
    obtain ⟨-, A⟩ := wadj_t2 α β hi w0
    obtain ⟨-, B⟩ := wadj_t2 α β hi w4
    rcases A with ⟨a1, a2⟩ | ⟨a1, e, he, a2, a3⟩
    · omega
    rcases B with ⟨b1, b2⟩ | ⟨b1, e', he', b2, b3⟩
    · omega
    split_ifs at a2 a3 b2 b3 <;> omega
  hL0 := (LB_iff α β 0).mpr (Or.inl rfl)
  hF0 := (FB_iff α β 0).mpr (Or.inl rfl)

end TH2
end FourColor
