import FourColorGeometry.TH3.W3Word
import FourColorGeometry.TH2.T2Good

/-! # The wheel `6 5 6 5^(2k)`: the spider contract satisfies the legality conditions -/

namespace FourColor
namespace TH3

open _root_.List MW TH2

variable (k : ℕ)

theorem hR_w3 : rq (w3Mid k) false + 1 = 2 * k + 5 := by rw [rq_w3]
theorem hN_w3 : (w3Mid k).length + 2 = 2 * k + 3 := by rw [w3Mid_len]

theorem ex_w3 (i : ℕ) (hi : i = 0 ∨ i = 2 * k + 1) :
    rq (w3Mid k) false + 1 + i ∈ mwEx (w3Mid k) false := by
  simp only [mwEx, mem_map, mem_filter, mem_range]
  refine ⟨i, ⟨?_, ?_⟩, rfl⟩
  · rw [w3Mid_len]; omega
  · rcases hi with rfl | rfl
    · rfl
    · rw [cons_append, getD_cons_succ]
      have := w3Mid_getD k (2 * k) (by omega)
      rw [getD_eq_getElem?_getD] at this ⊢
      rcases h : (w3Mid k ++ [false])[2 * k]? with _ | b
      · simp [w3Mid] at h
      · rw [h] at this; simp at this; simp [this]

theorem str_big {mid : List Bool} {last : Bool} {R n x y : ℕ} (h : Str mid last R n x y) (hy : R + n < y) :
    False := by
  have := str_bound h; omega

theorem good_w3 (hk : 2 ≤ k) : Good (w3Mid k) false (LB k) (FB k) (ch k) where
  hm := w3Mid_ne k
  hLL := by
    intro i j hi hj li lj hs
    have := str_wheel_wheel hi hj hs
    rw [LB_iff] at li lj; unfold LP at li lj
    rw [hN_w3] at this hi hj
    omega
  hF1 := by
    intro x i j hx fx hi hj li lj wi wj
    rw [LB_iff] at li lj; rw [FB_iff] at fx; unfold LP at li lj; unfold FP at fx
    rw [hN_w3] at hi hj; rw [hR_w3] at hx wi wj
    obtain ⟨-, A⟩ := wadj_w3 k hi wi
    obtain ⟨-, B⟩ := wadj_w3 k hj wj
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
    rw [hR_w3] at this hx hy
    omega
  hAp := by
    intro c x y hc hx hy fx fy hxy sx sy sh
    obtain ⟨hc1, hc2⟩ := str_hub_iff sh
    obtain ⟨i, rfl⟩ : ∃ i, c = rq (w3Mid k) false + 1 + i := ⟨c - (rq (w3Mid k) false + 1), by omega⟩
    have hi : i < (w3Mid k).length + 2 := by omega
    have wx := str_wheel_ring hi hx (str_symm (str_symm sx))
    have wy := str_wheel_ring hi hy sy
    have h0 : i ≠ 0 := fun e => hc (ex_w3 k i (Or.inl e))
    have h1 : i ≠ 2 * k + 1 := fun e => hc (ex_w3 k i (Or.inr e))
    rw [FB_iff] at fx fy; unfold FP at fx fy
    rw [hN_w3] at hi; rw [hR_w3] at hx hy wx wy
    obtain ⟨-, A⟩ := wadj_w3 k hi wx
    obtain ⟨-, B⟩ := wadj_w3 k hi wy
    rcases A with ⟨a1, a2⟩ | ⟨a1, e, he, a2, a3⟩
    · omega
    rcases B with ⟨b1, b2⟩ | ⟨b1, e', he', b2, b3⟩
    · omega
    split_ifs at a2 a3 b2 b3 <;> omega
  hai := by
    intro i j hi hj h
    simp only [ch] at h; omega
  hCsp := by
    intro i hi hS
    simp only [TH2.SpF, TH2.IsLeg, LB_iff, FB_iff, LP, FP, ch] at hS
    rw [hR_w3, hN_w3] at hS
    omega
  hCt := by
    intro i hi hs
    exact str_big hs (by rw [hR_w3, hN_w3]; simp only [ch]; omega)
  hCa := by
    intro c _ s0 _ _
    exact str_big s0 (by rw [hR_w3, hN_w3]; simp only [ch]; omega)
  hL0 := (LB_iff k 0).mpr (Or.inl rfl)
  hF0 := (FB_iff k 0).mpr (Or.inl rfl)

end TH3
end FourColor
