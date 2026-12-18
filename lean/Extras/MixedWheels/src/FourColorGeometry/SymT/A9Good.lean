import FourColorGeometry.SymT.A9Word
import FourColorGeometry.TH2.T2B
import FourColorGeometry.TH2.T2Good
import FourColorGeometry.MW.MWLegal

/-!
# Winn's wheels `6 5 6 X` (A9): the spider contract is legal

Legs: the even wheel faces (the hub degree is even, so the lone pentagon `L` is not one).
Feet (ring names): `0`, `2` and the odd names `≥ 5`, i.e. every even ring position except `R - 1`.
The Kempe chain of `TH2` is not used: it sits on phantom vertices beyond the map.
-/

namespace FourColor
namespace SymT

open _root_.List MW TH2

/-- two wheel faces touching the same ring name are equal, consecutive, or the first and the last -/
theorem wadj_pair {mid : List Bool} {last : Bool} {i j x : ℕ} (hi : i < mid.length + 2) (hj : j < mid.length + 2)
    (wi : WAdj mid last (rq mid last + 1) i x) (wj : WAdj mid last (rq mid last + 1) j x) :
    i = j ∨ i = j + 1 ∨ j = i + 1 ∨ (i = 0 ∧ j = mid.length + 1) ∨ (j = 0 ∧ i = mid.length + 1) := by
  have hrq := rq_ge mid last
  have hfull := Sp_full (mid := mid) (last := last)
  -- one face `k ≥ 1` and face 0
  have one0 : ∀ k, 1 ≤ k → k < mid.length + 2 → x ≤ 2 → WAdj mid last (rq mid last + 1) k x →
      k = 1 ∨ k = mid.length + 1 := by
    intro k hk1 hk hx2 w
    unfold WAdj at w
    obtain ⟨hx, w2⟩ := w
    rcases w2 with ⟨h0, -⟩ | ⟨-, hlo, hhi⟩
    · omega
    simp only [xe] at hlo hhi
    split_ifs at hlo hhi with hx0
    · left
      by_contra hne
      have := Sp_strict (mid := mid) (last := last) (show 0 < k - 1 by omega) (show k - 1 ≤ mid.length + 1 by omega)
      rw [Sp_zero] at this; omega
    · right
      by_contra hne
      have := Sp_strict (mid := mid) (last := last) (show k < mid.length + 1 by omega) (le_refl _)
      omega
  have wi0 := wi
  have wj0 := wj
  unfold WAdj at wi wj
  obtain ⟨hx, wi'⟩ := wi
  obtain ⟨-, wj'⟩ := wj
  rcases wi' with ⟨rfl, hx2⟩ | ⟨hi1, a1, a2⟩ <;> rcases wj' with ⟨rfl, hx2'⟩ | ⟨hj1, b1, b2⟩
  · left; rfl
  · rcases one0 j hj1 hj hx2 wj0 with h | h
    · right; right; left; omega
    · right; right; right; left; exact ⟨rfl, h⟩
  · rcases one0 i hi1 hi hx2' wi0 with h | h
    · right; left; omega
    · right; right; right; right; exact ⟨rfl, h⟩
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne (show i ≠ j by omega) with hlt | hlt
    · have h1 := Sp_strict (mid := mid) (last := last) (show i < j - 1 by omega) (show j - 1 ≤ mid.length + 1 by omega)
      have h2 := Sp_mono (mid := mid) (last := last) (show j ≤ mid.length + 1 by omega)
      rw [hfull] at h2
      omega
    · have h1 := Sp_strict (mid := mid) (last := last) (show j < i - 1 by omega) (show i - 1 ≤ mid.length + 1 by omega)
      have h2 := Sp_mono (mid := mid) (last := last) (show i ≤ mid.length + 1 by omega)
      rw [hfull] at h2
      omega

variable (xb : List Bool) (b : Bool)

/-- legs: even wheel faces -/
def LA (i : ℕ) : Bool := decide (i % 2 = 0 ∧ i < (a9Mid xb b).length + 2)
/-- feet: ring names `0`, `2`, odd `≥ 5` -/
def FA (x : ℕ) : Bool := decide (x = 0 ∨ x = 2 ∨ (5 ≤ x ∧ x % 2 = 1 ∧ x < 2 * xb.length + 5))
/-- the phantom chain -/
def chA (i : ℕ) : ℕ := 2 * xb.length + (a9Mid xb b).length + 20 + i

theorem LA_iff (i : ℕ) : LA xb b i = true ↔ i % 2 = 0 ∧ i < (a9Mid xb b).length + 2 := by simp [LA]
theorem FA_iff (x : ℕ) : FA xb x = true ↔ (x = 0 ∨ x = 2 ∨ (5 ≤ x ∧ x % 2 = 1 ∧ x < 2 * xb.length + 5)) := by
  simp [FA]

theorem hR_a9 : rq (a9Mid xb b) false + 1 = 2 * xb.length + 5 := by rw [rq_a9]

theorem n_even (hpar : (xb ++ [b]).count true % 2 = 0) : ((a9Mid xb b).length + 2) % 2 = 0 := by
  rw [a9Mid_len]; rw [count_append] at hpar; cases b <;> simp at hpar ⊢ <;> omega

theorem str_big' {mid : List Bool} {last : Bool} {R n x y : ℕ} (h : Str mid last R n x y) (hy : R + n < y) :
    False := by
  have := str_bound h; omega

theorem ex_pent {c : ℕ} (hc : c ∉ mwEx (a9Mid xb b) false) {i : ℕ} (hi : i < (a9Mid xb b).length + 2)
    (he : c = rq (a9Mid xb b) false + 1 + i) :
    1 ≤ i ∧ ((a9Mid xb b) ++ [false]).getD (i - 1) true = false := by
  subst he
  have hg : (true :: (a9Mid xb b) ++ [false]).getD i false = false := by
    by_contra h
    apply hc
    simp only [mwEx, mem_map, mem_filter, mem_range]
    exact ⟨i, ⟨hi, by simpa using h⟩, rfl⟩
  rcases i with _ | i
  · simp at hg
  · refine ⟨by omega, ?_⟩
    simp only [cons_append, getD_cons_succ] at hg
    simp only [Nat.add_sub_cancel]
    rw [getD_eq_getElem?_getD] at hg ⊢
    rw [getElem?_eq_getElem (by simp at hi ⊢; omega)] at hg ⊢
    simpa using hg

theorem good_a9 (hpar : (xb ++ [b]).count true % 2 = 0) : Good (a9Mid xb b) false (LA xb b) (FA xb) (chA xb b) where
  hm := a9Mid_ne xb b
  hLL := by
    intro i j hi hj li lj hs
    have := str_wheel_wheel hi hj hs
    have hn := n_even xb b hpar
    rw [LA_iff] at li lj
    omega
  hF1 := by
    intro x i j hx fx hi hj li lj wi wj
    have := wadj_pair hi hj wi wj
    have hn := n_even xb b hpar
    rw [LA_iff] at li lj
    omega
  hFF := by
    intro x y hx hy fx fy hs
    have := str_ring_ring hx hy hs
    rw [FA_iff] at fx fy
    rw [hR_a9] at this hx hy
    omega
  hAp := by
    intro c x y hc hx hy fx fy hxy sx sy sh
    obtain ⟨hc1, hc2⟩ := str_hub_iff sh
    obtain ⟨i, rfl⟩ : ∃ i, c = rq (a9Mid xb b) false + 1 + i := ⟨c - (rq (a9Mid xb b) false + 1), by omega⟩
    have hi : i < (a9Mid xb b).length + 2 := by omega
    have wx := str_wheel_ring hi hx sx
    have wy := str_wheel_ring hi hy sy
    obtain ⟨hi1, hpent⟩ := ex_pent xb b hc hi rfl
    have hsp := Sp_succ (mid := a9Mid xb b) (last := false) (i - 1) (by omega)
    rw [hpent, show i - 1 + 1 = i by omega] at hsp
    simp only [pk] at hsp
    have hfull := Sp_full (mid := a9Mid xb b) (last := false)
    have hmono := Sp_mono (mid := a9Mid xb b) (last := false) (show i ≤ (a9Mid xb b).length + 1 by omega)
    rw [FA_iff] at fx fy
    have hR := hR_a9 xb b
    obtain ⟨-, (⟨h0, -⟩ | ⟨-, a1, a2⟩)⟩ := wx
    · omega
    obtain ⟨-, (⟨h0, -⟩ | ⟨-, b1, b2⟩)⟩ := wy
    · omega
    simp only [xe] at a1 a2 b1 b2
    split_ifs at a1 a2 b1 b2 <;> simp at hsp <;> omega
  hai := by
    intro i j hi hj h
    simp only [chA] at h; omega
  hCsp := by
    intro i hi hS
    simp only [TH2.SpF, TH2.IsLeg, LA_iff, FA_iff, chA] at hS
    rw [hR_a9] at hS
    omega
  hCt := by
    intro i hi hs
    exact str_big' hs (by rw [hR_a9]; simp only [chA]; omega)
  hCa := by
    intro c _ s0 _ _
    exact str_big' s0 (by rw [hR_a9]; simp only [chA]; omega)
  hL0 := (LA_iff xb b 0).mpr ⟨rfl, by omega⟩
  hF0 := (FA_iff xb 0).mpr (Or.inl rfl)

theorem Sp_block {j : ℕ} (hj : j ≤ xb.length) :
    MW.Sp (a9Mid xb b) false (faces (xb.take j)).length = 2 * j := by
  have e : a9Mid xb b ++ [false] = faces (xb.take j) ++ (faces (xb.drop j) ++ faces [b] ++ [false]) := by
    rw [a9Mid, faces_append]
    conv_lhs => rw [← take_append_drop j xb, faces_append]
    simp
  unfold MW.Sp
  rw [e, take_left' rfl, faces_pk, length_take]; omega

theorem faces_take_le {j : ℕ} : (faces (xb.take j)).length ≤ (faces xb).length := by
  conv_rhs => rw [← take_append_drop j xb]
  rw [faces_append, length_append]; omega

theorem faces_take_pos {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ xb.length) : 1 ≤ (faces (xb.take j)).length := by
  obtain ⟨b, l, hb⟩ : ∃ b l, xb.take j = b :: l := by
    cases h : xb.take j with
    | nil =>
      have := congrArg length h
      rw [length_take, length_nil] at this
      have : min j xb.length = j := Nat.min_eq_left hj
      omega
    | cons b l => exact ⟨b, l, rfl⟩
  rw [hb, faces_cons]; cases b <;> simp

/-- **Every foot touches a leg.** -/
theorem foot_leg (hpar : (xb ++ [b]).count true % 2 = 0) {x : ℕ} (hx : x < 2 * xb.length + 5) (fx : FA xb x = true) :
    ∃ j < (a9Mid xb b).length + 2, LA xb b j = true ∧ WAdj (a9Mid xb b) false (rq (a9Mid xb b) false + 1) j x := by
  have hR := hR_a9 xb b
  have hn := n_even xb b hpar
  rw [FA_iff] at fx
  rcases fx with rfl | rfl | ⟨h5, hodd', -⟩
  · exact ⟨0, by omega, (LA_iff xb b 0).mpr ⟨rfl, by omega⟩, by rw [hR]; exact ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩⟩
  · exact ⟨0, by omega, (LA_iff xb b 0).mpr ⟨rfl, by omega⟩, by rw [hR]; exact ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩⟩
  -- position `R + 2 - x = 2 + 2 j`
  obtain ⟨j, hxj, hj1, hjl⟩ : ∃ j, x = 2 * xb.length + 5 - 2 * j ∧ 1 ≤ j ∧ j ≤ xb.length :=
    ⟨(2 * xb.length + 5 - x) / 2, by omega, by omega, by omega⟩
  have hSf := Sp_block xb b hjl
  have hf1 := faces_take_pos xb hj1 hjl
  have hfl := faces_take_le xb (j := j)
  generalize (faces (xb.take j)).length = f at hSf hf1 hfl
  have hml := a9Mid_len xb b
  have hfx := faces_len xb
  have hmono := Sp_mono (mid := a9Mid xb b) (last := false) (show f - 1 ≤ f by omega)
  have hmono2 := Sp_mono (mid := a9Mid xb b) (last := false) (show f ≤ f + 1 by omega)
  have hfull := Sp_full (mid := a9Mid xb b) (last := false)
  have hle := Sp_mono (mid := a9Mid xb b) (last := false) (show f + 1 ≤ (a9Mid xb b).length + 1 by omega)
  rw [rq_a9] at hfull
  have wf : WAdj (a9Mid xb b) false (rq (a9Mid xb b) false + 1) f x := by
    rw [hR]; refine ⟨hx, Or.inr ⟨by omega, ?_, ?_⟩⟩ <;> simp only [xe] <;> split_ifs <;> omega
  have wf1 : WAdj (a9Mid xb b) false (rq (a9Mid xb b) false + 1) (f + 1) x := by
    rw [hR]; refine ⟨hx, Or.inr ⟨by omega, ?_, ?_⟩⟩ <;> simp only [xe, Nat.add_sub_cancel] <;> split_ifs <;> omega
  rcases Nat.mod_two_eq_zero_or_one f with h | h
  · exact ⟨f, by omega, (LA_iff xb b f).mpr ⟨h, by omega⟩, wf⟩
  · exact ⟨f + 1, by omega, (LA_iff xb b (f + 1)).mpr ⟨by omega, by omega⟩, wf1⟩

end SymT
end FourColor
