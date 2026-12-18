import FourColorGeometry.SymT.A9Good

/-!
# Odd hub, one odd run of pentagons: the spider contract is legal

Frame of A9: the wheel `6 · faces (xb ++ [b]) · 5` (blocks `6` / `55`), the pentagon `L` is the last face
`(a9Mid xb b).length + 1`; the hub degree `(a9Mid xb b).length + 2` is odd when `(xb ++ [b]).count true` is odd.
Legs: the even faces other than `L`. Feet: as in A9 (`FA`).
-/

namespace FourColor
namespace SymT

open _root_.List MW TH2

variable (xb : List Bool) (b : Bool)

/-- legs: the even faces before the pentagon -/
def LO (i : ℕ) : Bool := decide (i % 2 = 0 ∧ i < (a9Mid xb b).length + 1)

theorem LO_iff (i : ℕ) : LO xb b i = true ↔ i % 2 = 0 ∧ i < (a9Mid xb b).length + 1 := by simp [LO]

theorem good_odd : Good (a9Mid xb b) false (LO xb b) (FA xb) (chA xb b) where
  hm := a9Mid_ne xb b
  hLL := by
    intro i j hi hj li lj hs
    have := str_wheel_wheel hi hj hs
    rw [LO_iff] at li lj
    omega
  hF1 := by
    intro x i j hx fx hi hj li lj wi wj
    have := wadj_pair hi hj wi wj
    rw [LO_iff] at li lj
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
    simp only [TH2.SpF, TH2.IsLeg, LO_iff, FA_iff, chA] at hS
    rw [hR_a9] at hS
    omega
  hCt := by
    intro i hi hs
    exact str_big' hs (by rw [hR_a9]; simp only [chA]; omega)
  hCa := by
    intro c _ s0 _ _
    exact str_big' s0 (by rw [hR_a9]; simp only [chA]; omega)
  hL0 := (LO_iff xb b 0).mpr ⟨rfl, by omega⟩
  hF0 := (FA_iff xb 0).mpr (Or.inl rfl)

/-- **Every foot touches a leg.** -/
theorem foot_leg_odd {x : ℕ} (hx : x < 2 * xb.length + 5) (fx : FA xb x = true) :
    ∃ j < (a9Mid xb b).length + 2, LO xb b j = true ∧ WAdj (a9Mid xb b) false (rq (a9Mid xb b) false + 1) j x := by
  have hR := hR_a9 xb b
  have hml := a9Mid_len xb b
  rw [FA_iff] at fx
  rcases fx with rfl | rfl | ⟨h5, hodd', -⟩
  · exact ⟨0, by omega, (LO_iff xb b 0).mpr ⟨rfl, by omega⟩, by rw [hR]; exact ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩⟩
  · exact ⟨0, by omega, (LO_iff xb b 0).mpr ⟨rfl, by omega⟩, by rw [hR]; exact ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩⟩
  obtain ⟨j, hxj, hj1, hjl⟩ : ∃ j, x = 2 * xb.length + 5 - 2 * j ∧ 1 ≤ j ∧ j ≤ xb.length :=
    ⟨(2 * xb.length + 5 - x) / 2, by omega, by omega, by omega⟩
  have hSf := Sp_block xb b hjl
  have hf1 := faces_take_pos xb hj1 hjl
  have hfl := faces_take_le xb (j := j)
  generalize (faces (xb.take j)).length = f at hSf hf1 hfl
  have hfx := faces_len xb
  have hmono := Sp_mono (mid := a9Mid xb b) (last := false) (show f - 1 ≤ f by omega)
  have hmono2 := Sp_mono (mid := a9Mid xb b) (last := false) (show f ≤ f + 1 by omega)
  have hfull := Sp_full (mid := a9Mid xb b) (last := false)
  have hle := Sp_mono (mid := a9Mid xb b) (last := false) (show f + 1 ≤ (a9Mid xb b).length + 1 by split_ifs at hml <;> omega)
  rw [rq_a9] at hfull
  have wf : WAdj (a9Mid xb b) false (rq (a9Mid xb b) false + 1) f x := by
    rw [hR]; refine ⟨hx, Or.inr ⟨by omega, ?_, ?_⟩⟩ <;> simp only [xe] <;> split_ifs <;> omega
  have wf1 : WAdj (a9Mid xb b) false (rq (a9Mid xb b) false + 1) (f + 1) x := by
    rw [hR]; refine ⟨hx, Or.inr ⟨by omega, ?_, ?_⟩⟩ <;> simp only [xe, Nat.add_sub_cancel] <;> split_ifs <;> omega
  rcases Nat.mod_two_eq_zero_or_one f with h | h
  · exact ⟨f, by omega, (LO_iff xb b f).mpr ⟨h, by split_ifs at hml <;> omega⟩, wf⟩
  · exact ⟨f + 1, by omega, (LO_iff xb b (f + 1)).mpr ⟨by omega, by split_ifs at hml <;> omega⟩, wf1⟩

end SymT
end FourColor
