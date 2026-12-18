import FourColorGeometry.MW.MWRows

/-! # Mixed wheels: the spider contract is a legal reducer (arity-aware Lemma B, sixes exempt)

The spider is a star of stars (hub – legs – feet); legs are pairwise non-adjacent and an outer
corner touches at most one leg.  So a lifted path has at most four darts, its middle is the hub,
and the apex of a four-dart path would be a pentagon touching two outer corners: impossible. -/

namespace FourColor
namespace MW

open _root_.List

variable {mid : List Bool} {last : Bool}

local notation "RR" => rq mid last + 1
local notation "NN" => mid.length + 2

/-! ### Structure of the edge relation -/

/-- split a `Str` hypothesis into its cases, with witnesses named -/
macro "str_split" h:ident : tactic =>
  `(tactic| (rcases $h:ident with
      (⟨_, _, _⟩ | ⟨_, _, _, ⟨_, _⟩⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) |
      (⟨_, _, _⟩ | ⟨_, _, _, ⟨_, _⟩⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩)))

theorem str_hub_iff {c : ℕ} (h : Str mid last RR NN c (RR + NN)) : RR ≤ c ∧ c < RR + NN := by
  str_split h <;> omega

theorem str_wheel_ring {i x : ℕ} (hi : i < NN) (hx : x < RR) (h : Str mid last RR NN (RR + i) x) :
    WAdj mid last RR i x := by
  rcases h with (h | ⟨j, hj, hji, hw⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) |
      (⟨_, _, _⟩ | ⟨j, hj, hji, hw⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩)
  all_goals first | omega | (obtain ⟨hw1, -⟩ := hw; omega) | (rw [show j = i by omega] at hw; exact hw)

theorem str_ring_ring {x y : ℕ} (hx : x < RR) (hy : y < RR) (h : Str mid last RR NN x y) :
    x = y + 1 ∨ y = x + 1 ∨ (x = 0 ∧ y = RR - 1) ∨ (y = 0 ∧ x = RR - 1) := by
  str_split h <;> omega

theorem str_wheel_wheel {i j : ℕ} (hi : i < NN) (hj : j < NN) (h : Str mid last RR NN (RR + i) (RR + j)) :
    i = j + 1 ∨ j = i + 1 ∨ (i = NN - 1 ∧ j = 0) ∨ (j = NN - 1 ∧ i = 0) := by
  str_split h <;> omega

theorem str_hub_ring {x : ℕ} (hx : x < RR) (h : Str mid last RR NN (RR + NN) x) : False := by
  str_split h <;> omega

theorem str_irrefl {x : ℕ} (h : Str mid last RR NN x x) : False := by
  have := rq_ge mid last
  str_split h
  all_goals omega

/-! ### Legs -/

theorem legB_succ {i : ℕ} (h : legB mid last (i + 1) = true) : legB mid last i = false := by
  simp only [legB, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2

theorem legB_one : legB mid last 1 = false := by simp [legB]

theorem Sp_strict {a b : ℕ} (hab : a < b) (hb : b ≤ mid.length + 1) : Sp mid last a < Sp mid last b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have := Sp_lt (mid := mid) (last := last) b (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | rfl
    · have := ih h (by omega); omega
    · exact this

theorem Sp_pen (hlast : last = false) : Sp mid last mid.length = rq mid last - 2 := by
  have hfull := Sp_full (mid := mid) (last := last)
  have h := Sp_succ (mid := mid) (last := last) mid.length (by omega)
  have : (mid ++ [last]).getD mid.length true = false := by
    rw [getD_eq_getElem?_getD, getElem?_append_right (le_refl _)]; simp [hlast]
  rw [this] at h
  simp only [pk] at h
  have := rq_ge mid last
  simp at h; omega

/-- when the last wheel face is a pentagon it is not a leg -/
theorem legB_lastw (hbw : BW mid last) (hlast : last = false) : legB mid last (mid.length + 1) = false := by
  have hR := hbw.1
  have hp := Sp_pen (mid := mid) hlast
  have := rq_ge mid last
  simp only [legB, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; rw [hp]; omega

section
variable (hm : mid ≠ []) (hbw : (rq mid last + 1) % 2 = 0) (hlw : legB mid last (mid.length + 1) = false)
include hm hbw hlw

/-- two legs never touch -/
theorem legs_apart {i j : ℕ} (hi : i < NN) (hj : j < NN) (hli : legB mid last i = true)
    (hlj : legB mid last j = true) (h : Str mid last RR NN (RR + i) (RR + j)) : False := by
  have h1 := hlw
  rcases str_wheel_wheel hi hj h with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [legB_succ hli] at hlj; exact absurd hlj (by simp)
  · rw [legB_succ hlj] at hli; exact absurd hli (by simp)
  · rw [show mid.length + 2 - 1 = mid.length + 1 by omega, h1] at hli; exact absurd hli (by simp)
  · rw [show mid.length + 2 - 1 = mid.length + 1 by omega, h1] at hlj; exact absurd hlj (by simp)

/-- an outer corner touches at most one leg -/
theorem corner_one_leg {x i j : ℕ} (hx : x < RR) (hxe : x % 2 = 0) (hi : i < NN) (hj : j < NN)
    (hli : legB mid last i = true) (hlj : legB mid last j = true)
    (hwi : WAdj mid last RR i x) (hwj : WAdj mid last RR j x) : i = j := by
  have hR := hbw
  have hp := Sp_lt (mid := mid) (last := last) mid.length (by omega)
  have hrq := rq_ge mid last
  have h1 := hlw
  have hfull := Sp_full (mid := mid) (last := last)
  -- facts about a wheel touching `x`
  have key : ∀ k, k < NN → legB mid last k = true → WAdj mid last RR k x →
      (k = 0 ∧ x ≤ 2) ∨ (1 ≤ k ∧ k ≤ mid.length ∧ 2 < x ∧ RR - Sp mid last k ≤ x ∧
        x ≤ RR - Sp mid last (k - 1)) := by
    intro k hk hl hw
    obtain ⟨-, hw⟩ := hw
    rcases hw with ⟨rfl, h⟩ | ⟨hk1, hlo, hhi⟩
    · exact Or.inl ⟨rfl, h⟩
    · right
      have hkl : k ≠ mid.length + 1 := by intro e; subst e; rw [h1] at hl; exact absurd hl (by simp)
      have hSk := Sp_strict (mid := mid) (last := last) (show k < mid.length + 1 by omega) (le_refl _)
      have hSk1 := Sp_strict (mid := mid) (last := last) (show k - 1 < k by omega) (show k ≤ mid.length + 1 by omega)
      simp only [xe] at hlo hhi
      split_ifs at hlo hhi with hx0
      · -- x = 0: then Sp (k-1) = 0, so k = 1, not a leg
        have : Sp mid last (k - 1) = 0 := by omega
        have hk1' : k = 1 := by
          by_contra hne
          have := Sp_strict (mid := mid) (last := last) (show 0 < k - 1 by omega) (show k - 1 ≤ mid.length + 1 by omega)
          rw [Sp_zero] at this; omega
        subst hk1'; rw [legB_one] at hl; exact absurd hl (by simp)
      · refine ⟨hk1, by omega, ?_, hlo, hhi⟩
        omega
  rcases key i hi hli hwi with ⟨rfl, hx2⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases key j hj hlj hwj with ⟨rfl, hx2'⟩ | ⟨b1, b2, b3, b4, b5⟩
  · rfl
  · omega
  · omega
  · -- two wheels `i, j ≥ 1` both touching `x`: they are equal or consecutive
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := Sp_strict (mid := mid) (last := last) (show i < j by omega) (show j ≤ mid.length + 1 by omega)
      have hle : i ≤ j - 1 := by omega
      rcases Nat.lt_or_eq_of_le hle with h' | h'
      · have := Sp_strict (mid := mid) (last := last) h' (show j - 1 ≤ mid.length + 1 by omega)
        omega
      · have hj' : j = i + 1 := by omega
        subst hj'; rw [legB_succ hlj] at hli; exact absurd hli (by simp)
    · have := Sp_strict (mid := mid) (last := last) (show j < i by omega) (show i ≤ mid.length + 1 by omega)
      have hle : j ≤ i - 1 := by omega
      rcases Nat.lt_or_eq_of_le hle with h' | h'
      · have := Sp_strict (mid := mid) (last := last) h' (show i - 1 ≤ mid.length + 1 by omega)
        omega
      · have hi' : i = j + 1 := by omega
        subst hi'; rw [legB_succ hli] at hlj; exact absurd hlj (by simp)

end

/-! ### The spider relation -/

def IsLeg (mid : List Bool) (last : Bool) (v : ℕ) : Prop :=
  rq mid last + 1 ≤ v ∧ v < rq mid last + 1 + (mid.length + 2) ∧ legB mid last (v - (rq mid last + 1)) = true

theorem sp_struct {x y : ℕ} (h : SpS mid last RR NN x y) :
    (IsLeg mid last x ∧ (y = RR + NN ∨ (y < RR ∧ y % 2 = 0 ∧ WAdj mid last RR (x - RR) y))) ∨
    (IsLeg mid last y ∧ (x = RR + NN ∨ (x < RR ∧ x % 2 = 0 ∧ WAdj mid last RR (y - RR) x))) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨⟨h1, h2, h3⟩, h4⟩
  · exact Or.inl ⟨⟨h1, h2, h3⟩, h4⟩

theorem not_leg_of {v : ℕ} (h : v = RR + NN ∨ (v < RR ∧ v % 2 = 0 ∧ True)) : ¬ IsLeg mid last v := by
  unfold IsLeg; omega

section
variable (hm : mid ≠ []) (hbw : (rq mid last + 1) % 2 = 0) (hlw : legB mid last (mid.length + 1) = false)
include hm hbw hlw

omit hm hbw hlw in
theorem leg_or {x y : ℕ} (h : SpS mid last RR NN x y) : IsLeg mid last x ∨ IsLeg mid last y := by
  rcases sp_struct h with ⟨hx, -⟩ | ⟨hy, -⟩
  · exact Or.inl hx
  · exact Or.inr hy

omit hm hbw hlw in
theorem not_both {x y : ℕ} (h : SpS mid last RR NN x y) : ¬ (IsLeg mid last x ∧ IsLeg mid last y) := by
  rintro ⟨hx, hy⟩
  rcases sp_struct h with ⟨-, h'⟩ | ⟨-, h'⟩
  · exact not_leg_of (by rcases h' with h | ⟨a, b, -⟩ <;> [exact Or.inl h; exact Or.inr ⟨a, b, trivial⟩]) hy
  · exact not_leg_of (by rcases h' with h | ⟨a, b, -⟩ <;> [exact Or.inl h; exact Or.inr ⟨a, b, trivial⟩]) hx

/-- a non-leg in the middle of a two-edge spider path is the hub -/
theorem sp_mid_hub {a b c : ℕ} (h1 : SpS mid last RR NN a b) (h2 : SpS mid last RR NN b c) (hac : a ≠ c)
    (hb : ¬ IsLeg mid last b) : b = RR + NN := by
  rcases sp_struct h1 with ⟨ha, hb'⟩ | ⟨hb', -⟩
  · rcases sp_struct h2 with ⟨hb'', -⟩ | ⟨hc, hb''⟩
    · exact absurd hb'' hb
    · rcases hb' with h | ⟨hbR, hbe, hwa⟩
      · exact h
      · rcases hb'' with h | ⟨-, -, hwc⟩
        · exact h
        · exfalso; apply hac
          have := corner_one_leg hm hbw hlw hbR hbe (by unfold IsLeg at ha; omega) (by unfold IsLeg at hc; omega)
            ha.2.2 hc.2.2 hwa hwc
          unfold IsLeg at ha hc; omega
  · exact absurd hb' hb

theorem sp_no_path5 {f1 f2 f3 f4 f5 f6 : ℕ} (h1 : SpS mid last RR NN f1 f2) (h2 : SpS mid last RR NN f2 f3)
    (h3 : SpS mid last RR NN f3 f4) (h4 : SpS mid last RR NN f4 f5) (h5 : SpS mid last RR NN f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  by_cases hl2 : IsLeg mid last f2
  · have n3 : ¬ IsLeg mid last f3 := fun h => not_both h2 ⟨hl2, h⟩
    have l4 := (leg_or h3).resolve_left n3
    have n5 : ¬ IsLeg mid last f5 := fun h => not_both h4 ⟨l4, h⟩
    have e3 := sp_mid_hub hm hbw hlw h2 h3 (by tauto) n3
    have e5 := sp_mid_hub hm hbw hlw h4 h5 (by tauto) n5
    exact hnd.2.2.1.2.1 (e3.trans e5.symm)
  · have e2 := sp_mid_hub hm hbw hlw h1 h2 (by tauto) hl2
    have l3 := (leg_or h2).resolve_left hl2
    have n4 : ¬ IsLeg mid last f4 := fun h => not_both h3 ⟨l3, h⟩
    have e4 := sp_mid_hub hm hbw hlw h3 h4 (by tauto) n4
    exact hnd.2.1.2.1 (e2.trans e4.symm)

/-- no non-exempt face touches both ends and the middle of a four-edge spider path -/
theorem sp_no_apex {f1 f2 f3 f4 f5 c : ℕ} (hc : c ∉ mwEx mid last)
    (h1 : SpS mid last RR NN f1 f2) (h2 : SpS mid last RR NN f2 f3) (h3 : SpS mid last RR NN f3 f4)
    (h4 : SpS mid last RR NN f4 f5) (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : Str mid last RR NN c f1) (a3 : Str mid last RR NN c f3) (a5 : Str mid last RR NN c f5) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  by_cases hl2 : IsLeg mid last f2
  · have n3 : ¬ IsLeg mid last f3 := fun h => not_both h2 ⟨hl2, h⟩
    have l4 := (leg_or h3).resolve_left n3
    have e3 := sp_mid_hub hm hbw hlw h2 h3 (by tauto) n3
    have n13 := hnd.1.2.1
    have n35 := hnd.2.2.1.2
    subst e3
    -- the ends are outer corners
    have r1 : f1 < RR ∧ f1 % 2 = 0 := by
      rcases sp_struct h1 with ⟨hl1, -⟩ | ⟨-, hf1⟩
      · exact absurd ⟨hl1, hl2⟩ (not_both h1)
      · rcases hf1 with h | ⟨a, b, -⟩
        · exact absurd h n13
        · exact ⟨a, b⟩
    have r5 : f5 < RR ∧ f5 % 2 = 0 := by
      rcases sp_struct h4 with ⟨-, hf5⟩ | ⟨hl5, -⟩
      · rcases hf5 with h | ⟨a, b, -⟩
        · exact absurd h.symm n35
        · exact ⟨a, b⟩
      · exact absurd ⟨l4, hl5⟩ (not_both h4)
    -- `c` touches the hub, so it is a wheel face
    obtain ⟨hc1, hc2⟩ := str_hub_iff a3
    obtain ⟨i, rfl⟩ : ∃ i, c = RR + i := ⟨c - RR, by omega⟩
    have hi : i < NN := by omega
    have w1 := str_wheel_ring hi r1.1 a1
    have w5 := str_wheel_ring hi r5.1 a5
    -- not exempt: a pentagon, so `i ≥ 1` and its interval has two names
    have hkind : (true :: mid ++ [last]).getD i false = false := by
      by_contra hk
      apply hc
      simp only [mwEx, mem_map, mem_filter, mem_range]
      exact ⟨i, ⟨hi, by simpa using hk⟩, rfl⟩
    have hi1 : 1 ≤ i := by
      rcases i with _ | i
      · simp at hkind
      · omega
    have hS : Sp mid last i = Sp mid last (i - 1) + 1 := by
      have := Sp_succ (mid := mid) (last := last) (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      rw [this]
      have : (mid ++ [last]).getD (i - 1) true = false := by
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        simp only [cons_append, getD_cons_succ] at hkind
        rw [show k + 1 - 1 = k by omega]
        rw [getD_eq_getElem?_getD] at hkind ⊢
        rcases h : (mid ++ [last])[k]? with _ | b
        · simp at h; omega
        · rw [h] at hkind; simpa using hkind
      rw [this]; rfl
    have hR := hbw
    obtain ⟨-, w1⟩ := w1
    obtain ⟨-, w5⟩ := w5
    rcases w1 with ⟨h0, -⟩ | ⟨-, lo1, hi1'⟩
    · omega
    rcases w5 with ⟨h0, -⟩ | ⟨-, lo5, hi5⟩
    · omega
    simp only [xe] at lo1 hi1' lo5 hi5
    split_ifs at lo1 hi1' lo5 hi5 <;> omega
  · have e2 := sp_mid_hub hm hbw hlw h1 h2 (by tauto) hl2
    have l3 := (leg_or h2).resolve_left hl2
    have n4 : ¬ IsLeg mid last f4 := fun h => not_both h3 ⟨l3, h⟩
    have e4 := sp_mid_hub hm hbw hlw h3 h4 (by tauto) n4
    exact hnd.2.1.2.1 (e2.trans e4.symm)

/-- two consecutive spider edges never close a triangle -/
theorem sp_no_tri {a b c : ℕ} (h1 : SpS mid last RR NN a b) (h2 : SpS mid last RR NN b c)
    (h3 : Str mid last RR NN c a) : False := by
  have hR := hbw
  by_cases hb : IsLeg mid last b
  · have na : ¬ IsLeg mid last a := fun h => not_both h1 ⟨h, hb⟩
    have nc : ¬ IsLeg mid last c := fun h => not_both h2 ⟨hb, h⟩
    have ea : a = RR + NN ∨ (a < RR ∧ a % 2 = 0) := by
      rcases sp_struct h1 with ⟨hl, -⟩ | ⟨-, ha⟩
      · exact absurd hl na
      · rcases ha with h | ⟨x, y, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, y⟩
    have ec : c = RR + NN ∨ (c < RR ∧ c % 2 = 0) := by
      rcases sp_struct h2 with ⟨-, hc⟩ | ⟨hl, -⟩
      · rcases hc with h | ⟨x, y, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, y⟩
      · exact absurd hl nc
    rcases ea with rfl | ⟨ar, ae⟩ <;> rcases ec with rfl | ⟨cr, ce⟩
    · exact str_irrefl h3
    · exact str_hub_ring cr (str_symm h3)
    · exact str_hub_ring ar h3
    · have := str_ring_ring cr ar h3; omega
  · have la := (leg_or h1).resolve_right hb
    have lc := (leg_or h2).resolve_left hb
    obtain ⟨a1, a2, a3⟩ := la
    obtain ⟨c1, c2, c3⟩ := lc
    obtain ⟨i, rfl⟩ : ∃ i, a = RR + i := ⟨a - RR, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, c = RR + j := ⟨c - RR, by omega⟩
    simp only [Nat.add_sub_cancel_left] at a3 c3
    exact legs_apart hm hbw hlw (by omega) (by omega) c3 a3 h3

end

end MW
end FourColor
