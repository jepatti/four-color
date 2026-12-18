import FourColorGeometry.TH.THB

/-! # The two-hexagon wheel `6 5^a 6 5^b`, `a = 2α+1`, `b = 2β+1` odd: face word facts

Wheel faces `w_0 = M` (hexagon), `w_1 … w_a` pentagons, `w_{a+1} = S` (hexagon, the satellite),
`w_{a+2} … w_{a+b+1}` pentagons.  Ring `R = a + b + 4`, hub degree `n = a + b + 2`.
`Sp i = i` for `i ≤ a`, `i + 1` after; legs: `w_0`, the odd `w_i` with `3 ≤ i ≤ a`, and the `w_i`
with `a + 3 ≤ i ≤ a + b`, `i - a` odd. -/

namespace FourColor
namespace TH

open _root_.List MW

def thMid (α β : ℕ) : List Bool := replicate (2 * α + 1) false ++ [true] ++ replicate (2 * β) false

variable (α β : ℕ)

theorem thMid_ne : thMid α β ≠ [] := by simp [thMid]

theorem thMid_len : (thMid α β).length = 2 * α + 2 * β + 2 := by simp [thMid]; omega

theorem thMid_getD (i : ℕ) (hi : i < 2 * α + 2 * β + 3) :
    (thMid α β ++ [false]).getD i true = decide (i = 2 * α + 1) := by
  rw [getD_eq_getElem?_getD]
  have hlen : i < (thMid α β ++ [false]).length := by simp [thMid]; omega
  rw [getElem?_eq_getElem hlen]
  simp only [Option.getD_some, thMid, append_assoc, cons_append, nil_append]
  rw [getElem_append]
  simp only [length_replicate]
  split_ifs with h1
  · simp only [getElem_replicate]; simp; omega
  · rw [getElem_cons]
    split_ifs with h2
    · simp; omega
    · rw [getElem_append]
      simp only [length_replicate]
      split_ifs <;> simp <;> omega

theorem sp_th : ∀ i, i ≤ 2 * α + 2 * β + 3 →
    MW.Sp (thMid α β) false i = if i ≤ 2 * α + 1 then i else i + 1
  | 0, _ => by simp [Sp_zero]
  | i + 1, hi => by
    rw [Sp_succ i (by rw [thMid_len]; omega), sp_th i (by omega), thMid_getD α β i (by omega)]
    by_cases h : i = 2 * α + 1
    · subst h; simp [pk]
    · simp only [h, decide_false, pk, Bool.false_eq_true, ite_false]
      split_ifs <;> omega

theorem rq_th : rq (thMid α β) false = 2 * α + 2 * β + 5 := by
  have h := Sp_full (mid := thMid α β) (last := false)
  rw [thMid_len, sp_th α β _ (by omega), if_neg (by omega)] at h
  have := rq_ge (thMid α β) false
  omega

/-- leg pattern -/
def LegP (i : ℕ) : Prop :=
  i = 0 ∨ (3 ≤ i ∧ i ≤ 2 * α + 1 ∧ i % 2 = 1) ∨ (2 * α + 4 ≤ i ∧ i ≤ 2 * α + 2 * β + 2 ∧ i % 2 = 0)

theorem legB_th : ∀ i, i ≤ 2 * α + 2 * β + 3 → (legB (thMid α β) false i = true ↔ LegP α β i)
  | 0, _ => by simp [legB, LegP]
  | i + 1, hi => by
    have ih := legB_th i (by omega)
    have hs := sp_th α β i (by omega)
    simp only [legB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
    rw [hs]
    unfold LegP at ih ⊢
    constructor
    · rintro ⟨h1, h2⟩
      have : ¬ (i = 0 ∨ (3 ≤ i ∧ i ≤ 2 * α + 1 ∧ i % 2 = 1) ∨
          (2 * α + 4 ≤ i ∧ i ≤ 2 * α + 2 * β + 2 ∧ i % 2 = 0)) := fun h => by
        rw [← ih] at h; rw [h] at h2; exact absurd h2 (by simp)
      split_ifs at h1 <;> omega
    · intro h
      refine ⟨?_, ?_⟩
      · split_ifs <;> omega
      · by_contra hc
        rw [Bool.not_eq_false] at hc
        have := ih.mp hc
        omega

theorem hlw_th : legB (thMid α β) false ((thMid α β).length + 1) = false := by
  rw [thMid_len]
  by_contra h
  rw [Bool.not_eq_false] at h
  have := (legB_th α β _ (by omega)).mp h
  unfold LegP at this; omega

theorem hls_th : legB (thMid α β) false (2 * α + 2) = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  have := (legB_th α β _ (by omega)).mp h
  unfold LegP at this; omega

theorem hbw_th : (rq (thMid α β) false + 1) % 2 = 0 := by rw [rq_th]; omega

end TH
end FourColor
