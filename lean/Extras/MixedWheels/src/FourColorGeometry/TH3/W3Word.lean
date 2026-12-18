import FourColorGeometry.TH2.T2C
import FourColorGeometry.TH2.T2WW

/-! # The wheel `6 5 6 5^(2k)` (hub degree `2k + 3`): word facts

Wheel faces `w_0 = C` (hexagon), `w_1 … w_{2k}` pentagons, `w_{2k+1} = A` (hexagon), `w_{2k+2} = P` (pentagon).
Ring `R = 2k + 5`, hub degree `n = 2k + 3`.  `Sp i = i` for `i ≤ 2k`, `i + 1` after.
Spider legs: `w_0`, the even `w_i` with `2 ≤ i ≤ 2k - 2`, and `w_{2k+1}`.
Feet (ring names): `0` and the odd names in `[3, 2k + 3]`.
The two-hexagon kit's chain is placed on names `4k + 20 … 4k + 24`, which are not in the map, so it
contracts nothing: the contract is a pure spider. -/

namespace FourColor
namespace TH3

open _root_.List MW TH2

def w3Mid (k : ℕ) : List Bool := replicate (2 * k) false ++ [true]

variable (k : ℕ)

theorem w3Mid_ne : w3Mid k ≠ [] := by simp [w3Mid]

theorem w3Mid_len : (w3Mid k).length = 2 * k + 1 := by simp [w3Mid]

theorem w3Mid_getD (i : ℕ) (hi : i < 2 * k + 2) :
    (w3Mid k ++ [false]).getD i true = decide (i = 2 * k) := by
  rw [getD_eq_getElem?_getD]
  have hlen : i < (w3Mid k ++ [false]).length := by simp [w3Mid]; omega
  rw [getElem?_eq_getElem hlen]
  simp only [Option.getD_some, w3Mid, append_assoc, cons_append, nil_append]
  rw [getElem_append]
  simp only [length_replicate]
  split_ifs with h1
  · simp only [getElem_replicate]; simp; omega
  · rw [getElem_cons]
    split_ifs with h2
    · simp; omega
    · simp; omega

theorem sp_w3 : ∀ i, i ≤ 2 * k + 2 →
    MW.Sp (w3Mid k) false i = if i ≤ 2 * k then i else i + 1
  | 0, _ => by simp [Sp_zero]
  | i + 1, hi => by
    rw [Sp_succ i (by rw [w3Mid_len]; omega), sp_w3 i (by omega), w3Mid_getD k i (by omega)]
    by_cases h : i = 2 * k
    · subst h; simp [pk]
    · simp only [h, decide_false, pk, Bool.false_eq_true, ite_false]
      split_ifs <;> omega

theorem rq_w3 : rq (w3Mid k) false = 2 * k + 4 := by
  have h := Sp_full (mid := w3Mid k) (last := false)
  rw [w3Mid_len, sp_w3 k _ (by omega), if_neg (by omega)] at h
  have := rq_ge (w3Mid k) false
  omega

/-- legs -/
def LP (i : ℕ) : Prop := i = 0 ∨ (i % 2 = 0 ∧ 2 ≤ i ∧ i + 2 ≤ 2 * k) ∨ i = 2 * k + 1

/-- feet (ring names) -/
def FP (x : ℕ) : Prop := x = 0 ∨ (x % 2 = 1 ∧ 3 ≤ x ∧ x ≤ 2 * k + 3)

instance (i : ℕ) : Decidable (LP k i) := by unfold LP; infer_instance
instance (x : ℕ) : Decidable (FP k x) := by unfold FP; infer_instance

def LB (i : ℕ) : Bool := decide (LP k i)
def FB (x : ℕ) : Bool := decide (FP k x)

theorem LB_iff (i : ℕ) : LB k i = true ↔ LP k i := ⟨of_decide_eq_true, decide_eq_true⟩
theorem FB_iff (x : ℕ) : FB k x = true ↔ FP k x := ⟨of_decide_eq_true, decide_eq_true⟩

/-- the (phantom) chain: names outside the map -/
def ch (i : ℕ) : ℕ := 4 * k + 20 + i

/-- **The wheel `6 5 6 5^(2k)` with its spider contract.** -/
def cfW3 : Config := cfT2 (w3Mid k) false (LB k) (FB k) (ch k)

/-- wheel adjacency in plain arithmetic -/
theorem wadj_w3 {i x : ℕ} (hi : i < 2 * k + 3)
    (h : WAdj (w3Mid k) false (2 * k + 5) i x) :
    x < 2 * k + 5 ∧ ((i = 0 ∧ x ≤ 2) ∨
      (1 ≤ i ∧ ∃ e, ((x = 0 ∧ e = 2 * k + 5) ∨ (x ≠ 0 ∧ e = x)) ∧
        2 * k + 5 - (if i ≤ 2 * k then i else i + 1) ≤ e ∧
        e ≤ 2 * k + 5 - (if i - 1 ≤ 2 * k then i - 1 else i))) := by
  obtain ⟨hx, h⟩ := h
  refine ⟨hx, ?_⟩
  rcases h with h | ⟨h1, lo, hi'⟩
  · exact Or.inl h
  · right; refine ⟨h1, xe (2 * k + 5) x, ?_, ?_, ?_⟩
    · unfold xe; split_ifs with h0 <;> [exact Or.inl ⟨h0, rfl⟩; exact Or.inr ⟨h0, rfl⟩]
    · rw [sp_w3 k i (by omega)] at lo; exact lo
    · rw [sp_w3 k (i - 1) (by omega)] at hi'
      split_ifs at hi' ⊢ <;> first | exact hi' | omega

theorem wadj_w3' {i x : ℕ} (hi : i < 2 * k + 3) (hx : x < 2 * k + 5)
    (h : (i = 0 ∧ x ≤ 2) ∨ (1 ≤ i ∧ ∃ e, ((x = 0 ∧ e = 2 * k + 5) ∨ (x ≠ 0 ∧ e = x)) ∧
        2 * k + 5 - (if i ≤ 2 * k then i else i + 1) ≤ e ∧
        e ≤ 2 * k + 5 - (if i - 1 ≤ 2 * k then i - 1 else i))) :
    WAdj (w3Mid k) false (2 * k + 5) i x := by
  refine ⟨hx, ?_⟩
  rcases h with h | ⟨h1, e, he, lo, hi'⟩
  · exact Or.inl h
  · right; refine ⟨h1, ?_, ?_⟩
    · rw [sp_w3 k i (by omega)]; unfold xe
      rcases he with ⟨rfl, rfl⟩ | ⟨h0, rfl⟩ <;> simp_all
    · rw [sp_w3 k (i - 1) (by omega)]; unfold xe
      rcases he with ⟨rfl, rfl⟩ | ⟨h0, rfl⟩
      · simp only [if_true]; split_ifs at hi' ⊢ <;> omega
      · simp only [h0, if_false]; split_ifs at hi' ⊢ <;> omega

end TH3
end FourColor
