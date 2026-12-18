import FourColorGeometry.TH2.T2C
import FourColorGeometry.TH2.T2WW

/-! # The two-hexagon wheel `6 5^(2α) 6 5^(2β+3)` (odd hub degree): word facts and legality

Wheel faces `w_0 = M` (hexagon), `w_1 … w_{2α}` pentagons, `w_{2α+1} = S` (hexagon),
`w_{2α+2} … w_{2α+2β+4}` pentagons.  Ring `R = 2α+2β+7`, hub degree `n = 2α+2β+5`.
`Sp i = i` for `i ≤ 2α`, `i + 1` after.
Spider legs: `w_0`, the even `w_i` with `2 ≤ i ≤ 2α`, the odd `w_i` with `2α+5 ≤ i ≤ 2α+2β+3`.
Feet (ring names): `0`, `2`, the odd names in `[2β+7, 2α+2β+5]`, the even names in `[4, 2β+2]`.
Chain: name `2β+6` – `S` – `w_{2α+2}` – `w_{2α+3}` – name `2β+3`. -/

namespace FourColor
namespace TH2

open _root_.List MW

def t2Mid (α β : ℕ) : List Bool := replicate (2 * α) false ++ [true] ++ replicate (2 * β + 2) false

variable (α β : ℕ)

theorem t2Mid_ne : t2Mid α β ≠ [] := by simp [t2Mid]

theorem t2Mid_len : (t2Mid α β).length = 2 * α + 2 * β + 3 := by simp [t2Mid]; omega

theorem t2Mid_getD (i : ℕ) (hi : i < 2 * α + 2 * β + 4) :
    (t2Mid α β ++ [false]).getD i true = decide (i = 2 * α) := by
  rw [getD_eq_getElem?_getD]
  have hlen : i < (t2Mid α β ++ [false]).length := by simp [t2Mid]; omega
  rw [getElem?_eq_getElem hlen]
  simp only [Option.getD_some, t2Mid, append_assoc, cons_append, nil_append]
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

theorem sp_t2 : ∀ i, i ≤ 2 * α + 2 * β + 4 →
    MW.Sp (t2Mid α β) false i = if i ≤ 2 * α then i else i + 1
  | 0, _ => by simp [Sp_zero]
  | i + 1, hi => by
    rw [Sp_succ i (by rw [t2Mid_len]; omega), sp_t2 i (by omega), t2Mid_getD α β i (by omega)]
    by_cases h : i = 2 * α
    · subst h; simp [pk]
    · simp only [h, decide_false, pk, Bool.false_eq_true, ite_false]
      split_ifs <;> omega

theorem rq_t2 : rq (t2Mid α β) false = 2 * α + 2 * β + 6 := by
  have h := Sp_full (mid := t2Mid α β) (last := false)
  rw [t2Mid_len, sp_t2 α β _ (by omega), if_neg (by omega)] at h
  have := rq_ge (t2Mid α β) false
  omega

/-- legs -/
def LP (i : ℕ) : Prop :=
  i = 0 ∨ (i % 2 = 0 ∧ 2 ≤ i ∧ i ≤ 2 * α) ∨ (i % 2 = 1 ∧ 2 * α + 5 ≤ i ∧ i ≤ 2 * α + 2 * β + 3)

/-- feet (ring names) -/
def FP (x : ℕ) : Prop :=
  x = 0 ∨ x = 2 ∨ (x % 2 = 1 ∧ 2 * β + 7 ≤ x ∧ x ≤ 2 * α + 2 * β + 5) ∨ (x % 2 = 0 ∧ 4 ≤ x ∧ x ≤ 2 * β + 2)

instance (i : ℕ) : Decidable (LP α β i) := by unfold LP; infer_instance
instance (x : ℕ) : Decidable (FP α β x) := by unfold FP; infer_instance

def LB (i : ℕ) : Bool := decide (LP α β i)
def FB (x : ℕ) : Bool := decide (FP α β x)

theorem LB_iff (i : ℕ) : LB α β i = true ↔ LP α β i := ⟨of_decide_eq_true, decide_eq_true⟩
theorem FB_iff (x : ℕ) : FB α β x = true ↔ FP α β x := ⟨of_decide_eq_true, decide_eq_true⟩

/-- the chain -/
def ch (k : ℕ) : ℕ :=
  if k = 0 then 2 * β + 6 else if k = 4 then 2 * β + 3 else 2 * α + 2 * β + 7 + 2 * α + k

/-- **The odd-hub two-hexagon wheel with its contract.** -/
def cfTwoSixOdd : Config := cfT2 (t2Mid α β) false (LB α β) (FB α β) (ch α β)

/-- wheel adjacency in plain arithmetic -/
theorem wadj_t2 {i x : ℕ} (hi : i < 2 * α + 2 * β + 5)
    (h : WAdj (t2Mid α β) false (2 * α + 2 * β + 7) i x) :
    x < 2 * α + 2 * β + 7 ∧ ((i = 0 ∧ x ≤ 2) ∨
      (1 ≤ i ∧ ∃ e, ((x = 0 ∧ e = 2 * α + 2 * β + 7) ∨ (x ≠ 0 ∧ e = x)) ∧
        2 * α + 2 * β + 7 - (if i ≤ 2 * α then i else i + 1) ≤ e ∧
        e ≤ 2 * α + 2 * β + 7 - (if i - 1 ≤ 2 * α then i - 1 else i))) := by
  obtain ⟨hx, h⟩ := h
  refine ⟨hx, ?_⟩
  rcases h with h | ⟨h1, lo, hi'⟩
  · exact Or.inl h
  · right; refine ⟨h1, xe (2 * α + 2 * β + 7) x, ?_, ?_, ?_⟩
    · unfold xe; split_ifs with h0 <;> [exact Or.inl ⟨h0, rfl⟩; exact Or.inr ⟨h0, rfl⟩]
    · rw [sp_t2 α β i (by omega)] at lo; exact lo
    · rw [sp_t2 α β (i - 1) (by omega)] at hi'
      split_ifs at hi' ⊢ <;> first | exact hi' | omega

theorem wadj_t2' {i x : ℕ} (hi : i < 2 * α + 2 * β + 5) (hx : x < 2 * α + 2 * β + 7)
    (h : (i = 0 ∧ x ≤ 2) ∨ (1 ≤ i ∧ ∃ e, ((x = 0 ∧ e = 2 * α + 2 * β + 7) ∨ (x ≠ 0 ∧ e = x)) ∧
        2 * α + 2 * β + 7 - (if i ≤ 2 * α then i else i + 1) ≤ e ∧
        e ≤ 2 * α + 2 * β + 7 - (if i - 1 ≤ 2 * α then i - 1 else i))) :
    WAdj (t2Mid α β) false (2 * α + 2 * β + 7) i x := by
  refine ⟨hx, ?_⟩
  rcases h with h | ⟨h1, e, he, lo, hi'⟩
  · exact Or.inl h
  · right; refine ⟨h1, ?_, ?_⟩
    · rw [sp_t2 α β i (by omega)]; unfold xe
      rcases he with ⟨rfl, rfl⟩ | ⟨h0, rfl⟩ <;> simp_all
    · rw [sp_t2 α β (i - 1) (by omega)]; unfold xe
      rcases he with ⟨rfl, rfl⟩ | ⟨h0, rfl⟩
      · simp only [if_true]; split_ifs at hi' ⊢ <;> omega
      · simp only [h0, if_false]; split_ifs at hi' ⊢ <;> omega

end TH2
end FourColor
