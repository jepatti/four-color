module

public import Mathlib.Tactic.Ring
public import Mathlib.Data.List.Basic

public section

/-! # A check of a list, cut into pieces of `k` -/
namespace FCT

theorem all_chunks {α : Type} {l : List α} {p : α → Bool} (k m : ℕ) (hk : 0 < k) (hl : l.length ≤ k * m)
    (h : ∀ i < m, ((l.drop (k * i)).take k).all p = true) : l.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hi : j / k < m := by rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm]; omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hd := Nat.div_add_mod j k
  have hr := Nat.mod_lt j hk
  rw [List.mem_iff_getElem?]
  refine ⟨j % k, ?_⟩
  rw [List.getElem?_take, ite_eq_left hr, List.getElem?_drop, hd]
  exact List.getElem?_eq_getElem hj

theorem lt_nil {P : ℕ → Prop} : ∀ i < 0, P i := fun _ h => absurd h (Nat.not_lt_zero _)

/-- one more part -/
theorem lt_cons {P : ℕ → Prop} {k : ℕ} (h : ∀ i < k, P i) (hk : P k) : ∀ i < k + 1, P i :=
  fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h i) (fun e => e ▸ hk)

/-- parts of `s` parts each -/
theorem lt_split {P : ℕ → Prop} {k s : ℕ} (h : ∀ i < k, ∀ j < s, P (i * s + j)) : ∀ i < k * s, P i := fun i hi => by
  have hs : 0 < s := Nat.pos_of_ne_zero (fun e => by simp [e] at hi)
  have := h (i / s) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)) (i % s) (Nat.mod_lt _ hs)
  rwa [Nat.mul_comm, Nat.div_add_mod] at this

end FCT
