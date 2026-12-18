import FourColorGeometry.Sym.Words

/-!
# `FwdOK` in row chunks

`FwdOK` checks every row of its table against every edge of the automaton. For a very large step this single
kernel decision needs more memory than one module should use, so the rows are checked in chunks
`(tab.drop (k * m)).take m`, one theorem per chunk, and joined here.
-/

namespace FourColor.Sym

open FourColor Color

/-- the start condition of `FwdOK` -/
def FwdStart (V : VA) (Ws : List ℕ) (tab : List (ℕ × Color × ℕ)) : Prop :=
  ∀ s ∈ V.st, ∀ e ∈ V.E, e.1 = s → e.2.1 = c0 → ∃ p ∈ Ws, (e.2.2, c0, p) ∈ tab

instance (V : VA) (Ws : List ℕ) (tab : List (ℕ × Color × ℕ)) : Decidable (FwdStart V Ws tab) := by
  unfold FwdStart; infer_instance

/-- the step and final conditions of `FwdOK` for the rows `sub` (successors are looked up in all of `tab`) -/
def FwdRows (V : VA) (W : Edges) (Wf : ℕ) (tab sub : List (ℕ × Color × ℕ)) : Prop :=
  (∀ t ∈ sub, ∀ e ∈ V.E, e.1 = t.1 → e.2.1 ≠ t.2.1 →
    ∃ t2 ∈ tab, t2.1 = e.2.2 ∧ t2.2.1 = e.2.1 ∧ (t.2.2, t.2.1 + e.2.1, t2.2.2) ∈ W) ∧
  (∀ t ∈ sub, t.1 ∈ V.acc → t.2.1 ≠ c0 → (t.2.2, t.2.1, Wf) ∈ W)

instance (V : VA) (W : Edges) (Wf : ℕ) (tab sub : List (ℕ × Color × ℕ)) :
    Decidable (FwdRows V W Wf tab sub) := by unfold FwdRows; infer_instance

theorem mem_chunk {α : Type} {l : List α} {x : α} (hx : x ∈ l) {m n : ℕ} (hm : 0 < m)
    (hn : l.length ≤ n * m) : ∃ k < n, x ∈ (l.drop (k * m)).take m := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨i / m, (Nat.div_lt_iff_lt_mul hm).2 (by omega), ?_⟩
  have h1 : i % m < m := Nat.mod_lt _ hm
  have h2 : i / m * m + i % m = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i m
  have h3 : i % m < ((l.drop (i / m * m)).take m).length := by
    simp only [List.length_take, List.length_drop]; omega
  have := List.getElem_mem h3
  simp only [List.getElem_take, List.getElem_drop] at this
  simpa only [h2] using this

/-- `FwdOK` from the start condition and `n` row chunks of size `m` -/
theorem fwdOK_of_chunks {V : VA} {W : Edges} {Ws : List ℕ} {Wf : ℕ} {tab : List (ℕ × Color × ℕ)} (m n : ℕ)
    (hm : 0 < m) (hn : tab.length ≤ n * m) (h0 : FwdStart V Ws tab)
    (hs : ∀ k ∈ List.range n, FwdRows V W Wf tab ((tab.drop (k * m)).take m)) : FwdOK V W Ws Wf tab := by
  refine ⟨h0, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨k, hk, hmem⟩ := mem_chunk ht hm hn
    exact (hs k (List.mem_range.2 hk)).1 t hmem
  · obtain ⟨k, hk, hmem⟩ := mem_chunk ht hm hn
    exact (hs k (List.mem_range.2 hk)).2 t hmem

end FourColor.Sym
