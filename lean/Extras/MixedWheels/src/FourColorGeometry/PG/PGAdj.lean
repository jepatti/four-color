import FourColorGeometry.PG.PGProg
import FourColorGeometry.MW.MWAdj

/-! # Pentagon wheel with one gap: what the edges are (soundness of `pgE`)

`R = j + 4` ring names, `p = j + 2` wheel faces `R + i`, hub `R + p`.  With `xe` (`0 ↦ R`),
wheel face `i ≥ 1` meets the ring names `xe = R + 1 - i` and `xe = R - i` (its two corners);
`w_0` meets `0, 1, 2`; the last wheel face `w_{j+1}` also meets `z = 2`, and so does the hub. -/

namespace FourColor
namespace PG

open _root_.List MW

/-- ring name `x` is a neighbor of wheel face `i` -/
def WA (j i x : ℕ) : Prop :=
  x < j + 4 ∧ ((i = 0 ∧ x ≤ 2) ∨ (1 ≤ i ∧ (xe (j + 4) x = j + 5 - i ∨ xe (j + 4) x = j + 4 - i)) ∨
    (i = j + 1 ∧ x = 2))

instance (j i x : ℕ) : Decidable (WA j i x) := by unfold WA; infer_instance

/-- the edges, one orientation -/
def SE (j x y : ℕ) : Prop :=
  (x < j + 4 ∧ y < j + 4 ∧ (x = y + 1 ∨ (x = 0 ∧ y = j + 3))) ∨
  (∃ i < j + 2, y = j + 4 + i ∧ WA j i x) ∨
  (∃ i, i + 1 < j + 2 ∧ x = j + 4 + i + 1 ∧ y = j + 4 + i) ∨
  (y = j + 4 + (j + 2) ∧ ((∃ i < j + 2, x = j + 4 + i) ∨ x = 2))

def S (j x y : ℕ) : Prop := SE j x y ∨ SE j y x

theorem s_symm {j x y : ℕ} (h : S j x y) : S j y x := Or.symm h

theorem s_ring {j x y : ℕ} (hx : x < j + 4) (h : x = y + 1) : S j x y := Or.inl (Or.inl ⟨hx, by omega, Or.inl h⟩)

theorem s_w {j x i : ℕ} (hi : i < j + 2) (hw : WA j i x) : S j x (j + 4 + i) :=
  Or.inl (Or.inr (Or.inl ⟨i, hi, rfl, hw⟩))

theorem s_ww {j i : ℕ} (hi : i + 1 < j + 2) : S j (j + 4 + i + 1) (j + 4 + i) :=
  Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)))

theorem s_hub {j i : ℕ} (hi : i < j + 2) : S j (j + 4 + i) (j + 4 + (j + 2)) :=
  Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨i, hi, rfl⟩⟩)))

theorem s_hubz {j : ℕ} : S j 2 (j + 4 + (j + 2)) :=
  Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))

theorem eMid_soundP (j : ℕ) : ∀ c k, k + c = j →
    ∀ e ∈ eMid (j + 4) (j + 4 - 1 - k) (k + 1) (replicate c false), S j e.1 e.2
  | 0, _, _ => by simp [eMid]
  | c + 1, k, hk => by
    intro e he
    rw [replicate_succ] at he
    simp only [eMid, mem_append, mem_cons, not_mem_nil, or_false] at he
    rcases he with (rfl | rfl | rfl) | he
    · exact s_ring (by omega) (by omega)
    · have := s_w (j := j) (x := j + 4 - 1 - k) (i := k + 2) (by omega)
        ⟨by omega, Or.inr (Or.inl ⟨by omega, Or.inl (by simp [xe]; omega)⟩)⟩
      simpa [show j + 4 + (k + 1) + 1 = j + 4 + (k + 2) by omega] using this
    · have := s_w (j := j) (x := j + 4 - 1 - k) (i := k + 1) (by omega)
        ⟨by omega, Or.inr (Or.inl ⟨by omega, Or.inr (by simp [xe]; omega)⟩)⟩
      simpa using this
    · have := eMid_soundP j c (k + 1) (by omega)
      rw [show j + 4 - 1 - (k + 1) = j + 4 - 1 - k - 1 by omega,
        show k + 1 + 1 = k + 2 by omega] at this
      exact this e (by simpa using he)

theorem ychz_soundP (j : ℕ) : ∀ i, i ≤ j → ∀ e ∈ ychz (j + 4 + j + 2) (j + 4) i, S j e.1 e.2
  | 0, _ => by
    intro e he
    simp only [ychz, mem_cons, not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · have := s_hub (j := j) (i := 0) (by omega); simpa [show j + 4 + (j + 2) = j + 4 + j + 2 by omega] using this
    · exact s_symm (s_w (j := j) (i := 0) (by omega) ⟨by omega, Or.inl ⟨rfl, le_rfl⟩⟩) |> fun h => by simpa using h
    · have := s_symm (s_hubz (j := j)); simpa [show j + 4 + (j + 2) = j + 4 + j + 2 by omega] using this
  | i + 1, hi => by
    intro e he
    simp only [ychz, mem_cons] at he
    rcases he with rfl | rfl | he
    · have := s_hub (j := j) (i := i + 1) (by omega)
      simpa [show j + 4 + (j + 2) = j + 4 + j + 2 by omega, show j + 4 + (i + 1) = j + 4 + i + 1 by omega] using this
    · exact s_ww (by omega)
    · exact ychz_soundP j i (by omega) e he

/-- **Every edge of `pgE` is a structural edge.** -/
theorem pgE_sound (j : ℕ) : ∀ e ∈ pgE j, S j e.1 e.2 := by
  intro e he
  simp only [pgE, mem_append, mem_cons, not_mem_nil, or_false] at he
  rcases he with ((rfl | rfl | rfl | rfl | rfl | rfl) | he) | he
  · exact s_ring (by omega) rfl
  · have := s_w (j := j) (i := 0) (x := 1) (by omega) ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩; simpa using this
  · exact s_symm (s_ring (by omega) rfl)
  · exact Or.inl (Or.inl ⟨by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩)
  · have := s_w (j := j) (i := 1) (x := 0) (by omega) ⟨by omega, Or.inr (Or.inl ⟨le_rfl, Or.inl (by simp [xe])⟩)⟩
    simpa using this
  · have := s_w (j := j) (i := 0) (x := 0) (by omega) ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩; simpa using this
  · exact eMid_soundP j j 0 (by omega) e (by simpa using he)
  · simp only [pTail, mem_append, mem_cons, not_mem_nil, or_false] at he
    rcases he with (rfl | rfl | rfl | rfl | rfl) | he
    · exact s_ring (by omega) rfl
    · have := s_w (j := j) (i := j + 1) (x := 3) (by omega)
        ⟨by omega, Or.inr (Or.inl ⟨by omega, Or.inr (by simp [xe])⟩)⟩
      simpa [show j + 4 + (j + 1) = j + 4 + j + 1 by omega] using this
    · have := s_symm (s_w (j := j) (i := j + 1) (x := 2) (by omega) ⟨by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)
      simpa [show j + 4 + (j + 1) = j + 4 + j + 1 by omega] using this
    · have := s_hub (j := j) (i := j + 1) (by omega)
      simpa [show j + 4 + (j + 1) = j + 4 + j + 1 by omega, show j + 4 + (j + 2) = j + 4 + j + 2 by omega] using this
    · have := s_ww (j := j) (i := j) (by omega)
      simpa using this
    · exact ychz_soundP j j le_rfl e (by simpa [show j + 4 + j + 2 = j + 4 + j + 2 from rfl] using he)

end PG
end FourColor
