import FourColorGeometry.Fan3N.F3Rows
import FourColorGeometry.F7.F7Near

/-! # Every two ring faces of the n − 3 fan are near, every `n = m + 6`

Ring faces `0, 1, 2` touch the hub `m + 7`; every other ring face touches a five that touches
the hub, so any two ring faces are joined through at most three kernel faces. -/

namespace FourColor

open _root_.List

theorem adj3_of {m x y : ℕ} (h : FEP3 m x y) : Adj3 m x y := adj3_iff_fep.mpr (Or.inl h)
theorem adj3_of' {m x y : ℕ} (h : FEP3 m y x) : Adj3 m x y := adj3_iff_fep.mpr (Or.inr h)

theorem hub_ring3 (m p : ℕ) (hp : p ≤ 2) : Adj3 m p (m + 7) := by
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;>
    exact adj3_of (by unfold FEP3; simp)

theorem ring_foot3 (m p : ℕ) (hp : p < m + 7) (h3 : 3 ≤ p) :
    ∃ f, m + 8 ≤ f ∧ f ≤ 2 * m + 10 ∧ Adj3 m p f ∧ Adj3 m f (m + 7) := by
  have hub : ∀ f, m + 8 ≤ f → f ≤ 2 * m + 10 → Adj3 m f (m + 7) := fun f h1 h2 => by
    rcases (by omega : f = m + 8 ∨ m + 9 ≤ f) with rfl | h
    · exact adj3_of' (by unfold FEP3; omega)
    · exact adj3_of (by unfold FEP3; omega)
  rcases (by omega : p = 3 ∨ (4 ≤ p ∧ p ≤ m + 4) ∨ p = m + 5 ∨ p = m + 6) with rfl | hp' | rfl | rfl
  · exact ⟨m + 9, by omega, by omega, adj3_of (by unfold FEP3; omega), hub _ (by omega) (by omega)⟩
  · exact ⟨p + m + 5, by omega, by omega, adj3_of (by unfold FEP3; omega), hub _ (by omega) (by omega)⟩
  · exact ⟨m + 8, by omega, by omega, adj3_of (by unfold FEP3; omega), hub _ (by omega) (by omega)⟩
  · exact ⟨m + 8, by omega, by omega, adj3_of (by unfold FEP3; omega), hub _ (by omega) (by omega)⟩

/-- **Every two ring faces of the n − 3 fan are near.** -/
theorem fan3_ring_near (m p q : ℕ) (hp : p < m + 7) (hq : q < m + 7) :
    ((nearMatrix5 (m + 7) (2 * m + 11) (adjRows (fan3N (m + 6)))).getD p []).getD q false = true := by
  unfold nearMatrix5
  rw [getD_map_range, if_pos (by omega), getD_map_range, if_pos (by omega)]
  have A : ∀ {k x : ℕ}, k < 2 * m + 11 → x < 2 * m + 11 → Adj3 m x k →
      ((adjRows (fan3N (m + 6))).getD k []).getD x false = true := fun hk hx h => adj3_rows hk hx h
  have hH : m + 7 < 2 * m + 11 := by omega
  have n1 : ∀ {a b : Bool}, a = true → (a || b) = true := fun h => by simp [h]
  have n3 : ∀ {a b : Bool}, b = true → (a || b) = true := fun h => by simp [h]
  unfold nearPair5 nearPair4
  by_cases cp : p ≤ 2 <;> by_cases cq : q ≤ 2
  · exact n1 (n1 (near_k (m + 7) hH le_rfl (A hH (by omega) (hub_ring3 m p cp))
      (A hH (by omega) (hub_ring3 m q cq))))
  · obtain ⟨g, g1, g2, gq, gH⟩ := ring_foot3 m q hq (by omega)
    exact n1 (n1 (near_km (m + 7) g hH le_rfl (by omega) (by omega) (A hH (by omega) (hub_ring3 m p cp))
      (A hH (by omega) gH) (A (by omega) (by omega) gq)))
  · obtain ⟨f, f1, f2, fp, fH⟩ := ring_foot3 m p hp (by omega)
    exact n1 (n1 (near_km f (m + 7) (by omega) (by omega) hH le_rfl (A (by omega) (by omega) fp)
      (A (by omega) hH (adj3_symm fH)) (A hH (by omega) (hub_ring3 m q cq))))
  · obtain ⟨f, f1, f2, fp, fH⟩ := ring_foot3 m p hp (by omega)
    obtain ⟨g, g1, g2, gq, gH⟩ := ring_foot3 m q hq (by omega)
    exact n1 (n3 (dist4_intro f (m + 7) g (by omega) (by omega) hH le_rfl (by omega) (by omega)
      (A (by omega) (by omega) fp) (A (by omega) hH (adj3_symm fH)) (A hH (by omega) gH)
      (A (by omega) (by omega) gq)))

/-- So the lift link of the n − 3 fan is plain equality. -/
theorem fan3_lk_eq {m h t : ℕ}
    (hl : liftLkA (m + 7) (nearMatrix5 (m + 7) (2 * m + 11) (adjRows (fan3N (m + 6)))) h t = true) :
    h = t := by
  unfold liftLkA at hl
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  rcases hl with h | ⟨⟨hh, ht⟩, hM⟩
  · exact h
  · rw [fan3_ring_near m h t hh ht] at hM; exact absurd hM (by simp)

end FourColor
