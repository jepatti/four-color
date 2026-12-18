import FourColorGeometry.H6.H6Nbr
import FourColorGeometry.F7.F7Near

/-! # Every two ring faces of H6(n) are near to inner distance five, every n

Ring faces `2, 3, 4` touch the hub; `5, 6` touch `q0`; `7, 8` touch `q3`; every other ring face
touches a kernel face before the tail that touches the hub.  The only pairs that need distance
five are `7, 8` against the last kind, along `q3 – q1 – hub – foot`. -/

namespace FourColor

open _root_.List

/-- **Every two ring faces of H6 are near** (inner distance at most five). -/
theorem h6_ring_near (j p q : ℕ) (hp : p < j + 11) (hq : q < j + 11) :
    ((nearMatrix5 (j + 11) (2 * j + 20) (adjRows (h6Prog (j + 2)))).getD p []).getD q false = true := by
  unfold nearMatrix5
  rw [getD_map_range, if_pos (by omega), getD_map_range, if_pos (by omega)]
  have A : ∀ {k x : ℕ}, k < 2 * j + 20 → x < 2 * j + 20 → Adj6 j x k →
      ((adjRows (h6Prog (j + 2))).getD k []).getD x false = true := fun hk hx h => adj6_rows hk hx h
  have hH : 2 * j + 14 < 2 * j + 20 := by omega
  have h0 : 2 * j + 16 < 2 * j + 20 := by omega
  have h1 : 2 * j + 17 < 2 * j + 20 := by omega
  have h3 : 2 * j + 19 < 2 * j + 20 := by omega
  have aH : ∀ x, (x = 2 ∨ x = 3 ∨ x = 4) →
      ((adjRows (h6Prog (j + 2))).getD (2 * j + 14) []).getD x false = true := by
    rintro x (rfl | rfl | rfl) <;> exact A hH (by omega) (by adj)
  have aQ : ∀ x, (x = 5 ∨ x = 6) →
      ((adjRows (h6Prog (j + 2))).getD (2 * j + 16) []).getD x false = true := by
    rintro x (rfl | rfl) <;> exact A h0 (by omega) (by adj)
  have a3 : ∀ x, (x = 7 ∨ x = 8) →
      ((adjRows (h6Prog (j + 2))).getD (2 * j + 19) []).getD x false = true := by
    rintro x (rfl | rfl) <;> exact A h3 (by omega) (by adj)
  have hHQ0 := A hH h0 (show Adj6 j (2 * j + 16) (2 * j + 14) by adj)
  have hQ0H := A h0 hH (show Adj6 j (2 * j + 14) (2 * j + 16) by adj)
  have hHQ1 := A hH h1 (show Adj6 j (2 * j + 17) (2 * j + 14) by adj)
  have hQ1H := A h1 hH (show Adj6 j (2 * j + 14) (2 * j + 17) by adj)
  have hQ1Q3 := A h1 h3 (show Adj6 j (2 * j + 19) (2 * j + 17) by adj)
  have hQ3Q1 := A h3 h1 (show Adj6 j (2 * j + 17) (2 * j + 19) by adj)
  have hQ0Q3 := A h0 h3 (show Adj6 j (2 * j + 19) (2 * j + 16) by adj)
  have hQ3Q0 := A h3 h0 (show Adj6 j (2 * j + 16) (2 * j + 19) by adj)
  have cls : ∀ x, x < j + 11 → (x = 2 ∨ x = 3 ∨ x = 4) ∨ (x ≤ 1 ∨ 9 ≤ x) ∨ (x = 5 ∨ x = 6) ∨
      (x = 7 ∨ x = 8) := fun x hx => by omega
  have foot : ∀ x, x < j + 11 → (x ≤ 1 ∨ 9 ≤ x) → ∃ f, f < 2 * j + 20 ∧ j + 11 ≤ f ∧
      ((adjRows (h6Prog (j + 2))).getD f []).getD x false = true ∧
      ((adjRows (h6Prog (j + 2))).getD f []).getD (2 * j + 14) false = true ∧
      ((adjRows (h6Prog (j + 2))).getD (2 * j + 14) []).getD f false = true ∧
      (∀ y, ((adjRows (h6Prog (j + 2))).getD f []).getD y false = true →
        ((adjRows (h6Prog (j + 2))).getD (2 * j + 14) []).getD y false = true →
        ((adjRows (h6Prog (j + 2))).getD (2 * j + 17) []).getD y false = true →
        ((adjRows (h6Prog (j + 2))).getD (2 * j + 19) []).getD y false = true → False) := by
    intro x hx hc
    obtain ⟨f, f1, f2, f3, fa, fh⟩ := ring_foot6 j x hx hc
    exact ⟨f, by omega, f1, A (by omega) (by omega) fa, A (by omega) hH (adj6_symm fh),
      A hH (by omega) fh, fun y a b c d =>
        no_common_tail6 (rows_adj6 d) (rows_adj6 c) (rows_adj6 b) (rows_adj6 a) f1 f2 f3⟩
  have n1 : ∀ {a b : Bool}, a = true → (a || b) = true := fun h => by simp [h]
  have n2 : ∀ {a b c : Bool}, b = true → (a || b || c) = true := fun h => by simp [h]
  have n3 : ∀ {a b : Bool}, b = true → (a || b) = true := fun h => by simp [h]
  unfold nearPair5 nearPair4
  rcases cls p hp with cp | cp | cp | cp <;> rcases cls q hq with cq | cq | cq | cq
  · exact n1 (n1 (near_k (2 * j + 14) hH (by omega) (aH p cp) (aH q cq)))
  · obtain ⟨g, g0, g1, gq, gH, Hg, -⟩ := foot q hq cq
    exact n1 (n1 (near_km (2 * j + 14) g hH (by omega) g0 g1 (aH p cp) Hg gq))
  · exact n1 (n1 (near_km (2 * j + 14) (2 * j + 16) hH (by omega) h0 (by omega) (aH p cp) hHQ0
      (aQ q cq)))
  · exact n2 (dist4_intro (2 * j + 14) (2 * j + 17) (2 * j + 19) hH (by omega) h1 (by omega) h3
      (by omega) (aH p cp) hHQ1 hQ1Q3 (a3 q cq))
  · obtain ⟨f, f0, f1, fp, fH, Hf, -⟩ := foot p hp cp
    exact n1 (n1 (near_km f (2 * j + 14) f0 f1 hH (by omega) fp fH (aH q cq)))
  · obtain ⟨f, f0, f1, fp, fH, Hf, -⟩ := foot p hp cp
    obtain ⟨g, g0, g1, gq, gH, Hg, -⟩ := foot q hq cq
    exact n2 (dist4_intro f (2 * j + 14) g f0 f1 hH (by omega) g0 g1 fp fH Hg gq)
  · obtain ⟨f, f0, f1, fp, fH, Hf, -⟩ := foot p hp cp
    exact n2 (dist4_intro f (2 * j + 14) (2 * j + 16) f0 f1 hH (by omega) h0 (by omega) fp fH hHQ0
      (aQ q cq))
  · obtain ⟨f, f0, f1, fp, fH, Hf, fno⟩ := foot p hp cp
    exact n3 (dist5_intro f (2 * j + 14) (2 * j + 17) (2 * j + 19) f0 f1 hH (by omega) h1 (by omega)
      h3 (by omega) fp fH hHQ1 hQ1Q3 (a3 q cq) fno)
  · exact n1 (n1 (near_km (2 * j + 16) (2 * j + 14) h0 (by omega) hH (by omega) (aQ p cp) hQ0H
      (aH q cq)))
  · obtain ⟨g, g0, g1, gq, gH, Hg, -⟩ := foot q hq cq
    exact n2 (dist4_intro (2 * j + 16) (2 * j + 14) g h0 (by omega) hH (by omega) g0 g1 (aQ p cp)
      hQ0H Hg gq)
  · exact n1 (n1 (near_k (2 * j + 16) h0 (by omega) (aQ p cp) (aQ q cq)))
  · exact n1 (n1 (near_km (2 * j + 16) (2 * j + 19) h0 (by omega) h3 (by omega) (aQ p cp) hQ0Q3
      (a3 q cq)))
  · exact n2 (dist4_intro (2 * j + 19) (2 * j + 17) (2 * j + 14) h3 (by omega) h1 (by omega) hH
      (by omega) (a3 p cp) hQ3Q1 hQ1H (aH q cq))
  · obtain ⟨g, g0, g1, gq, gH, Hg, gno⟩ := foot q hq cq
    exact n3 (dist5_intro (2 * j + 19) (2 * j + 17) (2 * j + 14) g h3 (by omega) h1 (by omega) hH
      (by omega) g0 g1 (a3 p cp) hQ3Q1 hQ1H Hg gq (fun x a b c d => gno x d c b a))
  · exact n1 (n1 (near_km (2 * j + 19) (2 * j + 16) h3 (by omega) h0 (by omega) (a3 p cp) hQ3Q0
      (aQ q cq)))
  · exact n1 (n1 (near_k (2 * j + 19) h3 (by omega) (a3 p cp) (a3 q cq)))

/-- So the lift link of H6 is plain equality. -/
theorem h6_lk_eq {j h t : ℕ}
    (hl : liftLkA (j + 11) (nearMatrix5 (j + 11) (2 * j + 20) (adjRows (h6Prog (j + 2)))) h t = true) :
    h = t := by
  unfold liftLkA at hl
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  rcases hl with h | ⟨⟨hh, ht⟩, hM⟩
  · exact h
  · rw [h6_ring_near j h t hh ht] at hM; exact absurd hM (by simp)

end FourColor
