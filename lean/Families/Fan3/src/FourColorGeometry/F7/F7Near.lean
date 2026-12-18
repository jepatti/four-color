import FourColorGeometry.F7.F7Nbr
import Lean632.LiftCheckB5

/-! # Every two ring faces of F7(n) are near to inner distance five, every n -/

namespace FourColor

open _root_.List

section generic
variable {R N : ℕ} {rows : List (List Bool)} {p q : ℕ}

local notation "RW" k "," x => (List.getD (List.getD rows k []) x false = true)

theorem near_k (k : ℕ) (hk : k < N) (hR : R ≤ k) (h1 : RW k, p) (h2 : RW k, q) :
    nearPair R N rows p q = true := by
  simp only [nearPair, any_eq_true, mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  exact ⟨k, hk, ⟨hR, h1⟩, Or.inl h2⟩

theorem near_km (k m : ℕ) (hk : k < N) (hR : R ≤ k) (hm : m < N) (hRm : R ≤ m)
    (h1 : RW k, p) (h2 : RW k, m) (h3 : RW m, q) : nearPair R N rows p q = true := by
  simp only [nearPair, any_eq_true, mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  exact ⟨k, hk, ⟨hR, h1⟩, Or.inr ⟨m, hm, ⟨hRm, h2⟩, h3⟩⟩

theorem dist4_intro (k m n : ℕ) (hk : k < N) (hR : R ≤ k) (hm : m < N) (hRm : R ≤ m)
    (hn : n < N) (hRn : R ≤ n)
    (h1 : RW k, p) (h2 : RW k, m) (h3 : RW m, n) (h4 : RW n, q) : dist4 R N rows p q = true := by
  simp only [dist4, any_eq_true, mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨k, hk, ⟨hR, h1⟩, m, hm, ⟨hRm, h2⟩, n, hn, ⟨hRn, h3⟩, h4⟩

theorem dist5_intro (k m n t : ℕ) (hk : k < N) (hR : R ≤ k) (hm : m < N) (hRm : R ≤ m)
    (hn : n < N) (hRn : R ≤ n) (ht : t < N) (hRt : R ≤ t)
    (h1 : RW k, p) (h2 : RW k, m) (h3 : RW m, n) (h4 : RW n, t) (h5 : RW t, q)
    (hno : ∀ x, (RW k, x) → (RW m, x) → (RW n, x) → (RW t, x) → False) :
    dist5 R N rows p q = true := by
  simp only [dist5, any_eq_true, mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', any_eq_false, not_and, Bool.not_eq_true]
  refine ⟨k, hk, ⟨hR, h1⟩, m, hm, ⟨hRm, h2⟩, n, hn, ⟨hRn, h3⟩, t, ht, ⟨⟨⟨hRt, h4⟩, h5⟩, ?_⟩⟩
  rintro x _ ⟨⟨a, b⟩, c⟩
  by_contra d
  exact hno x a b c (by simpa using d)

end generic

theorem adj_Sx {j p : ℕ} (h : p = j + 7 ∨ p = j + 8 ∨ p = j + 9) : Adj7 j p (2 * j + 17) := by
  rcases h with rfl | rfl | rfl
  · exact adj_j7_S j
  · exact adj_j8_S j
  · exact adj7_symm (adj_S_j9 j)

theorem adj_V {j p : ℕ} (h : p = j + 5 ∨ p = j + 6) : Adj7 j p (2 * j + 18) := by
  rcases h with rfl | rfl
  · exact adj_j5_v4 j
  · exact adj_j6_v4 j

/-- **Every two ring faces of F7 are near** (inner distance at most five). -/
theorem f7_ring_near (j p q : ℕ) (hp : p < j + 11) (hq : q < j + 11) :
    ((nearMatrix5 (j + 11) (2 * j + 19) (adjRows (f7Prog j))).getD p []).getD q false = true := by
  unfold nearMatrix5
  rw [getD_map_range, if_pos (by omega), getD_map_range, if_pos (by omega)]
  have A : ∀ {k x : ℕ}, k < 2 * j + 19 → x < 2 * j + 19 → Adj7 j x k →
      ((adjRows (f7Prog j)).getD k []).getD x false = true := fun hk hx h => adj7_rows hk hx h
  have hS : (2 * j + 17) < 2 * j + 19 := by omega
  have hV : (2 * j + 18) < 2 * j + 19 := by omega
  have hH : (j + 13) < 2 * j + 19 := by omega
  have cls : ∀ x, x < j + 11 → x ≤ j + 4 ∨ (x = j + 5 ∨ x = j + 6) ∨
      (x = j + 7 ∨ x = j + 8 ∨ x = j + 9) ∨ x = j + 10 := fun x hx => by omega
  have hno : ∀ x, ((adjRows (f7Prog j)).getD (2 * j + 18) []).getD x false = true →
      ((adjRows (f7Prog j)).getD (2 * j + 17) []).getD x false = true →
      ((adjRows (f7Prog j)).getD (j + 13) []).getD x false = true → False :=
    fun x a b c => no_common_v4_S_hub (rows_adj7 a) (rows_adj7 b) (rows_adj7 c)
  have n1 : ∀ {a b : Bool}, a = true → (a || b) = true := fun h => by simp [h]
  have n2 : ∀ {a b c : Bool}, b = true → (a || b || c) = true := fun h => by simp [h]
  have n3 : ∀ {a b : Bool}, b = true → (a || b) = true := fun h => by simp [h]
  unfold nearPair5 nearPair4
  rcases cls p hp with cp | cp | cp | cp <;> rcases cls q hq with cq | cq | cq | cq
  · obtain ⟨f, f1, f2, fa, fh⟩ := ring_five_hub j p cp
    obtain ⟨g, g1, g2, ga, gh⟩ := ring_five_hub j q cq
    exact n2 (dist4_intro f (j + 13) g (by omega) (by omega) hH (by omega) (by omega) (by omega)
      (A (by omega) (by omega) fa) (A (by omega) hH (adj7_symm fh)) (A hH (by omega) gh)
      (A (by omega) (by omega) ga))
  · obtain ⟨f, f1, f2, fa, fh⟩ := ring_five_hub j p cp
    exact n3 (dist5_intro f (j + 13) (2 * j + 17) (2 * j + 18) (by omega) (by omega) hH (by omega)
      hS (by omega) hV (by omega)
      (A (by omega) (by omega) fa) (A (by omega) hH (adj7_symm fh)) (A hH hS (adj_S_hub j))
      (A hS hV (adj_v4_S j)) (A hV (by omega) (adj_V cq)) (fun x _ b c d => hno x d c b))
  · obtain ⟨f, f1, f2, fa, fh⟩ := ring_five_hub j p cp
    exact n2 (dist4_intro f (j + 13) (2 * j + 17) (by omega) (by omega) hH (by omega) hS (by omega)
      (A (by omega) (by omega) fa) (A (by omega) hH (adj7_symm fh)) (A hH hS (adj_S_hub j))
      (A hS (by omega) (adj_Sx cq)))
  · obtain ⟨f, f1, f2, fa, fh⟩ := ring_five_hub j p cp
    subst cq
    exact n1 (n1 (near_km f (j + 13) (by omega) (by omega) hH (by omega)
      (A (by omega) (by omega) fa) (A (by omega) hH (adj7_symm fh))
      (A hH (by omega) (adj7_symm (adj_hub_j10 j)))))
  · obtain ⟨g, g1, g2, ga, gh⟩ := ring_five_hub j q cq
    exact n3 (dist5_intro (2 * j + 18) (2 * j + 17) (j + 13) g hV (by omega) hS (by omega)
      hH (by omega) (by omega) (by omega)
      (A hV (by omega) (adj_V cp)) (A hV hS (adj7_symm (adj_v4_S j)))
      (A hS hH (adj7_symm (adj_S_hub j))) (A hH (by omega) gh) (A (by omega) (by omega) ga)
      (fun x a b c _ => hno x a b c))
  · exact n1 (n1 (near_k (2 * j + 18) hV (by omega) (A hV (by omega) (adj_V cp))
      (A hV (by omega) (adj_V cq))))
  · exact n1 (n1 (near_km (2 * j + 18) (2 * j + 17) hV (by omega) hS (by omega)
      (A hV (by omega) (adj_V cp)) (A hV hS (adj7_symm (adj_v4_S j))) (A hS (by omega) (adj_Sx cq))))
  · subst cq
    exact n2 (dist4_intro (2 * j + 18) (2 * j + 17) (j + 13) hV (by omega) hS (by omega) hH (by omega)
      (A hV (by omega) (adj_V cp)) (A hV hS (adj7_symm (adj_v4_S j)))
      (A hS hH (adj7_symm (adj_S_hub j))) (A hH (by omega) (adj7_symm (adj_hub_j10 j))))
  · obtain ⟨g, g1, g2, ga, gh⟩ := ring_five_hub j q cq
    exact n2 (dist4_intro (2 * j + 17) (j + 13) g hS (by omega) hH (by omega) (by omega) (by omega)
      (A hS (by omega) (adj_Sx cp)) (A hS hH (adj7_symm (adj_S_hub j))) (A hH (by omega) gh)
      (A (by omega) (by omega) ga))
  · exact n1 (n1 (near_km (2 * j + 17) (2 * j + 18) hS (by omega) hV (by omega)
      (A hS (by omega) (adj_Sx cp)) (A hS hV (adj_v4_S j)) (A hV (by omega) (adj_V cq))))
  · exact n1 (n1 (near_k (2 * j + 17) hS (by omega) (A hS (by omega) (adj_Sx cp))
      (A hS (by omega) (adj_Sx cq))))
  · subst cq
    exact n1 (n1 (near_km (2 * j + 17) (j + 13) hS (by omega) hH (by omega)
      (A hS (by omega) (adj_Sx cp)) (A hS hH (adj7_symm (adj_S_hub j)))
      (A hH (by omega) (adj7_symm (adj_hub_j10 j)))))
  · obtain ⟨g, g1, g2, ga, gh⟩ := ring_five_hub j q cq
    subst cp
    exact n1 (n1 (near_km (j + 13) g hH (by omega) (by omega) (by omega)
      (A hH (by omega) (adj7_symm (adj_hub_j10 j))) (A hH (by omega) gh)
      (A (by omega) (by omega) ga)))
  · subst cp
    exact n2 (dist4_intro (j + 13) (2 * j + 17) (2 * j + 18) hH (by omega) hS (by omega) hV (by omega)
      (A hH (by omega) (adj7_symm (adj_hub_j10 j))) (A hH hS (adj_S_hub j))
      (A hS hV (adj_v4_S j)) (A hV (by omega) (adj_V cq)))
  · subst cp
    exact n1 (n1 (near_km (j + 13) (2 * j + 17) hH (by omega) hS (by omega)
      (A hH (by omega) (adj7_symm (adj_hub_j10 j))) (A hH hS (adj_S_hub j))
      (A hS (by omega) (adj_Sx cq))))
  · subst cp cq
    exact n1 (n1 (near_k (j + 13) hH (by omega) (A hH (by omega) (adj7_symm (adj_hub_j10 j)))
      (A hH (by omega) (adj7_symm (adj_hub_j10 j)))))

/-- So the lift link of F7 is plain equality. -/
theorem f7_lk_eq {j h t : ℕ}
    (hl : liftLkA (j + 11) (nearMatrix5 (j + 11) (2 * j + 19) (adjRows (f7Prog j))) h t = true) :
    h = t := by
  unfold liftLkA at hl
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  rcases hl with h | ⟨⟨hh, ht⟩, hM⟩
  · exact h
  · rw [f7_ring_near j h t hh ht] at hM; exact absurd hM (by simp)

end FourColor
