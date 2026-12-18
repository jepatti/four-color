import FourColorGeometry.H6.H6ShapeA

/-! # Hexagon tail shape, part B: the links of the hub and of the hexagon, every `j` (adjacency facts) -/

set_option maxHeartbeats 400000

namespace FourColor.H6ShapeN

open _root_.List Shape

/-! ### The hub -/

/-- The `i`-th neighbour of the hub `2j + 14` going round. -/
def nbh (j i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 4 else if i = 3 then 2 * j + 16 else
  if i = 4 then 2 * j + 17 else if i = 5 then 2 * j + 15 else if i = 6 then 2 * j + 13 else 2 * j + 19 - i

theorem nbh_spec (j i : ℕ) (hi : i < j + 9) :
    (i = 0 ∧ nbh j i = 2) ∨ (i = 1 ∧ nbh j i = 3) ∨ (i = 2 ∧ nbh j i = 4) ∨ (i = 3 ∧ nbh j i = 2 * j + 16) ∨
    (i = 4 ∧ nbh j i = 2 * j + 17) ∨ (i = 5 ∧ nbh j i = 2 * j + 15) ∨ (i = 6 ∧ nbh j i = 2 * j + 13) ∨
    (7 ≤ i ∧ i ≤ j + 8 ∧ nbh j i + i = 2 * j + 19) := by
  unfold nbh; split_ifs <;> omega

/-- The `i`-th neighbour of the hexagon `2j + 16` going round. -/
def nbq (j i : ℕ) : ℕ :=
  if i = 0 then 4 else if i = 1 then 5 else if i = 2 then 6 else if i = 3 then 2 * j + 19 else
  if i = 4 then 2 * j + 17 else 2 * j + 14

theorem nbq_spec (j i : ℕ) (hi : i < 6) :
    (i = 0 ∧ nbq j i = 4) ∨ (i = 1 ∧ nbq j i = 5) ∨ (i = 2 ∧ nbq j i = 6) ∨ (i = 3 ∧ nbq j i = 2 * j + 19) ∨
    (i = 4 ∧ nbq j i = 2 * j + 17) ∨ (i = 5 ∧ nbq j i = 2 * j + 14) := by
  unfold nbq; split_ifs <;> omega

def hubL (j : ℕ) : List ℕ := (range (j + 9)).map (nbh j)
def hexL (j : ℕ) : List ℕ := (range 6).map (nbq j)

theorem lin_simp {j u v : ℕ} : FEL6 j u v ↔
    ((u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = j + 11) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = j + 10) ∨ (u = 0 ∧ v = j + 12) ∨
      (u = 0 ∧ v = j + 11)) ∨
    (11 ≤ u ∧ u ≤ j + 10 ∧ (v + 1 = u ∨ u + v = 2 * j + 23 ∨ u + v = 2 * j + 22)) ∨
    ((u = 10 ∧ v = 9) ∨ (u = 10 ∧ v = 2 * j + 13) ∨ (u = 10 ∧ v = 2 * j + 12) ∨
      (u = 2 * j + 12 ∧ v = 2 * j + 13) ∨ (u = 2 * j + 12 ∧ v = 2 * j + 14) ∨ (u = 2 * j + 12 ∧ v = 2 * j + 11) ∨
      (u = 2 * j + 13 ∧ v = 9) ∨ (u = 2 * j + 13 ∧ v = 2 * j + 15) ∨ (u = 2 * j + 13 ∧ v = 2 * j + 14)) ∨
    ((j + 11 ≤ u ∧ u ≤ 2 * j + 11 ∧ v = 2 * j + 14) ∨ (u = j + 11 ∧ v = 2) ∨
      (j + 12 ≤ u ∧ u ≤ 2 * j + 11 ∧ v + 1 = u)) ∨
    ((u = 2 ∧ v = 2 * j + 14) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2 * j + 14) ∨ (u = 3 ∧ v = 4)) ∨
    ((u = 4 ∧ v = 2 * j + 14) ∨ (u = 4 ∧ v = 2 * j + 16) ∨ (u = 4 ∧ v = 5) ∨ (u = 2 * j + 14 ∧ v = 2 * j + 15) ∨
      (u = 2 * j + 14 ∧ v = 2 * j + 17) ∨ (u = 2 * j + 14 ∧ v = 2 * j + 16) ∨
      (u = 2 * j + 15 ∧ v = 9) ∨ (u = 2 * j + 15 ∧ v = 2 * j + 18) ∨ (u = 2 * j + 15 ∧ v = 2 * j + 17) ∨
      (u = 2 * j + 17 ∧ v = 2 * j + 18) ∨ (u = 2 * j + 17 ∧ v = 2 * j + 19) ∨ (u = 2 * j + 17 ∧ v = 2 * j + 16) ∨
      (u = 5 ∧ v = 2 * j + 16) ∨ (u = 5 ∧ v = 6) ∨ (u = 2 * j + 16 ∧ v = 2 * j + 19) ∨
      (u = 2 * j + 16 ∧ v = 6) ∨ (u = 6 ∧ v = 2 * j + 19) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 2 * j + 19) ∨
      (u = 7 ∧ v = 8) ∨ (u = 2 * j + 19 ∧ v = 2 * j + 18) ∨ (u = 2 * j + 19 ∧ v = 8) ∨
      (u = 2 * j + 18 ∧ v = 9) ∨ (u = 2 * j + 18 ∧ v = 8) ∨ (u = 9 ∧ v = 8)) := by
  simp only [FEL6, h6MidE, h6TailE, mem_cons, not_mem_nil, or_false, Prod.mk.injEq]

theorem adjh_lin {j x y : ℕ} : Shape.adj (faceEdges (h6Prog (j + 2))) x y = true ↔
    (FEL6 j x y ∨ FEL6 j y x) := by rw [adjh_iff, adj6_lin]

/-! ### Neighbours of each face round the hub and the hexagon (one `omega` each) -/

theorem n2 {j y : ℕ} (h : Adj6 j 2 y) : y = 1 ∨ y = j + 11 ∨ y = 2 * j + 14 ∨ y = 3 := by
  rw [adj6_lin, lin_simp, lin_simp] at h; omega
theorem n3 {j y : ℕ} (h : Adj6 j 3 y) : y = 2 ∨ y = 2 * j + 14 ∨ y = 4 := by
  rw [adj6_lin, lin_simp, lin_simp] at h; omega
theorem n4 {j y : ℕ} (h : Adj6 j 4 y) : y = 3 ∨ y = 2 * j + 14 ∨ y = 2 * j + 16 ∨ y = 5 := by
  rw [adj6_lin, lin_simp, lin_simp] at h; omega
theorem n5 {j y : ℕ} (h : Adj6 j 5 y) : y = 4 ∨ y = 2 * j + 16 ∨ y = 6 := by
  rw [adj6_lin, lin_simp, lin_simp] at h; omega
theorem n6 {j y : ℕ} (h : Adj6 j 6 y) : y = 5 ∨ y = 2 * j + 16 ∨ y = 2 * j + 19 ∨ y = 7 := by
  rw [adj6_lin, lin_simp, lin_simp] at h; omega
theorem nc1 {j y : ℕ} (h : Adj6 j (2 * j + 13) y) :
    y = 10 ∨ y = 2 * j + 12 ∨ y = 9 ∨ y = 2 * j + 15 ∨ y = 2 * j + 14 := by
  rw [adj6_lin, lin_simp, lin_simp] at h; omega
theorem nc3 {j y : ℕ} (h : Adj6 j (2 * j + 15) y) :
    y = 2 * j + 13 ∨ y = 2 * j + 14 ∨ y = 9 ∨ y = 2 * j + 18 ∨ y = 2 * j + 17 := by
  rw [adj6_lin, lin_simp, lin_simp] at h; omega
theorem nq1 {j y : ℕ} (h : Adj6 j (2 * j + 17) y) :
    y = 2 * j + 14 ∨ y = 2 * j + 15 ∨ y = 2 * j + 18 ∨ y = 2 * j + 19 ∨ y = 2 * j + 16 := by
  rw [adj6_lin, lin_simp, lin_simp] at h; omega
theorem nmid {j x y : ℕ} (h : Adj6 j x y) (h1 : j + 11 ≤ x) (h2 : x ≤ 2 * j + 12) :
    (x = j + 11 ∧ y = 2) ∨ y ≤ 1 ∨ (9 ≤ y ∧ y < j + 11) ∨ y + 1 = x ∨ y = x + 1 ∨
      (x = 2 * j + 12 ∧ y = 2 * j + 13) ∨ y = 2 * j + 14 := by
  rw [adj6_lin, lin_simp, lin_simp] at h; omega

theorem cyc_of_h (j i k : ℕ) (hi : i < j + 9) (hk : k < j + 9)
    (ha : Adj6 j (nbh j i) (nbh j k)) : CycNbr (j + 9) i k := by
  unfold CycNbr
  generalize hx : nbh j i = x at ha
  generalize hy : nbh j k = y at ha
  have h1 := nbh_spec j i hi; have h2 := nbh_spec j k hk
  rw [hx] at h1; rw [hy] at h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨h7, h8, hx'⟩
  · have := n2 ha; omega
  · have := n3 ha; omega
  · have := n4 ha; omega
  · have := q0_nbr6 (adj6_symm ha); omega
  · have := nq1 ha; omega
  · have := nc3 ha; omega
  · have := nc1 ha; omega
  · have := nmid ha (by omega) (by omega); omega

theorem cyc_of_q (j i k : ℕ) (hi : i < 6) (hk : k < 6)
    (ha : Adj6 j (nbq j i) (nbq j k)) : CycNbr 6 i k := by
  unfold CycNbr
  generalize hx : nbq j i = x at ha
  generalize hy : nbq j k = y at ha
  have h1 := nbq_spec j i hi; have h2 := nbq_spec j k hk
  rw [hx] at h1; rw [hy] at h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := n4 ha; omega
  · have := n5 ha; omega
  · have := n6 ha; omega
  · have := q3_nbr6 (adj6_symm ha); omega
  · have := nq1 ha; omega
  · have := hub_nbr6 (adj6_symm ha); omega

/-- Consecutive faces `x, x - 1` of the run `2j + 12, …, j + 11` touch. -/
theorem e_mid {j x v : ℕ} (h1 : j + 12 ≤ x) (h2 : x ≤ 2 * j + 12) (hv : v + 1 = x) : Adj6 j x v := by
  by_cases hx : x = 2 * j + 12
  · subst hx; obtain rfl : v = 2 * j + 11 := by omega
    adj
  · exact adj6_lin.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨h1, by omega, hv⟩)))))))

/-- The hub touches every face of the run `2j + 12, …, j + 11`. -/
theorem e_hub_mid {j x : ℕ} (h1 : j + 11 ≤ x) (h2 : x ≤ 2 * j + 12) : Adj6 j (2 * j + 14) x := by
  by_cases hx : x = 2 * j + 12
  · subst hx; adj
  · exact adj6_lin.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h1, by omega, rfl⟩))))))

theorem next_h (j i : ℕ) (hi : i < j + 9) : Adj6 j (nbh j i) (nbh j ((i + 1) % (j + 9))) := by
  have hmod : (i + 1) % (j + 9) = if i = j + 8 then 0 else i + 1 := by
    split_ifs with h
    · subst h; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  by_cases hl : i = j + 8
  · subst hl; rw [if_pos rfl]
    rw [show nbh j (j + 8) = j + 11 by have := nbh_spec j (j + 8) (by omega); omega, show nbh j 0 = 2 by rfl]
    adj
  simp only [hl, ite_false]
  have h2 := nbh_spec j (i + 1) (by omega)
  rcases nbh_spec j i hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨h7, h8, h⟩
  · rw [h, show nbh j (0 + 1) = 3 by omega]; adj
  · rw [h, show nbh j (1 + 1) = 4 by omega]; adj
  · rw [h, show nbh j (2 + 1) = 2 * j + 16 by omega]; adj
  · rw [h, show nbh j (3 + 1) = 2 * j + 17 by omega]; adj
  · rw [h, show nbh j (4 + 1) = 2 * j + 15 by omega]; adj
  · rw [h, show nbh j (5 + 1) = 2 * j + 13 by omega]; adj
  · rw [h, show nbh j (6 + 1) = 2 * j + 12 by omega]; adj
  · exact e_mid (by omega) (by omega) (by omega)

theorem next_q (j i : ℕ) (hi : i < 6) : Adj6 j (nbq j i) (nbq j ((i + 1) % 6)) := by
  interval_cases i
  · show Adj6 j 4 5; adj
  · show Adj6 j 5 6; adj
  · show Adj6 j 6 (2 * j + 19); adj
  · show Adj6 j (2 * j + 19) (2 * j + 17); adj
  · show Adj6 j (2 * j + 17) (2 * j + 14); adj
  · show Adj6 j (2 * j + 14) 4; adj

theorem of_cyc {n : ℕ} {f : ℕ → ℕ} {P : ℕ → ℕ → Prop}
    (hnext : ∀ i, i < n → P (f i) (f ((i + 1) % n)) ∨ P (f ((i + 1) % n)) (f i))
    (i k : ℕ) (hi : i < n) (hk : k < n) (h : CycNbr n i k) : P (f i) (f k) ∨ P (f k) (f i) := by
  unfold CycNbr at h
  rcases h with rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have := hnext i hi; rwa [Nat.mod_eq_of_lt hk] at this
  · have := hnext k hk; rw [Nat.mod_eq_of_lt hi] at this; exact this.symm
  · have := hnext k hk; rw [show k + 1 = n by omega, Nat.mod_self] at this; exact this.symm
  · have := hnext i hi; rwa [show i + 1 = n by omega, Nat.mod_self] at this

theorem getD_map_range (f : ℕ → ℕ) (n i : ℕ) (hi : i < n) : ((range n).map f).getD i 0 = f i := by
  simp [getD_eq_getElem?_getD, hi]

theorem hub_adj (j i : ℕ) (hi : i < j + 9) : Adj6 j (2 * j + 14) (nbh j i) := by
  rcases nbh_spec j i hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
  · rw [h]; adj
  · rw [h]; adj
  · rw [h]; adj
  · rw [h]; adj
  · rw [h]; adj
  · rw [h]; adj
  · rw [h]; adj
  · exact e_hub_mid (by omega) (by omega)

theorem hex_adj (j i : ℕ) (hi : i < 6) : Adj6 j (2 * j + 16) (nbq j i) := by
  interval_cases i
  · show Adj6 j (2 * j + 16) 4; adj
  · show Adj6 j (2 * j + 16) 5; adj
  · show Adj6 j (2 * j + 16) 6; adj
  · show Adj6 j (2 * j + 16) (2 * j + 19); adj
  · show Adj6 j (2 * j + 16) (2 * j + 17); adj
  · show Adj6 j (2 * j + 16) (2 * j + 14); adj

end FourColor.H6ShapeN
