import FourColorGeometry.F7.F7Rows

/-! # Neighbourhood facts in F7(n), every n

Names: ring `0 .. j+10`; `f₁ = j+11`, `f₂ = j+12`, hub `j+13`, `f_(3+t) = j+14+t` (`t ≤ j`),
`g = 2j+15`, `v1 = 2j+16`, `S = 2j+17`, `v4 = 2j+18`. -/

namespace FourColor

open _root_.List

macro "fep_unfold" "at" h:ident : tactic =>
  `(tactic| simp only [adj7_iff, FEP7, BZ, f7TailE, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at $h:ident)

macro "ar" : tactic =>
  `(tactic| first | omega | exact True.intro | (simp only [true_and, and_true] <;> first | omega | exact True.intro))

macro "mem_ar" : tactic =>
  `(tactic| (simp only [f7TailE, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;> (repeat' (first | (apply Or.inl; ar; done) | (apply Or.inr))) <;> ar))

theorem bz_ex (j t : ℕ) : ∃ b, BZ (j + 12) (j + 14) t b := by
  rcases Nat.eq_zero_or_pos t with rfl | h
  · exact ⟨j + 12, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨j + 13 + t, Or.inr ⟨h, by omega⟩⟩

theorem adj7_pre {j u v : ℕ} (h : (u, v) ∈ [(1, 0), (1, j + 11), (1, 2), (2, j + 11), (2, j + 12),
    (2, 3), (j + 11, 0), (j + 11, j + 13), (j + 11, j + 12)]) : Adj7 j u v :=
  adj7_iff.mpr (Or.inl (Or.inl h))

theorem adj7_blk {j u v t b : ℕ} (ht : t < j) (hb : BZ (j + 12) (j + 14) t b)
    (h : (u, v) ∈ [(3 + t, b), (3 + t, j + 14 + t), (3 + t, 3 + t + 1), (b, j + 13),
      (b, j + 14 + t)]) : Adj7 j u v :=
  adj7_iff.mpr (Or.inl (Or.inr (Or.inl ⟨t, ht, b, hb, h⟩)))

theorem adj7_tailb {j u v b : ℕ} (hb : BZ (j + 12) (j + 14) j b)
    (h : (u, v) ∈ f7TailE b (3 + j) (j + 14 + j) 0 (j + 13)) : Adj7 j u v :=
  adj7_iff.mpr (Or.inl (Or.inr (Or.inr ⟨b, hb, h⟩)))

theorem adj7_tail {j u v : ℕ} (h : ∀ b, (u, v) ∈ f7TailE b (3 + j) (j + 14 + j) 0 (j + 13)) :
    Adj7 j u v := by
  obtain ⟨b, hb⟩ := bz_ex j j
  exact adj7_tailb hb (h b)

/-! ### Existence -/

theorem adj_j7_S (j : ℕ) : Adj7 j (j + 7) (2 * j + 17) := adj7_tail fun b => by mem_ar
theorem adj_j8_S (j : ℕ) : Adj7 j (j + 8) (2 * j + 17) := adj7_tail fun b => by mem_ar
theorem adj_S_j9 (j : ℕ) : Adj7 j (2 * j + 17) (j + 9) := adj7_tail fun b => by mem_ar
theorem adj_S_hub (j : ℕ) : Adj7 j (2 * j + 17) (j + 13) := adj7_tail fun b => by mem_ar
theorem adj_v4_S (j : ℕ) : Adj7 j (2 * j + 18) (2 * j + 17) := adj7_tail fun b => by mem_ar
theorem adj_j5_v4 (j : ℕ) : Adj7 j (j + 5) (2 * j + 18) := adj7_tail fun b => by mem_ar
theorem adj_j6_v4 (j : ℕ) : Adj7 j (j + 6) (2 * j + 18) := adj7_tail fun b => by mem_ar
theorem adj_hub_j10 (j : ℕ) : Adj7 j (j + 13) (j + 10) := adj7_tail fun b => by mem_ar
theorem adj_kn_hub (j : ℕ) : Adj7 j (2 * j + 14) (j + 13) := adj7_tail fun b => by mem_ar
theorem adj_kn_g (j : ℕ) : Adj7 j (2 * j + 14) (2 * j + 15) := adj7_tail fun b => by mem_ar
theorem adj_g_hub (j : ℕ) : Adj7 j (2 * j + 15) (j + 13) := adj7_tail fun b => by mem_ar
theorem adj_g_v1 (j : ℕ) : Adj7 j (2 * j + 15) (2 * j + 16) := adj7_tail fun b => by mem_ar
theorem adj_g_S (j : ℕ) : Adj7 j (2 * j + 15) (2 * j + 17) := adj7_tail fun b => by mem_ar
theorem adj_j3_kn (j : ℕ) : Adj7 j (j + 3) (2 * j + 14) := adj7_tail fun b => by mem_ar
theorem adj_kn_j4 (j : ℕ) : Adj7 j (2 * j + 14) (j + 4) := adj7_tail fun b => by mem_ar

/-- A five `f_(3+t)` with `t < j` touches the hub. -/
theorem adj_five_hub {j t : ℕ} (ht : t < j) : Adj7 j (j + 14 + t) (j + 13) := by
  rcases Nat.lt_or_ge (t + 1) j with h | h
  · exact adj7_blk (t := t + 1) (b := j + 14 + t) h (Or.inr ⟨by omega, by omega⟩) (by mem_ar)
  · exact adj7_tailb (b := j + 14 + t) (Or.inr ⟨by omega, by omega⟩) (by mem_ar)

/-- Every ring face `p ≤ j + 4` touches a five that touches the hub. -/
theorem ring_five_hub (j p : ℕ) (hp : p ≤ j + 4) :
    ∃ f, j + 11 ≤ f ∧ f ≤ 2 * j + 14 ∧ Adj7 j p f ∧ Adj7 j f (j + 13) := by
  by_cases h2 : p ≤ 2
  · refine ⟨j + 11, by omega, by omega, ?_, adj7_pre (by mem_ar)⟩
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
    · exact adj7_symm (adj7_pre (by mem_ar))
    · exact adj7_pre (by mem_ar)
    · exact adj7_pre (by mem_ar)
  by_cases h3 : p ≤ j + 2
  · obtain ⟨b, hb⟩ := bz_ex j (p - 3)
    refine ⟨j + 14 + (p - 3), by omega, by omega, ?_, adj_five_hub (by omega)⟩
    exact adj7_blk (t := p - 3) (by omega) hb (by mem_ar)
  · refine ⟨2 * j + 14, by omega, by omega, ?_, adj_kn_hub j⟩
    rcases (by omega : p = j + 3 ∨ p = j + 4) with rfl | rfl
    · exact adj_j3_kn j
    · exact adj7_symm (adj_kn_j4 j)

/-- Every kernel face has a kernel neighbour that touches the hub. -/
theorem kernel_radius2 (j x : ℕ) (h1 : j + 11 ≤ x) (h2 : x < 2 * j + 19) :
    ∃ y, j + 11 ≤ y ∧ y < 2 * j + 19 ∧ Adj7 j x y ∧ Adj7 j y (j + 13) := by
  have hf2 : Adj7 j (j + 12) (j + 13) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact adj7_tailb (b := 12) (Or.inl ⟨rfl, rfl⟩) (by mem_ar)
    · exact adj7_blk (t := 0) h (Or.inl ⟨rfl, rfl⟩) (by mem_ar)
  by_cases hx1 : x = j + 11
  · subst hx1; exact ⟨j + 12, by omega, by omega, adj7_pre (by mem_ar), hf2⟩
  by_cases hx2 : x = j + 12
  · subst hx2
    exact ⟨j + 11, by omega, by omega, adj7_symm (adj7_pre (by mem_ar)), adj7_pre (by mem_ar)⟩
  by_cases hx3 : x = j + 13
  · subst hx3
    exact ⟨j + 11, by omega, by omega, adj7_symm (adj7_pre (by mem_ar)), adj7_pre (by mem_ar)⟩
  by_cases hx4 : x < 2 * j + 14
  · obtain ⟨b, hb⟩ := bz_ex j (x - (j + 14))
    have hbr : j + 12 ≤ b ∧ b < 2 * j + 19 := by unfold BZ at hb; omega
    exact ⟨b, by omega, hbr.2,
      adj7_symm (adj7_blk (t := x - (j + 14)) (by omega) hb (by mem_ar)),
      adj7_blk (t := x - (j + 14)) (by omega) hb (by mem_ar)⟩
  by_cases hx5 : x = 2 * j + 14
  · subst hx5
    obtain ⟨b, hb⟩ := bz_ex j j
    have hbr : j + 12 ≤ b ∧ b < 2 * j + 19 := by unfold BZ at hb; omega
    exact ⟨b, by omega, hbr.2, adj7_symm (adj7_tailb hb (by mem_ar)), adj7_tailb hb (by mem_ar)⟩
  rcases (by omega : x = 2 * j + 15 ∨ x = 2 * j + 16 ∨ x = 2 * j + 17 ∨ x = 2 * j + 18)
    with rfl | rfl | rfl | rfl
  · exact ⟨2 * j + 14, by omega, by omega, adj7_symm (adj_kn_g j), adj_kn_hub j⟩
  · exact ⟨2 * j + 15, by omega, by omega, adj7_symm (adj_g_v1 j), adj_g_hub j⟩
  · exact ⟨2 * j + 15, by omega, by omega, adj7_symm (adj_g_S j), adj_g_hub j⟩
  · exact ⟨2 * j + 17, by omega, by omega, adj_v4_S j, adj_S_hub j⟩

/-! ### Characterisations -/

/-- The neighbours of the hub. -/
theorem hub_nbr7 {j x : ℕ} (h : Adj7 j x (j + 13)) :
    x = 0 ∨ x = j + 9 ∨ x = j + 10 ∨ x = 2 * j + 17 ∨
      (j + 11 ≤ x ∧ x ≤ 2 * j + 15 ∧ x ≠ j + 13) := by
  fep_unfold at h
  rcases h with (h | ⟨t, ht, b, hb, h⟩ | ⟨b, hb, h⟩) | (h | ⟨t, ht, b, hb, h⟩ | ⟨b, hb, h⟩) <;> omega

/-- The neighbours of `v4`. -/
theorem v4_nbr7 {j x : ℕ} (h : Adj7 j x (2 * j + 18)) :
    x = 2 * j + 16 ∨ x = 2 * j + 17 ∨ x = j + 5 ∨ x = j + 6 ∨ x = j + 7 := by
  fep_unfold at h
  rcases h with (h | ⟨t, ht, b, hb, h⟩ | ⟨b, hb, h⟩) | (h | ⟨t, ht, b, hb, h⟩ | ⟨b, hb, h⟩) <;> omega

theorem no_loop7 {j x : ℕ} (h : Adj7 j x x) : False := by
  fep_unfold at h
  rcases h with (h | ⟨t, ht, b, hb, h⟩ | ⟨b, hb, h⟩) | (h | ⟨t, ht, b, hb, h⟩ | ⟨b, hb, h⟩) <;> omega

/-- No face touches `v4`, `S` and the hub. -/
theorem no_common_v4_S_hub {j x : ℕ} (h1 : Adj7 j x (2 * j + 18)) (h2 : Adj7 j x (2 * j + 17))
    (h3 : Adj7 j x (j + 13)) : False := by
  have a := v4_nbr7 h1
  have b := hub_nbr7 h3
  have hx : x = 2 * j + 17 := by omega
  subst hx
  exact no_loop7 h2

set_option maxHeartbeats 2000000 in
/-- The ring faces `p ≤ j + 4` next to a neighbour `c` of the hub. -/
theorem hub_nbr_feet {j c p : ℕ} (hc : Adj7 j c (j + 13)) (hp : Adj7 j c p) (hpr : p ≤ j + 4) :
    (c = 0 ∧ p = 1) ∨ (c = j + 10 ∧ p = 0) ∨ (c = j + 11 ∧ p ≤ 2) ∨
      (c = j + 12 ∧ (p = 2 ∨ p = 3)) ∨ (j + 14 ≤ c ∧ (p + j + 11 = c ∨ p + j + 10 = c)) := by
  have a := hub_nbr7 hc
  fep_unfold at hp
  rcases hp with (h | ⟨t, ht, b, hb, h⟩ | ⟨b, hb, h⟩) | (h | ⟨t, ht, b, hb, h⟩ | ⟨b, hb, h⟩) <;> omega

end FourColor
