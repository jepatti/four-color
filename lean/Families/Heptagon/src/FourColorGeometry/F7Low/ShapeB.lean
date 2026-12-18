import FourColorGeometry.F7Low.ShapeA

/-! # Heptagon shape, part B: adjacency facts round the hub `j + 13` and the heptagon `2j + 17` of `f7Prog j`

Every fact is for all `j`. The neighbour lemmas (`n0`..`nmid`) unfold the edge predicate `FEP7` and close each case
by `omega`, as `F7Nbr.hub_nbr7` does; the adjacency lemmas name the edge (`adj7_pre`, `adj7_blk`, `adj7_tail`). -/

namespace FourColor.F7ShapeN

open _root_.List Shape

/-! ### Neighbour sets (one `omega` per edge case) -/

macro "nbr7" h:ident : tactic =>
  `(tactic| (fep_unfold at $h:ident
             rcases $h:ident with (h | ⟨t, ht, b, hb, h⟩ | ⟨b, hb, h⟩) | (h | ⟨t, ht, b, hb, h⟩ | ⟨b, hb, h⟩) <;>
               omega))

theorem n0 {j y : ℕ} (h : Adj7 j 0 y) : y = 1 ∨ y = j + 10 ∨ y = j + 11 ∨ y = j + 13 := by nbr7 h
theorem n10 {j y : ℕ} (h : Adj7 j (j + 10) y) : y = 0 ∨ y = j + 9 ∨ y = j + 13 := by nbr7 h
theorem n9 {j y : ℕ} (h : Adj7 j (j + 9) y) : y = j + 8 ∨ y = j + 10 ∨ y = j + 13 ∨ y = 2 * j + 17 := by nbr7 h
theorem n8 {j y : ℕ} (h : Adj7 j (j + 8) y) : y = 2 * j + 17 ∨ y = j + 7 ∨ y = j + 9 := by nbr7 h
theorem n7 {j y : ℕ} (h : Adj7 j (j + 7) y) : y = 2 * j + 17 ∨ y = 2 * j + 18 ∨ y = j + 6 ∨ y = j + 8 := by
  nbr7 h
theorem nS {j y : ℕ} (h : Adj7 j (2 * j + 17) y) : y = 2 * j + 15 ∨ y = 2 * j + 16 ∨ y = 2 * j + 18 ∨
    y = j + 13 ∨ y = j + 7 ∨ y = j + 8 ∨ y = j + 9 := by nbr7 h
theorem ng {j y : ℕ} (h : Adj7 j (2 * j + 15) y) : y = 2 * j + 14 ∨ y = 2 * j + 16 ∨ y = 2 * j + 17 ∨
    y = j + 4 ∨ y = j + 13 := by nbr7 h
theorem nv1 {j y : ℕ} (h : Adj7 j (2 * j + 16) y) : y = 2 * j + 15 ∨ y = 2 * j + 17 ∨ y = 2 * j + 18 ∨
    y = j + 4 ∨ y = j + 5 := by nbr7 h
theorem nv4 {j y : ℕ} (h : Adj7 j (2 * j + 18) y) : y = 2 * j + 16 ∨ y = 2 * j + 17 ∨ y = j + 5 ∨
    y = j + 6 ∨ y = j + 7 := by nbr7 h
theorem nkn {j y : ℕ} (h : Adj7 j (2 * j + 14) y) : y = 2 * j + 15 ∨ y = j + 3 ∨ y = j + 4 ∨ y = j + 13 ∨
    (0 < j ∧ y + 1 = 2 * j + 14) ∨ (j = 0 ∧ y = 12) := by nbr7 h
theorem nf2 {j y : ℕ} (h : Adj7 j (j + 12) y) : y = 2 ∨ y = 3 ∨ y = j + 11 ∨ y = j + 13 ∨ y = j + 14 := by
  nbr7 h
theorem nf1 {j y : ℕ} (h : Adj7 j (j + 11) y) : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = j + 12 ∨ y = j + 13 := by nbr7 h
theorem nmid {j x y : ℕ} (h1 : j + 14 ≤ x) (h2 : x ≤ 2 * j + 13) (h : Adj7 j x y) :
    y = x + 1 ∨ y + 1 = x ∨ y + j + 11 = x ∨ y + j + 10 = x ∨ y = j + 13 ∨ (x = j + 14 ∧ y = j + 12) := by
  nbr7 h

/-! ### Edges named -/

theorem e_hub_f2 (j : ℕ) : Adj7 j (j + 12) (j + 13) := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · exact adj7_tailb (b := 12) (Or.inl ⟨rfl, rfl⟩) (by mem_ar)
  · exact adj7_blk (t := 0) h (Or.inl ⟨rfl, rfl⟩) (by mem_ar)

/-- Consecutive faces of the run `2j + 14, 2j + 13, …, j + 14, j + 12` touch. -/
theorem e_run {j u v : ℕ} (hu1 : j + 14 ≤ u) (hu2 : u ≤ 2 * j + 14)
    (h : (u = j + 14 ∧ v = j + 12) ∨ (j + 15 ≤ u ∧ v + 1 = u)) : Adj7 j u v := by
  by_cases hk : u = 2 * j + 14
  · subst hk
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain rfl : v = 12 := by omega
      exact adj7_symm (adj7_tailb (b := 12) (Or.inl ⟨rfl, rfl⟩) (by mem_ar))
    · obtain rfl : v = 2 * j + 13 := by omega
      exact adj7_symm (adj7_tailb (b := 2 * j + 13) (Or.inr ⟨hj, by omega⟩) (by mem_ar))
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
  · exact adj7_symm (adj7_blk (t := 0) (b := j + 12) (by omega) (Or.inl ⟨rfl, rfl⟩) (by mem_ar))
  · obtain ⟨t, rfl⟩ : ∃ t, u = j + 14 + t := ⟨u - (j + 14), by omega⟩
    obtain rfl : v = j + 13 + t := by omega
    exact adj7_symm (adj7_blk (t := t) (b := j + 13 + t) (by omega) (Or.inr ⟨by omega, by omega⟩) (by mem_ar))

/-! ### The hub `j + 13`: its neighbours going round -/

/-- The `i`-th neighbour of the hub going round: `0, j+10, j+9, 2j+17, 2j+15, 2j+14, 2j+13, …, j+14, j+12, j+11`. -/
def nbh (j i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then j + 10 else if i = 2 then j + 9 else if i = 3 then 2 * j + 17 else
  if i = 4 then 2 * j + 15 else if i ≤ j + 5 then 2 * j + 19 - i else if i = j + 6 then j + 12 else j + 11

theorem nbh_spec (j i : ℕ) (hi : i < j + 8) :
    (i = 0 ∧ nbh j i = 0) ∨ (i = 1 ∧ nbh j i = j + 10) ∨ (i = 2 ∧ nbh j i = j + 9) ∨
    (i = 3 ∧ nbh j i = 2 * j + 17) ∨ (i = 4 ∧ nbh j i = 2 * j + 15) ∨ (i = 5 ∧ nbh j i = 2 * j + 14) ∨
    (6 ≤ i ∧ i ≤ j + 5 ∧ nbh j i + i = 2 * j + 19) ∨ (i = j + 6 ∧ nbh j i = j + 12) ∨
    (i = j + 7 ∧ nbh j i = j + 11) := by
  unfold nbh; split_ifs <;> omega

def hubL (j : ℕ) : List ℕ := (range (j + 8)).map (nbh j)

theorem cyc_of_h (j i k : ℕ) (hi : i < j + 8) (hk : k < j + 8) (ha : Adj7 j (nbh j i) (nbh j k)) :
    CycNbr (j + 8) i k := by
  unfold CycNbr
  generalize hx : nbh j i = x at ha
  generalize hy : nbh j k = y at ha
  have h1 := nbh_spec j i hi; have h2 := nbh_spec j k hk
  rw [hx] at h1; rw [hy] at h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h6, h7, hx'⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := n0 ha; omega
  · have := n10 ha; omega
  · have := n9 ha; omega
  · have := nS ha; omega
  · have := ng ha; omega
  · have := nkn ha; omega
  · have := nmid (by omega) (by omega) ha; omega
  · have := nf2 ha; omega
  · have := nf1 ha; omega

theorem next_h (j i : ℕ) (hi : i < j + 8) : Adj7 j (nbh j i) (nbh j ((i + 1) % (j + 8))) := by
  have hmod : (i + 1) % (j + 8) = if i = j + 7 then 0 else i + 1 := by
    split_ifs with h
    · subst h; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  by_cases hl : i = j + 7
  · subst hl; rw [if_pos rfl]
    rw [show nbh j (j + 7) = j + 11 by have := nbh_spec j (j + 7) (by omega); omega, show nbh j 0 = 0 by rfl]
    exact adj7_pre (by mem_ar)
  simp only [hl, ite_false]
  have h2 := nbh_spec j (i + 1) (by omega)
  rcases nbh_spec j i hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h6, h7, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [h, show nbh j (0 + 1) = j + 10 by omega]; exact adj7_tail fun b => by mem_ar
  · rw [h, show nbh j (1 + 1) = j + 9 by omega]; exact adj7_tail fun b => by mem_ar
  · rw [h, show nbh j (2 + 1) = 2 * j + 17 by omega]; exact adj7_symm (adj_S_j9 j)
  · rw [h, show nbh j (3 + 1) = 2 * j + 15 by omega]; exact adj7_symm (adj_g_S j)
  · rw [h, show nbh j (4 + 1) = 2 * j + 14 by omega]; exact adj7_symm (adj_kn_g j)
  · exact e_run (by omega) (by omega) (by omega)
  · exact e_run (by omega) (by omega) (by omega)
  · rw [h, show nbh j (j + 6 + 1) = j + 11 by omega]
    exact adj7_symm (adj7_pre (by mem_ar))
  · omega

theorem hub_adj (j i : ℕ) (hi : i < j + 8) : Adj7 j (j + 13) (nbh j i) := by
  rcases nbh_spec j i hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]; exact adj7_symm (adj7_tail fun b => by mem_ar)
  · rw [h]; exact adj_hub_j10 j
  · rw [h]; exact adj7_tail fun b => by mem_ar
  · rw [h]; exact adj7_symm (adj_S_hub j)
  · rw [h]; exact adj7_symm (adj_g_hub j)
  · rw [h]; exact adj7_symm (adj_kn_hub j)
  · obtain ⟨t, ht⟩ : ∃ t, nbh j i = j + 14 + t := ⟨nbh j i - (j + 14), by omega⟩
    rw [ht]; exact adj7_symm (adj_five_hub (by omega))
  · rw [h]; exact adj7_symm (e_hub_f2 j)
  · rw [h]; exact adj7_symm (adj7_pre (by mem_ar))

/-! ### The heptagon `2j + 17`: its neighbours going round -/

/-- The `i`-th neighbour of the heptagon going round: `j+7, j+8, j+9, j+13 (hub), 2j+15, 2j+16, 2j+18`. -/
def nbs (j i : ℕ) : ℕ :=
  if i = 0 then j + 7 else if i = 1 then j + 8 else if i = 2 then j + 9 else if i = 3 then j + 13 else
  if i = 4 then 2 * j + 15 else if i = 5 then 2 * j + 16 else 2 * j + 18

theorem nbs_spec (j i : ℕ) (hi : i < 7) :
    (i = 0 ∧ nbs j i = j + 7) ∨ (i = 1 ∧ nbs j i = j + 8) ∨ (i = 2 ∧ nbs j i = j + 9) ∨
    (i = 3 ∧ nbs j i = j + 13) ∨ (i = 4 ∧ nbs j i = 2 * j + 15) ∨ (i = 5 ∧ nbs j i = 2 * j + 16) ∨
    (i = 6 ∧ nbs j i = 2 * j + 18) := by
  unfold nbs; split_ifs <;> omega

def hepL (j : ℕ) : List ℕ := (range 7).map (nbs j)

/-- The hub `j + 13` touches exactly the listed faces (from `hub_nbr7`), as a set: used for the heptagon too. -/
theorem nH {j y : ℕ} (h : Adj7 j (j + 13) y) : y = 0 ∨ y = j + 9 ∨ y = j + 10 ∨ y = 2 * j + 17 ∨
    (j + 11 ≤ y ∧ y ≤ 2 * j + 15 ∧ y ≠ j + 13) := hub_nbr7 (adj7_symm h)

theorem cyc_of_s (j i k : ℕ) (hi : i < 7) (hk : k < 7) (ha : Adj7 j (nbs j i) (nbs j k)) : CycNbr 7 i k := by
  unfold CycNbr
  generalize hx : nbs j i = x at ha
  generalize hy : nbs j k = y at ha
  have h1 := nbs_spec j i hi; have h2 := nbs_spec j k hk
  rw [hx] at h1; rw [hy] at h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := n7 ha; omega
  · have := n8 ha; omega
  · have := n9 ha; omega
  · have := nH ha; omega
  · have := ng ha; omega
  · have := nv1 ha; omega
  · have := nv4 ha; omega

theorem next_s (j i : ℕ) (hi : i < 7) : Adj7 j (nbs j i) (nbs j ((i + 1) % 7)) := by
  interval_cases i
  · show Adj7 j (j + 7) (j + 8); exact adj7_tail fun b => by mem_ar
  · show Adj7 j (j + 8) (j + 9); exact adj7_tail fun b => by mem_ar
  · show Adj7 j (j + 9) (j + 13); exact adj7_symm (adj7_tail fun b => by mem_ar)
  · show Adj7 j (j + 13) (2 * j + 15); exact adj7_symm (adj_g_hub j)
  · show Adj7 j (2 * j + 15) (2 * j + 16); exact adj_g_v1 j
  · show Adj7 j (2 * j + 16) (2 * j + 18); exact adj7_tail fun b => by mem_ar
  · show Adj7 j (2 * j + 18) (j + 7); exact adj7_tail fun b => by mem_ar

theorem hep_adj (j i : ℕ) (hi : i < 7) : Adj7 j (2 * j + 17) (nbs j i) := by
  interval_cases i
  · exact adj7_symm (adj_j7_S j)
  · exact adj7_symm (adj_j8_S j)
  · exact adj_S_j9 j
  · exact adj_S_hub j
  · exact adj7_symm (adj_g_S j)
  · show Adj7 j (2 * j + 17) (2 * j + 16); exact adj7_symm (adj7_tail fun b => by mem_ar)
  · exact adj7_symm (adj_v4_S j)

end FourColor.F7ShapeN
