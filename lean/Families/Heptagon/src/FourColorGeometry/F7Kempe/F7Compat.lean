import FourColorGeometry.F7Kempe.F7Color
import F7Link.Compat

/-! # Contract colorings of F7 give reducer-compatible ring words

Odd hub degree `n = 2U + 9`, `j = 2U + 1`.  Reducer C as a contract of `f7Prog j` (positions as in
`F7Color`): the x-tree `t₀–v1, v1–S, S–t₂, S–t₄` and the b-tree `H–f₁`, `H–f_i` and `f_i–p_i` (`i` odd),
`H–g, g–q`: the list `f7T`.  `F7Bands` states what the contract mask must satisfy (each tree edge is a
selected contract edge and each selected contract edge's band is a tree edge); it is a statement about
`bandL (f7Prog j)` only, to be discharged from the contract enumeration. -/

namespace FourColor

open _root_.List Hypermap

/-- The tree edges of reducer C, by position (`j = 2U + 1`). -/
def f7T (j U : ℕ) : List (ℕ × ℕ) :=
  [(j + 5, 2 * j + 16), (2 * j + 16, 2 * j + 17), (2 * j + 17, j + 7), (2 * j + 17, j + 9),
   (j + 13, 2 * j + 15), (2 * j + 15, j + 4), (j + 13, j + 11), (j + 11, 1)] ++
  (range (U + 1)).map (fun m => (j + 13, j + 14 + 2 * m)) ++
  (range (U + 1)).map (fun m => (j + 14 + 2 * m, 2 * m + 3))

/-- **What the contract mask must satisfy**: the selected contract edges are exactly the tree
edges, band by band. -/
structure F7Bands (j U : ℕ) (mask : List Bool) : Prop where
  cover : ∀ e ∈ f7T j U, ∃ i < ctrmsize (f7Prog j), mask.getD i false = true ∧
    ∀ p, p < 2 * j + 19 → (bandL (f7Prog j) i).getD p false = true → p = e.1 ∨ p = e.2
  sub : ∀ i < ctrmsize (f7Prog j), mask.getD i false = true →
    ∃ e ∈ f7T j U, ∀ p, p < 2 * j + 19 → (bandL (f7Prog j) i).getD p false = true → p = e.1 ∨ p = e.2

theorem f7T_inner {j U : ℕ} (hj : j = 2 * U + 1) : ∀ e ∈ f7T j U, j + 11 ≤ e.1 ∨ j + 11 ≤ e.2 := by
  intro e he
  simp only [f7T, mem_append, mem_cons, not_mem_nil, or_false, mem_map, mem_range', mem_range] at he
  rcases he with ((h|h|h|h|h|h|h|h|h) | ⟨x, hx, rfl⟩) | ⟨m, hm, rfl⟩ <;> (try subst h) <;> (try simp) <;> omega

theorem f7T_hub {j U : ℕ} (hj : j = 2 * U + 1) :
    ∀ e ∈ f7T j U, (e.1 = j + 13 → j + 11 ≤ e.2) ∧ (e.2 = j + 13 → j + 11 ≤ e.1) := by
  intro e he
  simp only [f7T, mem_append, mem_cons, not_mem_nil, or_false, mem_map, mem_range', mem_range] at he
  rcases he with ((h|h|h|h|h|h|h|h|h) | ⟨x, hx, rfl⟩) | ⟨m, hm, rfl⟩ <;> (try subst h) <;> (try simp) <;> omega

/-! ### Some edges of `f7EM` -/

theorem blkE_ring (hh : ℕ) : ∀ i a c d t, t < i → (c + t, c + t + 1) ∈ blkE hh a c d i := by
  intro i
  induction i with
  | zero => intro a c d t ht; omega
  | succ i ih =>
    intro a c d t ht
    cases t with
    | zero => simp [blkE]
    | succ t =>
      have := ih d (c + 1) (d + 1) t (by omega)
      rw [show c + 1 + t = c + (t + 1) by omega] at this
      simp only [blkE, mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr this))))

theorem blkE_tail_sub (hh : ℕ) : ∀ i a c d, ∃ a', ∀ e ∈ blkE hh a' (c + i) (d + i) 0, e ∈ blkE hh a c d i := by
  intro i
  induction i with
  | zero => intro a c d; exact ⟨a, fun e he => he⟩
  | succ i ih =>
    intro a c d
    obtain ⟨a', ha'⟩ := ih d (c + 1) (d + 1)
    refine ⟨a', fun e he => ?_⟩
    rw [show c + (i + 1) = c + 1 + i by omega, show d + (i + 1) = d + 1 + i by omega] at he
    simp only [blkE, mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ha' e he)))))

theorem f7E_tail (j : ℕ) : ∃ a', ∀ e ∈ blkE (j + 13) a' (3 + j) (j + 14 + j) 0, e ∈ f7EM j := by
  obtain ⟨a', h⟩ := blkE_tail_sub (j + 13) j (j + 12) 3 (j + 14)
  exact ⟨a', fun e he => mem_append_right _ (h e he)⟩

theorem f7E_ring (j i : ℕ) (hi : i + 1 < j + 11) : (i, i + 1) ∈ f7EM j ∨ (i + 1, i) ∈ f7EM j := by
  obtain ⟨a', ht⟩ := f7E_tail j
  have hb := blkE_ring (j + 13) j (j + 12) 3 (j + 14)
  by_cases h3 : i < 3
  · interval_cases i <;> simp [f7EM, f7HeadE]
  by_cases hm : i < 3 + j
  · left; apply mem_append_right
    have := hb (i - 3) (by omega)
    rwa [show 3 + (i - 3) = i by omega] at this
  · obtain ⟨m, rfl⟩ : ∃ m, i = 3 + j + m := ⟨i - (3 + j), by omega⟩
    have hm6 : m ≤ 6 := by omega
    interval_cases m
    · exact Or.inl (ht _ (by simp [blkE]))
    · exact Or.inl (ht _ (by simp [blkE]))
    · exact Or.inl (ht _ (by simp [blkE]))
    · exact Or.inl (ht _ (by simp [blkE]))
    · exact Or.inl (ht _ (by simp [blkE]))
    · exact Or.inl (ht _ (by simp [blkE]))
    · exact Or.inr (ht _ (by rw [show 3 + j + 6 + 1 = 3 + j + 7 by omega]; simp [blkE]))

theorem f7E_wrap (j : ℕ) : (0, j + 10) ∈ f7EM j := by
  obtain ⟨a', ht⟩ := f7E_tail j
  have := ht (0, 3 + j + 7) (by simp [blkE])
  rwa [show 3 + j + 7 = j + 10 by omega] at this

theorem f7E_t5 (j : ℕ) : (j + 13, j + 10) ∈ f7EM j := by
  obtain ⟨a', ht⟩ := f7E_tail j
  have := ht (j + 13, 3 + j + 7) (by simp [blkE])
  rwa [show 3 + j + 7 = j + 10 by omega] at this

theorem f7_rowbit_of_mem {j a b : ℕ} (hb : b < 2 * j + 19) (h : (a, b) ∈ f7EM j ∨ (b, a) ∈ f7EM j) :
    (adjRow (f7Prog j) a).getD b false = true := by
  rw [adjRow_f7M, getD_map_range, if_pos hb]
  simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases h with h | h
  · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩

/-! ### Alternating words -/

theorem map_range'_alt (g : ℕ → Color) (b : Color) : ∀ n s, (∀ m < n, g (s + 2 * m + 1) = b) →
    (range' s (2 * n)).map g = ((range n).map (fun m => g (s + 2 * m))).flatMap (fun y => [y, b]) := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, range'_succ, range'_succ, range_succ_eq_map]
    simp only [map_cons, flatMap_cons, map_map]
    have h0 := hs 0 (by omega)
    simp only [mul_zero, add_zero] at h0
    rw [h0, ih (s + 1 + 1) (fun m hm => by
      rw [show s + 1 + 1 + 2 * m + 1 = s + 2 * (m + 1) + 1 by omega]; exact hs (m + 1) (by omega))]
    simp only [cons_append, nil_append]
    congr 3
    apply map_congr_left; intro m _; simp only [Function.comp]; congr 1; omega

/-! ### The compatibility link -/

/-- **Every contract coloring of F7 (odd hub degree `2U + 9`, contract satisfying `F7Bands`)
gives a reducer-compatible ring word (`Compat`) along `cpring`.** -/
theorem f7_cc_compat {j U : ℕ} (hj : j = 2 * U + 1) {mask : List Bool} (HB : F7Bands j U mask)
    {c : (cpmap (f7Prog j)).Dart → Color}
    (hc : (cpmap (f7Prog j)).map.CcColoring (listMask mask (ctrenum (f7Prog j))) c) :
    Sym.F7Link.Compat ((cpmap (f7Prog j)).cpring.map c) ∧
      (0 : Color) ∉ trace ((cpmap (f7Prog j)).cpring.map c) := by
  classical
  have hcfg : ConfigProg (f7Prog j) := f7Prog_isConfig j
  have hN : cprsize (f7Prog j) + cpksize (f7Prog j) = 2 * j + 19 := by
    rw [cprsize_f7M, cpksize_f7M]; omega
  have hLl : ((cpmap (f7Prog j)).cpring ++ cpker (f7Prog j)).length = 2 * j + 19 := by
    rw [length_L hcfg, hN]
  let g : ℕ → Color := fun p => if h : p < 2 * j + 19 then
    c (((cpmap (f7Prog j)).cpring ++ cpker (f7Prog j))[p]'(by rw [hLl]; exact h)) else 0
  have hg : ∀ p (hp : p < ((cpmap (f7Prog j)).cpring ++ cpker (f7Prog j)).length),
      c ((cpmap (f7Prog j)).cpring ++ cpker (f7Prog j))[p] = g p := by
    intro p hp; simp only [g, dif_pos (show p < 2 * j + 19 by omega)]
  -- equal across tree edges
  have hA : ∀ e ∈ f7T j U, g e.1 = g e.2 := by
    intro e he
    obtain ⟨i, hi, hbit, hband⟩ := HB.cover e he
    obtain ⟨a, b, ha, hb, hab, ba, bb, hcab⟩ := ccColoring_band hcfg hc hi hbit
    rw [hg a ha, hg b hb] at hcab
    rcases hband a (by omega) ba with rfl | rfl <;> rcases hband b (by omega) bb with h | h
    · exact absurd (h ▸ rfl) hab
    · rw [← h]; exact hcab
    · rw [← h]; exact hcab.symm
    · exact absurd (h ▸ rfl) hab
  -- equal adjacent faces are tree-joined
  have hB : ∀ k p, k < 2 * j + 19 → p < 2 * j + 19 → k ≠ p → ((k, p) ∈ f7EM j ∨ (p, k) ∈ f7EM j) →
      g k = g p → ∃ e ∈ f7T j U, (e.1 = k ∧ e.2 = p) ∨ (e.1 = p ∧ e.2 = k) := by
    intro k p hk hp hkp hadj heq
    have hk' : k < cprsize (f7Prog j) + cpksize (f7Prog j) := by omega
    have hp' : p < cprsize (f7Prog j) + cpksize (f7Prog j) := by omega
    obtain ⟨i, hi, hbit, bk, bp⟩ := ccColoring_link hcfg hc hk' hp' (f7_rowbit_of_mem hp hadj)
      (by rw [hg k (by omega), hg p (by omega)]; exact heq)
    obtain ⟨e, he, hband⟩ := HB.sub i hi hbit
    refine ⟨e, he, ?_⟩
    rcases hband k hk bk with h1 | h1 <;> rcases hband p hp bp with h2 | h2
    · exact absurd (h1.trans h2.symm) hkp
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · exact absurd (h1.trans h2.symm) hkp
  have hring : ∀ i, i + 1 < j + 11 → g i ≠ g (i + 1) := by
    intro i hi heq
    obtain ⟨e, he, h⟩ := hB i (i + 1) (by omega) (by omega) (by omega) (f7E_ring j i hi) heq
    have := f7T_inner hj e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hwrap : g 0 ≠ g (j + 10) := by
    intro heq
    obtain ⟨e, he, h⟩ := hB 0 (j + 10) (by omega) (by omega) (by omega) (Or.inl (f7E_wrap j)) heq
    have := f7T_inner hj e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hhub : g (j + 10) ≠ g (j + 13) := by
    intro heq
    obtain ⟨e, he, h⟩ := hB (j + 10) (j + 13) (by omega) (by omega) (by omega) (Or.inr (f7E_t5 j)) heq
    have := f7T_hub hj e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := this.2 h2; omega
    · have := this.1 h1; omega
  have mT : ∀ e, e ∈ f7T j U → g e.1 = g e.2 := hA
  have hb1 : g 1 = g (j + 13) := by
    rw [← mT (j + 11, 1) (by simp [f7T])]; exact (mT (j + 13, j + 11) (by simp [f7T])).symm
  have hodd : ∀ m, m ≤ U → g (2 * m + 3) = g (j + 13) := by
    intro m hm
    rw [← mT (j + 14 + 2 * m, 2 * m + 3)
      (mem_append_right _ (mem_map.mpr ⟨m, mem_range.mpr (by omega), rfl⟩))]
    exact (mT (j + 13, j + 14 + 2 * m) (mem_append_left _ (mem_append_right _
      (mem_map.mpr ⟨m, mem_range.mpr (by omega), rfl⟩)))).symm
  have hq : g (j + 4) = g (j + 13) := by
    rw [← mT (2 * j + 15, j + 4) (by simp [f7T])]; exact (mT (j + 13, 2 * j + 15) (by simp [f7T])).symm
  have hx0 : g (j + 5) = g (2 * j + 16) := mT (j + 5, 2 * j + 16) (by simp [f7T])
  have hvs : g (2 * j + 16) = g (2 * j + 17) := mT (2 * j + 16, 2 * j + 17) (by simp [f7T])
  have hx2 : g (j + 7) = g (2 * j + 16) := by
    rw [hvs]; exact (mT (2 * j + 17, j + 7) (by simp [f7T])).symm
  have hx4 : g (j + 9) = g (2 * j + 16) := by
    rw [hvs]; exact (mT (2 * j + 17, j + 9) (by simp [f7T])).symm
  -- b on every odd ring position up to q
  have hbo : ∀ m < U + 2, g (2 + 2 * m + 1) = g (j + 13) := by
    intro m hm
    by_cases h : m ≤ U
    · rw [show 2 + 2 * m + 1 = 2 * m + 3 by omega]; exact hodd m h
    · rw [show 2 + 2 * m + 1 = j + 4 by omega]; exact hq
  -- the ring word
  have hR : (cpmap (f7Prog j)).cpring.length = j + 11 := by rw [size_ring_cpmap, cprsize_f7M]
  have hmap : (cpmap (f7Prog j)).cpring.map c = (range (j + 11)).map g := by
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    have hi : i < ((cpmap (f7Prog j)).cpring ++ cpker (f7Prog j)).length := by
      rw [hLl]; simp at h2; omega
    rw [← hg i hi, getElem_append_left]
  have hsplit : range (j + 11) = 0 :: 1 :: (range' 2 (2 * (U + 2)) ++
      [j + 5, j + 6, j + 7, j + 8, j + 9, j + 10]) := by
    have e1 : range' 2 (2 * (U + 2)) ++ range' (2 + 2 * (U + 2)) 6 = range' 2 (2 * (U + 2) + 6) :=
      range'_append_1
    have e2 : range' (2 + 2 * (U + 2)) 6 = [j + 5, j + 6, j + 7, j + 8, j + 9, j + 10] := by
      simp only [range'_succ, range'_zero, cons.injEq, and_true]; omega
    rw [← e2, e1, range_eq_range', show j + 11 = (2 * (U + 2) + 6) + 1 + 1 by omega, range'_succ, range'_succ]
  have hw : (cpmap (f7Prog j)).cpring.map c = g 0 :: g (j + 13) ::
      (((range (U + 2)).map (fun m => g (2 + 2 * m))).flatMap fun y => [y, g (j + 13)]) ++
      [g (2 * j + 16), g (j + 6), g (2 * j + 16), g (j + 8), g (2 * j + 16), g (j + 10)] := by
    rw [hmap, hsplit, map_cons, map_cons, map_append, map_range'_alt g (g (j + 13)) (U + 2) 2 hbo, hb1]
    simp only [map_cons, map_nil, hx0, hx2, hx4]; rfl
  have hzf : (0 : Color) ∉ trace ((cpmap (f7Prog j)).cpring.map c) := by
    let φ : ℕ → Color := fun i => if i < j + 11 then g i else g 0
    have hφ : (range (j + 11)).map φ = (range (j + 11)).map g := by
      apply map_congr_left; intro i hi; simp [φ, mem_range.mp hi]
    rw [hmap, ← hφ, trace_range φ (j + 11) (by omega) (by simp [φ])]
    simp only [mem_map, mem_range, not_exists, not_and]
    intro i hi h0
    have h0 := Color.add_eq_zero_iff.mp h0
    by_cases h : i + 1 < j + 11
    · simp only [φ, if_pos hi, if_pos h] at h0; exact hring i h h0
    · simp only [φ, if_pos hi, if_neg h] at h0
      obtain rfl : i = j + 10 := by omega
      exact hwrap h0.symm
  refine ⟨?_, hzf⟩
  rw [hw]
  refine ⟨g 0, g (j + 13), g (2 * j + 16), g (j + 6), g (j + 8), g (j + 10),
    (range (U + 2)).map (fun m => g (2 + 2 * m)), by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hb1]; exact hring 0 (by omega)
  · intro y hy
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hy
    rw [mem_range] at hm
    rw [← hbo m hm]; exact hring _ (by omega)
  · rw [← hx0, ← hq]; exact Ne.symm (hring (j + 4) (by omega))
  · rw [← hx0]; exact Ne.symm (hring (j + 5) (by omega))
  · rw [← hx2]; exact Ne.symm (hring (j + 7) (by omega))
  · rw [← hx4]; exact Ne.symm (hring (j + 9) (by omega))
  · exact Ne.symm hwrap
  · exact hhub

end FourColor

