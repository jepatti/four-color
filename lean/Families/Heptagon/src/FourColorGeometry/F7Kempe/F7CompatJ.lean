import FourColorGeometry.F7Kempe.F7Compat

/-! # Even hub degree: contract colorings of F7 give JE-compatible ring words

Even hub degree `n = 2V + 8`, `j = 2V`.  The JE reducer as a contract of `f7Prog j` (`f7CJ j`):
the x-tree `t₀–v1, v1–S, S–t₂, S–t₄` and the b-tree `H–f₁`, `H–f_(3+2m)`, `f_(3+2m)–p_(3+2m)` (`m < V`),
`H–g, g–q` (`q = p_(j+4)`): the list `f7TJ`.  Ring words: `a b (y b)^V c d b x t₁ x t₃ x t₅` (`CompatJ`),
the even search's universe U9. -/

namespace FourColor

open _root_.List Hypermap

/-- JE-compatible ring words: `a b (y b)^V c d b x t₁ x t₃ x t₅`, proper around the ring, chord `t₅ – b`. -/
def CompatJ (w : List Color) : Prop :=
  ∃ (a b c d x t1 t3 t5 : Color) (ys : List Color),
    w = a :: b :: (ys.flatMap fun y => [y, b]) ++ [c, d, b, x, t1, x, t3, x, t5] ∧
    a ≠ b ∧ (∀ y ∈ ys, y ≠ b) ∧ c ≠ b ∧ d ≠ c ∧ d ≠ b ∧ x ≠ b ∧ t1 ≠ x ∧ t3 ≠ x ∧ t5 ≠ x ∧
    t5 ≠ a ∧ t5 ≠ b

/-- The tree edges of the JE reducer, by position (`j = 2V`). -/
def f7TJ (j V : ℕ) : List (ℕ × ℕ) :=
  [(j + 5, 2 * j + 16), (2 * j + 16, 2 * j + 17), (2 * j + 17, j + 7), (2 * j + 17, j + 9),
   (j + 13, 2 * j + 15), (2 * j + 15, j + 4), (j + 13, j + 11), (j + 11, 1)] ++
  (range V).map (fun m => (j + 13, j + 14 + 2 * m)) ++
  (range V).map (fun m => (j + 14 + 2 * m, 2 * m + 3))

structure F7BandsJ (j V : ℕ) (mask : List Bool) : Prop where
  cover : ∀ e ∈ f7TJ j V, ∃ i < ctrmsize (f7Prog j), mask.getD i false = true ∧
    ∀ p, p < 2 * j + 19 → (bandL (f7Prog j) i).getD p false = true → p = e.1 ∨ p = e.2
  sub : ∀ i < ctrmsize (f7Prog j), mask.getD i false = true →
    ∃ e ∈ f7TJ j V, ∀ p, p < 2 * j + 19 → (bandL (f7Prog j) i).getD p false = true → p = e.1 ∨ p = e.2

theorem f7TJ_inner {j V : ℕ} : ∀ e ∈ f7TJ j V, j + 11 ≤ e.1 ∨ j + 11 ≤ e.2 := by
  intro e he
  simp only [f7TJ, mem_append, mem_cons, not_mem_nil, or_false, mem_map, mem_range] at he
  rcases he with ((h|h|h|h|h|h|h|h) | ⟨x, hx, rfl⟩) | ⟨m, hm, rfl⟩ <;> (try subst h) <;> (try simp) <;> omega

theorem f7TJ_hub {j V : ℕ} :
    ∀ e ∈ f7TJ j V, (e.1 = j + 13 → j + 11 ≤ e.2) ∧ (e.2 = j + 13 → j + 11 ≤ e.1) := by
  intro e he
  simp only [f7TJ, mem_append, mem_cons, not_mem_nil, or_false, mem_map, mem_range] at he
  rcases he with ((h|h|h|h|h|h|h|h) | ⟨x, hx, rfl⟩) | ⟨m, hm, rfl⟩ <;> (try subst h) <;> (try simp) <;> omega

/-! ### The compatibility link -/

/-- **Every contract coloring of F7 (odd hub degree `2U + 9`, contract satisfying `F7Bands`)
gives a reducer-compatible ring word (`Compat`) along `cpring`.** -/
theorem f7_cc_compatJ {j V : ℕ} (hj : j = 2 * V) {mask : List Bool} (HB : F7BandsJ j V mask)
    {c : (cpmap (f7Prog j)).Dart → Color}
    (hc : (cpmap (f7Prog j)).map.CcColoring (listMask mask (ctrenum (f7Prog j))) c) :
    CompatJ ((cpmap (f7Prog j)).cpring.map c) ∧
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
  have hA : ∀ e ∈ f7TJ j V, g e.1 = g e.2 := by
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
      g k = g p → ∃ e ∈ f7TJ j V, (e.1 = k ∧ e.2 = p) ∨ (e.1 = p ∧ e.2 = k) := by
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
    have := f7TJ_inner e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hwrap : g 0 ≠ g (j + 10) := by
    intro heq
    obtain ⟨e, he, h⟩ := hB 0 (j + 10) (by omega) (by omega) (by omega) (Or.inl (f7E_wrap j)) heq
    have := f7TJ_inner e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hhub : g (j + 10) ≠ g (j + 13) := by
    intro heq
    obtain ⟨e, he, h⟩ := hB (j + 10) (j + 13) (by omega) (by omega) (by omega) (Or.inr (f7E_t5 j)) heq
    have := f7TJ_hub e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := this.2 h2; omega
    · have := this.1 h1; omega
  have mT : ∀ e, e ∈ f7TJ j V → g e.1 = g e.2 := hA
  have hb1 : g 1 = g (j + 13) := by
    rw [← mT (j + 11, 1) (by simp [f7TJ])]; exact (mT (j + 13, j + 11) (by simp [f7TJ])).symm
  have hodd : ∀ m, m < V → g (2 * m + 3) = g (j + 13) := by
    intro m hm
    rw [← mT (j + 14 + 2 * m, 2 * m + 3)
      (mem_append_right _ (mem_map.mpr ⟨m, mem_range.mpr (by omega), rfl⟩))]
    exact (mT (j + 13, j + 14 + 2 * m) (mem_append_left _ (mem_append_right _
      (mem_map.mpr ⟨m, mem_range.mpr (by omega), rfl⟩)))).symm
  have hq : g (j + 4) = g (j + 13) := by
    rw [← mT (2 * j + 15, j + 4) (by simp [f7TJ])]; exact (mT (j + 13, 2 * j + 15) (by simp [f7TJ])).symm
  have hx0 : g (j + 5) = g (2 * j + 16) := mT (j + 5, 2 * j + 16) (by simp [f7TJ])
  have hvs : g (2 * j + 16) = g (2 * j + 17) := mT (2 * j + 16, 2 * j + 17) (by simp [f7TJ])
  have hx2 : g (j + 7) = g (2 * j + 16) := by
    rw [hvs]; exact (mT (2 * j + 17, j + 7) (by simp [f7TJ])).symm
  have hx4 : g (j + 9) = g (2 * j + 16) := by
    rw [hvs]; exact (mT (2 * j + 17, j + 9) (by simp [f7TJ])).symm
  -- b on every odd ring position up to j + 1
  have hbo : ∀ m < V, g (2 + 2 * m + 1) = g (j + 13) := by
    intro m hm
    rw [show 2 + 2 * m + 1 = 2 * m + 3 by omega]; exact hodd m hm
  have hj1 : g (j + 1) = g (j + 13) := by
    rcases Nat.eq_zero_or_pos V with h0 | h0
    · rw [show j + 1 = 1 by omega]; exact hb1
    · rw [show j + 1 = 2 * (V - 1) + 3 by omega]; exact hodd _ (by omega)
  -- the ring word
  have hR : (cpmap (f7Prog j)).cpring.length = j + 11 := by rw [size_ring_cpmap, cprsize_f7M]
  have hmap : (cpmap (f7Prog j)).cpring.map c = (range (j + 11)).map g := by
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    have hi : i < ((cpmap (f7Prog j)).cpring ++ cpker (f7Prog j)).length := by
      rw [hLl]; simp at h2; omega
    rw [← hg i hi, getElem_append_left]
  have hsplit : range (j + 11) = 0 :: 1 :: (range' 2 (2 * V) ++
      [j + 2, j + 3, j + 4, j + 5, j + 6, j + 7, j + 8, j + 9, j + 10]) := by
    have e1 : range' 2 (2 * V) ++ range' (2 + 2 * V) 9 = range' 2 (2 * V + 9) :=
      range'_append_1
    have e2 : range' (2 + 2 * V) 9 = [j + 2, j + 3, j + 4, j + 5, j + 6, j + 7, j + 8, j + 9, j + 10] := by
      simp only [range'_succ, range'_zero, cons.injEq, and_true]; omega
    rw [← e2, e1, range_eq_range', show j + 11 = (2 * V + 9) + 1 + 1 by omega, range'_succ, range'_succ]
  have hw : (cpmap (f7Prog j)).cpring.map c = g 0 :: g (j + 13) ::
      (((range V).map (fun m => g (2 + 2 * m))).flatMap fun y => [y, g (j + 13)]) ++
      [g (j + 2), g (j + 3), g (j + 13), g (2 * j + 16), g (j + 6), g (2 * j + 16), g (j + 8),
        g (2 * j + 16), g (j + 10)] := by
    rw [hmap, hsplit, map_cons, map_cons, map_append, map_range'_alt g (g (j + 13)) V 2 hbo, hb1]
    simp only [map_cons, map_nil, hq, hx0, hx2, hx4]; rfl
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
  refine ⟨g 0, g (j + 13), g (j + 2), g (j + 3), g (2 * j + 16), g (j + 6), g (j + 8), g (j + 10),
    (range V).map (fun m => g (2 + 2 * m)), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hb1]; exact hring 0 (by omega)
  · intro y hy
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hy
    rw [mem_range] at hm
    rw [← hbo m hm]; exact hring _ (by omega)
  · rw [← hj1]; exact Ne.symm (hring (j + 1) (by omega))
  · exact Ne.symm (hring (j + 2) (by omega))
  · rw [← hq]; exact hring (j + 3) (by omega)
  · rw [← hx0, ← hq]; exact Ne.symm (hring (j + 4) (by omega))
  · rw [← hx0]; exact Ne.symm (hring (j + 5) (by omega))
  · rw [← hx2]; exact Ne.symm (hring (j + 7) (by omega))
  · rw [← hx4]; exact Ne.symm (hring (j + 9) (by omega))
  · exact Ne.symm hwrap
  · exact hhub

end FourColor

