import FourColorGeometry.H6.H6Bands
import FourColorGeometry.H6.H6Link

/-! # Contract colorings of H6 give contract-compatible frame words

Frame order = Lean ring order rotated by 10: rings `10 .. j + 10`, then `0, 1, .., 9`.
Contract `cfH6 j` (hub degree `j + 9`): the hub `H`-class holds the even run fives, the rings
`x ≡ j (mod 2)` in `11 .. j + 10` and ring 1; for even `j` (odd hub, contract O1) also `c1`, ring 10,
and the class `X = {q0, q1, q2, ring 4, 6, 8}`; for odd `j` (even hub, contract E2) also `c3`, `q0`,
rings 5 and 9, and the class `Y = {q3, ring 7}`.  Exact against brute force at hubs 9, 10, 11
(`compat_bf.py`, CHECKED). -/

namespace FourColor.Sym.H6Link
open FourColor Color

/-- Frame words of contract colorings, odd hub (`j` even). -/
def CompatO (w : List Color) : Prop :=
  ∃ (H z p0 p1 X p3 p5 p7 : Color) (ys : List Color),
    w = (ys.flatMap fun r => [H, r]) ++ [H, z, H, p0, p1, X, p3, X, p5, X, p7] ∧
    (∀ r ∈ ys, r ≠ H) ∧ z ≠ H ∧ p0 ≠ H ∧ p1 ≠ H ∧ p1 ≠ X ∧ p0 ≠ p1 ∧ X ≠ H ∧ p3 ≠ X ∧ p5 ≠ X ∧
    p7 ≠ H ∧ p7 ≠ X

/-- Frame words of contract colorings, even hub (`j` odd). -/
def CompatE (w : List Color) : Prop :=
  ∃ (H z p0 p1 p2 p4 Y p6 : Color) (ys : List Color), ys ≠ [] ∧
    w = (ys.flatMap fun r => [r, H]) ++ [z, H, p0, p1, p2, H, p4, Y, p6, H] ∧
    (∀ r ∈ ys, r ≠ H) ∧ z ≠ H ∧ p0 ≠ H ∧ p1 ≠ H ∧ p2 ≠ H ∧ p0 ≠ p1 ∧ p1 ≠ p2 ∧ p4 ≠ H ∧ Y ≠ H ∧
    p4 ≠ Y ∧ p6 ≠ Y ∧ p6 ≠ H

end FourColor.Sym.H6Link

namespace FourColor

open _root_.List Hypermap

theorem map_range'_alt6 (g : ℕ → Color) (b : Color) : ∀ n s, (∀ m < n, g (s + 2 * m + 1) = b) →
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

theorem map_range'_alt6' (g : ℕ → Color) (b : Color) (n s : ℕ) (hs : ∀ m ≤ n, g (s + 2 * m) = b) :
    (range' s (2 * n + 1)).map g =
      ((range n).map (fun m => g (s + 1 + 2 * m))).flatMap (fun y => [b, y]) ++ [b] := by
  induction n generalizing s with
  | zero => simpa using hs 0 le_rfl
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, range'_succ, range'_succ, range_succ_eq_map]
    simp only [map_cons, flatMap_cons, map_map]
    have h0 := hs 0 (by omega)
    simp only [mul_zero, add_zero] at h0
    rw [h0, ih (s + 1 + 1) (fun m hm => by
      rw [show s + 1 + 1 + 2 * m = s + 2 * (m + 1) by omega]; exact hs (m + 1) (by omega))]
    simp only [cons_append, nil_append, mul_zero, add_zero]
    rw [show (fun m => g (s + 1 + 2 * m)) ∘ Nat.succ = fun m => g (s + 1 + 1 + 1 + 2 * m) from
      funext fun m => by simp only [Function.comp]; congr 1; omega]

theorem h6_ring_adj (j i : ℕ) (hi : i + 1 < j + 11) : Adj6 j i (i + 1) := by
  by_cases h : i < 10
  · interval_cases i <;> adj
  · apply adj6_lin.mpr; right
    unfold FEL6; right; left; omega

theorem h6_wrap_adj (j : ℕ) : Adj6 j 0 (j + 10) := by adj

theorem h6_rowbit {j k p : ℕ} (hp : p < 2 * j + 20) (h : Adj6 j p k) :
    (adjRow (h6Prog (j + 2)) k).getD p false = true := by
  rw [adjRow_h6, getD_map_range, if_pos hp]; simpa [Adj6] using h

theorem h6_rot10 (j : ℕ) (g : ℕ → Color) :
    ((range (j + 11)).map g).rotate 10 = (range' 10 (j + 1)).map g ++ (range 10).map g := by
  have : range (j + 11) = range 10 ++ range' 10 (j + 1) := by
    rw [show j + 11 = 10 + (j + 1) by omega, range_add]; simp [range'_eq_map_range, add_comm]
  rw [this, map_append]
  have h := rotate_append_length_eq ((range 10).map g) ((range' 10 (j + 1)).map g)
  rwa [length_map, length_range] at h

/-- **Contract colorings of H6 give contract-compatible frame words**, every hub degree `j + 9`. -/
theorem h6_cc_compat (j : ℕ) {c : (cpmap (h6Prog (j + 2))).Dart → Color}
    (hc : (cpmap (h6Prog (j + 2))).map.CcColoring
      (listMask (cfcontractMask (cfH6 j)) (ctrenum (h6Prog (j + 2)))) c) :
    (j % 2 = 0 → Sym.H6Link.CompatO (((cpmap (h6Prog (j + 2))).cpring.map c).rotate 10)) ∧
    (j % 2 = 1 → Sym.H6Link.CompatE (((cpmap (h6Prog (j + 2))).cpring.map c).rotate 10)) ∧
    (0 : Color) ∉ trace ((cpmap (h6Prog (j + 2))).cpring.map c) := by
  classical
  have hcfg : ConfigProg (h6Prog (j + 2)) := h6Prog_isConfig (j + 2)
  have hN : cprsize (h6Prog (j + 2)) + cpksize (h6Prog (j + 2)) = 2 * j + 20 := by
    rw [cprsize_h6, cpksize_h6]; omega
  have hLl : ((cpmap (h6Prog (j + 2))).cpring ++ cpker (h6Prog (j + 2))).length = 2 * j + 20 := by
    rw [length_L hcfg, hN]
  have hms : ctrmsize (h6Prog (j + 2)) = 4 * j + 35 := ctrmsize_h6 j
  let g : ℕ → Color := fun p => if h : p < 2 * j + 20 then
    c (((cpmap (h6Prog (j + 2))).cpring ++ cpker (h6Prog (j + 2)))[p]'(by rw [hLl]; exact h)) else 0
  have hg : ∀ p (hp : p < ((cpmap (h6Prog (j + 2))).cpring ++ cpker (h6Prog (j + 2))).length),
      c ((cpmap (h6Prog (j + 2))).cpring ++ cpker (h6Prog (j + 2)))[p] = g p := by
    intro p hp; simp only [g, dif_pos (show p < 2 * j + 20 by omega)]
  -- equal across contract pairs
  have hEq : ∀ x y, Sp6 j x y → g x = g y := by
    intro x y hxy
    obtain ⟨i, hi, hie⟩ := h6_sp_idx j hxy
    have hbit := (mask_h6CC j i).mpr hi
    have hlt := h6CC_lt hi
    obtain ⟨a, b, ha, hb, hab, ba, bb, hcab⟩ := ccColoring_band hcfg hc (by rw [hms]; exact hlt) hbit
    rw [hg a ha, hg b hb] at hcab
    rw [hLl] at ha hb
    rw [bandL_h6 j hlt ha] at ba; rw [bandL_h6 j hlt hb] at bb
    rcases hie with h | h <;> rw [h] at ba bb <;> simp only at ba bb <;>
      rcases ba with rfl | rfl <;> rcases bb with rfl | rfl <;>
      first | exact absurd rfl hab | exact hcab | exact hcab.symm
  -- equal adjacent faces are contract pairs
  have hne : ∀ k p, k < 2 * j + 20 → p < 2 * j + 20 → k ≠ p → Adj6 j p k → ¬ SpS6 j k p → g k ≠ g p := by
    intro k p hk hp hkp hadj hns heq
    obtain ⟨i, hi, hbit, bk, bp⟩ := ccColoring_link hcfg hc (by rw [hN]; exact hk) (by rw [hN]; exact hp)
      (h6_rowbit hp hadj) (by rw [hg k (by omega), hg p (by omega)]; exact heq)
    have hiC := (mask_h6CC j i).mp hbit
    have hlt := h6CC_lt hiC
    rw [bandL_h6 j hlt hk] at bk; rw [bandL_h6 j hlt hp] at bp
    have hsp := sp_of_h6CC hiC
    apply hns
    rcases bk with h1 | h1 <;> rcases bp with h2 | h2
    · exact absurd (h1.trans h2.symm) hkp
    · rw [h1, h2]; exact hsp
    · rw [h1, h2]; exact hsp.symm
    · exact absurd (h1.trans h2.symm) hkp
  have hring : ∀ i, i + 1 < j + 11 → g i ≠ g (i + 1) := by
    intro i hi
    refine hne i (i + 1) (by omega) (by omega) (by omega) (adj6_symm (h6_ring_adj j i hi)) ?_
    unfold SpS6 Sp6; omega
  have hwrap : g 0 ≠ g (j + 10) :=
    hne 0 (j + 10) (by omega) (by omega) (by omega) (adj6_symm (h6_wrap_adj j)) (by unfold SpS6 Sp6; omega)
  -- the hub class
  have kH : ∀ s, s ≤ j + 1 → s % 2 = 0 → g (j + 11 + s) = g (2 * j + 14) := by
    intro s hs he
    exact (hEq (2 * j + 14) (j + 11 + s) (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)))).symm
  have rH : ∀ x, 11 ≤ x → x ≤ j + 10 → (x + j) % 2 = 0 → g x = g (2 * j + 14) := by
    intro x h1 h2 h3
    rw [hEq x (2 * j + 23 - x) (Or.inr (Or.inl ⟨h1, h2, h3, by omega⟩)),
      show 2 * j + 23 - x = j + 11 + (j + 12 - x) by omega]
    exact kH _ (by omega) (by omega)
  have h1H : g 1 = g (2 * j + 14) := by
    rw [hEq 1 (j + 11) (Or.inl ⟨rfl, rfl⟩), show j + 11 = j + 11 + 0 by omega]; exact kH 0 (by omega) rfl
  have hk0 : g (j + 11) = g (2 * j + 14) := by
    rw [show j + 11 = j + 11 + 0 by omega]; exact kH 0 (by omega) rfl
  have hz : g 0 ≠ g (2 * j + 14) := by
    rw [← hk0]; exact hne 0 (j + 11) (by omega) (by omega) (by omega) (by adj) (by unfold SpS6 Sp6; omega)
  have h2H : g 2 ≠ g (2 * j + 14) :=
    hne 2 (2 * j + 14) (by omega) (by omega) (by omega) (by adj) (by unfold SpS6 Sp6; omega)
  have h3H : g 3 ≠ g (2 * j + 14) :=
    hne 3 (2 * j + 14) (by omega) (by omega) (by omega) (by adj) (by unfold SpS6 Sp6; omega)
  -- the ring word
  have hR : (cpmap (h6Prog (j + 2))).cpring.length = j + 11 := by rw [size_ring_cpmap, cprsize_h6]
  have hmap : (cpmap (h6Prog (j + 2))).cpring.map c = (range (j + 11)).map g := by
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    have hi : i < ((cpmap (h6Prog (j + 2))).cpring ++ cpker (h6Prog (j + 2))).length := by
      rw [hLl]; simp at h2; omega
    rw [← hg i hi, getElem_append_left]
  have h10 : (range 10).map g = [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9] := by
    simp [range_succ]
  have hzf : (0 : Color) ∉ trace ((cpmap (h6Prog (j + 2))).cpring.map c) := by
    let φ : ℕ → Color := fun i => if i < j + 11 then g i else g 0
    have hφ : (range (j + 11)).map φ = (range (j + 11)).map g := by
      apply map_congr_left; intro i hi; simp [φ, mem_range.mp hi]
    rw [hmap, ← hφ, H6T.trace_range φ (j + 11) (by omega) (by simp [φ])]
    simp only [mem_map, mem_range, not_exists, not_and]
    intro i hi h0
    have h0 := Color.add_eq_zero_iff.mp h0
    by_cases h : i + 1 < j + 11
    · simp only [φ, if_pos hi, if_pos h] at h0; exact hring i h h0
    · simp only [φ, if_pos hi, if_neg h] at h0
      obtain rfl : i = j + 10 := by omega
      exact hwrap h0.symm
  refine ⟨fun hj => ?_, fun hj => ?_, hzf⟩
  · -- odd hub: contract O1
    have hc1 : g (2 * j + 13) = g (2 * j + 14) :=
      (hEq _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, Or.inl ⟨rfl, rfl⟩⟩))))).symm
    have h10H : g 10 = g (2 * j + 14) := by
      rw [hEq 10 (2 * j + 13) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))))]
      exact hc1
    have hX4 : g 4 = g (2 * j + 16) :=
      hEq 4 _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))))
    have hX6 : g 6 = g (2 * j + 16) :=
      (hEq _ 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, rfl⟩)))))⟩))))).symm
    have hX8 : g 8 = g (2 * j + 16) := by
      rw [← hEq _ 8 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨rfl, rfl⟩)))))⟩))))]
      rw [← hEq (2 * j + 17) _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, rfl⟩))))⟩))))]
      exact (hEq (2 * j + 16) _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, rfl⟩)))⟩))))).symm
    have hrun : (range' 10 (2 * (j / 2) + 1)).map g =
        ((range (j / 2)).map (fun i => g (10 + 1 + 2 * i))).flatMap (fun y => [g (2 * j + 14), y]) ++
          [g (2 * j + 14)] := by
      apply map_range'_alt6'
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using h10H
      · exact rH _ (by omega) (by omega) (by omega)
    rw [hmap, h6_rot10, show j + 1 = 2 * (j / 2) + 1 by omega, hrun, h10, h1H, hX4, hX6, hX8]
    refine ⟨g (2 * j + 14), g 0, g 2, g 3, g (2 * j + 16), g 5, g 7, g 9,
      (range (j / 2)).map (fun i => g (10 + 1 + 2 * i)), by simp, ?_, hz, h2H, h3H, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hr
      rw [mem_range] at hi
      rw [← kH (j - 2 * i) (by omega) (by omega), show j + 11 + (j - 2 * i) = 2 * j + 11 - 2 * i by omega]
      exact hne _ _ (by omega) (by omega) (by omega)
        (by apply adj6_lin.mpr; right; unfold FEL6; right; left; omega) (by unfold SpS6 Sp6; omega)
    · rw [← hX4]; exact hring 3 (by omega)
    · exact hring 2 (by omega)
    · exact hne _ _ (by omega) (by omega) (by omega) (by adj) (by unfold SpS6 Sp6; omega)
    · rw [← hX4]; exact Ne.symm (hring 4 (by omega))
    · rw [← hX6]; exact Ne.symm (hring 6 (by omega))
    · rw [← hc1]; exact hne _ _ (by omega) (by omega) (by omega) (by adj) (by unfold SpS6 Sp6; omega)
    · rw [← hX8]; exact Ne.symm (hring 8 (by omega))
  · -- even hub: contract E2
    have hc3 : g (2 * j + 15) = g (2 * j + 14) :=
      (hEq _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨hj, Or.inl ⟨rfl, rfl⟩⟩))))).symm
    have h9H : g 9 = g (2 * j + 14) := by
      rw [hEq 9 _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨hj, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))))]; exact hc3
    have hq0 : g (2 * j + 16) = g (2 * j + 14) :=
      (hEq _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨hj, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))))).symm
    have h5H : g 5 = g (2 * j + 14) := by
      rw [hEq 5 _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨hj, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))))]
      exact hq0
    have hY : g 7 = g (2 * j + 19) :=
      (hEq _ 7 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩))))).symm
    have hrun : (range' 10 (2 * (j / 2 + 1))).map g =
        ((range (j / 2 + 1)).map (fun i => g (10 + 2 * i))).flatMap (fun y => [y, g (2 * j + 14)]) := by
      apply map_range'_alt6
      intro i hi
      exact rH _ (by omega) (by omega) (by omega)
    rw [hmap, h6_rot10, show j + 1 = 2 * (j / 2 + 1) by omega, hrun, h10, h1H, h5H, h9H, hY]
    refine ⟨g (2 * j + 14), g 0, g 2, g 3, g 4, g 6, g (2 * j + 19), g 8,
      (range (j / 2 + 1)).map (fun i => g (10 + 2 * i)), by simp, rfl, ?_, hz, h2H, h3H, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hr
      rw [mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [← kH (j + 1) (by omega) (by omega), show j + 11 + (j + 1) = 2 * j + 12 by omega]
        exact hne _ _ (by omega) (by omega) (by omega) (by adj) (by unfold SpS6 Sp6; omega)
      · rw [← kH (j + 1 - 2 * i) (by omega) (by omega),
          show j + 11 + (j + 1 - 2 * i) = 2 * j + 12 - 2 * i by omega]
        exact hne _ _ (by omega) (by omega) (by omega)
          (by apply adj6_lin.mpr; right; unfold FEL6; right; left; omega) (by unfold SpS6 Sp6; omega)
    · exact hne _ _ (by omega) (by omega) (by omega) (by adj) (by unfold SpS6 Sp6; omega)
    · exact hring 2 (by omega)
    · exact hring 3 (by omega)
    · rw [← hq0]; exact hne _ _ (by omega) (by omega) (by omega) (by adj) (by unfold SpS6 Sp6; omega)
    · rw [← hq0]; exact hne _ _ (by omega) (by omega) (by omega) (by adj) (by unfold SpS6 Sp6; omega)
    · rw [← hY]; exact hring 6 (by omega)
    · rw [← hY]; exact Ne.symm (hring 7 (by omega))
    · rw [← h9H]; exact hring 8 (by omega)

end FourColor

