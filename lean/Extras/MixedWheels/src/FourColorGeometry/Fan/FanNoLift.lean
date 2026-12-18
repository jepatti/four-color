import FourColorGeometry.Fan.FanDarts
import FourColorGeometry.Fan.FanAdj

/-! # No long lifted path for the odd fan, every n

`fanOdd_noLongLiftB4`: the port's `NoLongLiftB₄` holds for the odd fan contract
`cfFanOdd U` (hub degree `2U + 7`) for every `U`, by evaluating `liftCheckB4` symbolically:
the contract edges form a spider centred at the hub (longest path 4 edges), every pair of
ring faces is near, and no face touches the hub and two spider feet. -/

namespace FourColor

open _root_.List

/-! ### The spider -/

def SpS (U x y : ℕ) : Prop := Sp U x y ∨ Sp U y x

theorem SpS.symm {U x y : ℕ} (h : SpS U x y) : SpS U y x := Or.symm h

/-- A ring face has at most one spider neighbour. -/
theorem sp_ring_unique {U x y z : ℕ} (hx : x < 2 * U + 8) (hy : SpS U x y) (hz : SpS U x z) : y = z := by
  unfold SpS Sp at hy hz; simp only [kf] at hy hz
  rcases hy with (h|h|h|h|⟨j,hj,h⟩|⟨j,hj,h⟩) | (h|h|h|h|⟨j,hj,h⟩|⟨j,hj,h⟩) <;>
  rcases hz with (h'|h'|h'|h'|⟨j',hj',h'⟩|⟨j',hj',h'⟩) | (h'|h'|h'|h'|⟨j',hj',h'⟩|⟨j',hj',h'⟩) <;> omega

/-- A spider edge between two kernel faces meets the hub. -/
theorem sp_kernel_hub {U x y : ℕ} (hx : 2 * U + 8 ≤ x) (hy : 2 * U + 8 ≤ y) (h : SpS U x y) :
    x = 2 * U + 9 ∨ y = 2 * U + 9 := by
  unfold SpS Sp at h; simp only [kf] at h
  rcases h with (h|h|h|h|⟨j,hj,h⟩|⟨j,hj,h⟩) | (h|h|h|h|⟨j,hj,h⟩|⟨j,hj,h⟩) <;> omega

/-- A ring face joined to a non-hub neighbour of the hub is a foot: even, `4 ≤ x ≤ 2U + 6`. -/
theorem sp_foot {U x y : ℕ} (hx : x < 2 * U + 8) (h : SpS U x y) (hy : SpS U y (2 * U + 9))
    (hy' : y ≠ 2 * U + 9) : ∃ j, j ≤ U + 1 ∧ x = 4 + 2 * j := by
  unfold SpS Sp at h hy; simp only [kf] at h hy
  rcases h with (h|h|h|h|⟨j,hj,h⟩|⟨j,hj,h⟩) | (h|h|h|h|⟨j,hj,h⟩|⟨j,hj,h⟩) <;>
  rcases hy with (h'|h'|h'|h'|⟨j',hj',h'⟩|⟨j',hj',h'⟩) | (h'|h'|h'|h'|⟨j',hj',h'⟩|⟨j',hj',h'⟩) <;>
  first | omega | exact ⟨j, by omega, by omega⟩ | exact ⟨U + 1, by omega, by omega⟩

/-- The spider has no path of five edges. -/
theorem sp_no_path5 {U f1 f2 f3 f4 f5 f6 : ℕ} (h1 : SpS U f1 f2) (h2 : SpS U f2 f3)
    (h3 : SpS U f3 f4) (h4 : SpS U f4 f5) (h5 : SpS U f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : 2 * U + 8 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (sp_ring_unique (by omega) h1.symm h2)
  have k3 : 2 * U + 8 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (sp_ring_unique (by omega) h2.symm h3)
  have k4 : 2 * U + 8 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2.1 (sp_ring_unique (by omega) h3.symm h4)
  have k5 : 2 * U + 8 ≤ f5 := by
    by_contra h; exact hnd.2.2.2.1.2 (sp_ring_unique (by omega) h4.symm h5)
  have a := sp_kernel_hub k2 k3 h2
  have b := sp_kernel_hub k4 k5 h4
  omega

/-- No face is adjacent to both ends and the middle of a four-edge spider path. -/
theorem sp_no_apex {U f1 f2 f3 f4 f5 c : ℕ} (h1 : SpS U f1 f2) (h2 : SpS U f2 f3)
    (h3 : SpS U f3 f4) (h4 : SpS U f4 f5) (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : Adj (2 * U + 1) c f1) (a3 : Adj (2 * U + 1) c f3) (a5 : Adj (2 * U + 1) c f5) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : 2 * U + 8 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (sp_ring_unique (by omega) h1.symm h2)
  have k3 : 2 * U + 8 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (sp_ring_unique (by omega) h2.symm h3)
  have k4 : 2 * U + 8 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2 (sp_ring_unique (by omega) h3.symm h4)
  have hub : f3 = 2 * U + 9 := by
    have a := sp_kernel_hub k2 k3 h2; have b := sp_kernel_hub k3 k4 h3; omega
  subst hub
  have r1 : f1 < 2 * U + 8 := by
    by_contra h; have := sp_kernel_hub (by omega) k2 h1; omega
  have r5 : f5 < 2 * U + 8 := by
    by_contra h; have := sp_kernel_hub k4 (by omega) h4; omega
  obtain ⟨j, hj, rfl⟩ := sp_foot r1 h1 h2 (by omega)
  obtain ⟨j', hj', rfl⟩ := sp_foot r5 h4.symm h3.symm (by omega)
  have hc := hub_nbr (m := 2 * U + 1) (c := c) (by simpa [kf] using a3)
  have e1 := adj_ring hc (by omega) (by omega) a1
  have e5 := adj_ring hc (by omega) (by omega) a5
  simp only [kf] at e1 e5
  omega

/-! ### Rows and the near matrix -/

theorem getD_map_range {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) :
    ((range n).map f).getD i d = if i < n then f i else d := by
  rw [getD_eq_getElem?_getD, getElem?_map]
  split_ifs with h
  · rw [getElem?_range h]; rfl
  · rw [getElem?_eq_none (by simpa using h)]; rfl

theorem rows_adj {m k p : ℕ}
    (h : ((adjRows (fanProg (m + 6))).getD k []).getD p false = true) : Adj m p k := by
  unfold adjRows at h
  rw [getD_map_range] at h
  split_ifs at h with hk
  · rw [adjRow_fan, getD_map_range] at h
    split_ifs at h with hp
    · simpa [Adj] using h
  · simp at h

theorem adj_rows {m k p : ℕ} (hk : k < 2 * m + 12) (hp : p < 2 * m + 12) (h : Adj m p k) :
    ((adjRows (fanProg (m + 6))).getD k []).getD p false = true := by
  unfold adjRows
  have hN : cprsize (fanProg (m + 6)) + cpksize (fanProg (m + 6)) = 2 * m + 12 := by
    rw [cprsize_fan, cpksize_fan]; omega
  rw [hN, getD_map_range, if_pos hk, adjRow_fan, getD_map_range, if_pos hp]
  simpa [Adj] using h

/-- **Every two ring faces of the fan are near** (inner distance at most four). -/
theorem fan_ring_near (m p q : ℕ) (hp : p < m + 7) (hq : q < m + 7) :
    ((nearMatrix4 (m + 7) (2 * m + 12) (adjRows (fanProg (m + 6)))).getD p []).getD q false = true := by
  unfold nearMatrix4
  rw [getD_map_range, if_pos (by omega), getD_map_range, if_pos (by omega)]
  unfold nearPair4
  rw [Bool.or_eq_true]; right
  obtain ⟨kp, hkp1, hkp2, ap, aph⟩ := ring_kernel_hub m p hp
  obtain ⟨kq, hkq1, hkq2, aq, aqh⟩ := ring_kernel_hub m q hq
  unfold dist4
  simp only [any_eq_true, mem_range, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨kp, hkp2, ⟨hkp1, adj_rows hkp2 (by omega) ap⟩, kf m 1, by simp [kf]; omega,
    ⟨by simp [kf], adj_rows hkp2 (by simp [kf]; omega) (adj_symm aph)⟩, kq, hkq2,
    ⟨⟨hkq1, adj_rows (by simp [kf]; omega) hkq2 aqh⟩, adj_rows hkq2 (by omega) aq⟩⟩

/-- So the lift link of the fan is plain equality. -/
theorem fan_lk_eq {m h t : ℕ}
    (hl : liftLkA (m + 7) (nearMatrix4 (m + 7) (2 * m + 12) (adjRows (fanProg (m + 6)))) h t = true) :
    h = t := by
  unfold liftLkA at hl
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  rcases hl with h | ⟨⟨hh, ht⟩, hM⟩
  · exact h
  · rw [fan_ring_near m h t hh ht] at hM; exact absurd hM (by simp)

/-! ### Completeness of the Boolean checks -/

theorem liftOK5L_of {lk : ℕ → ℕ → Bool} {ds : List (ℕ × ℕ × ℕ)}
    (H : ∀ d1 ∈ ds, ∀ d2 ∈ ds, ∀ d3 ∈ ds, ∀ d4 ∈ ds, ∀ d5 ∈ ds,
      lk d1.2.2 d2.2.1 = true → lk d2.2.2 d3.2.1 = true → lk d3.2.2 d4.2.1 = true →
      lk d4.2.2 d5.2.1 = true → [d1.2.1, d2.2.1, d3.2.1, d4.2.1, d5.2.1, d5.2.2].Nodup → False) :
    liftOK5L lk ds = true := by
  unfold liftOK5L
  simp only [all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
    decide_eq_false_iff_not]
  intro d1 h1 d2 h2
  by_cases l1 : lk d1.2.2 d2.2.1 = true
  · right; intro d3 h3
    by_cases l2 : lk d2.2.2 d3.2.1 = true
    · right; intro d4 h4
      by_cases l3 : lk d3.2.2 d4.2.1 = true
      · right; intro d5 h5
        by_cases l4 : lk d4.2.2 d5.2.1 = true
        · right; exact fun hn => H d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
        · left; right; simpa using l4
      · left; right; simpa using l3
    · left; right; simpa using l2
  · left; right; simpa using l1

theorem apexOK_of {lk : ℕ → ℕ → Bool} {rows : List (List Bool)} {N : ℕ} {ds : List (ℕ × ℕ × ℕ)}
    (H : ∀ d1 ∈ ds, ∀ d2 ∈ ds, ∀ d3 ∈ ds, ∀ d4 ∈ ds,
      lk d1.2.2 d2.2.1 = true → lk d2.2.2 d3.2.1 = true → lk d3.2.2 d4.2.1 = true →
      [d1.2.1, d2.2.1, d3.2.1, d4.2.1, d4.2.2].Nodup → apexFree lk rows N d1 d2 d3 d4 = true) :
    apexOK lk rows N ds = true := by
  unfold apexOK
  simp only [all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
    decide_eq_false_iff_not]
  intro d1 h1 d2 h2
  by_cases l1 : lk d1.2.2 d2.2.1 = true
  · right; intro d3 h3
    by_cases l2 : lk d2.2.2 d3.2.1 = true
    · right; intro d4 h4
      by_cases l3 : lk d3.2.2 d4.2.1 = true
      · by_cases hn : [d1.2.1, d2.2.1, d3.2.1, d4.2.1, d4.2.2].Nodup
        · right; exact H d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
        · left; right; exact hn
      · left; left; right; simpa using l3
    · left; right; simpa using l2
  · left; right; simpa using l1

theorem apexFree_of {lk : ℕ → ℕ → Bool} {rows : List (List Bool)} {N : ℕ} {d1 d2 d3 d4 : ℕ × ℕ × ℕ}
    (H : ∀ c1 ∈ commonNbrs rows N d1.2.1 d1.2.2, ∀ c2 ∈ commonNbrs rows N d2.2.1 d2.2.2,
      ∀ c4 ∈ commonNbrs rows N d4.2.1 d4.2.2,
      lk c1 c2 = true → lk c1 c4 = true → False) :
    apexFree lk rows N d1 d2 d3 d4 = true := by
  unfold apexFree
  simp only [all_eq_true]
  intro c1 h1 c2 h2 c3 _ c4 h4
  rw [Bool.not_eq_true', Bool.and_eq_false_iff]
  left
  simp only [all_eq_false, mem_cons, not_mem_nil, or_false]
  by_contra hc
  push Not at hc
  have hc1 := all_eq_true.mp (hc c1 (by simp))
  exact H c1 h1 c2 h2 c4 h4 (hc1 c2 (by simp)) (hc1 c4 (by simp))

/-! ### The check, every odd n -/

theorem dart_sp {U : ℕ} {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfFanOdd U)) : SpS U d.2.1 d.2.2 := by
  obtain ⟨i, hi, -, -, h⟩ := fan_dart hd
  have := sp_of_fanCC hi
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact Or.inl this
  · rw [h1, h2]; exact Or.inr this

theorem mem_commonNbrs {rows : List (List Bool)} {N t h c : ℕ} (hc : c ∈ commonNbrs rows N t h) :
    (rows.getD t []).getD c false = true ∧ (rows.getD h []).getD c false = true := by
  unfold commonNbrs at hc
  simp only [mem_filter, Bool.and_eq_true] at hc
  exact hc.2

/-- **The port's lift check passes for the odd fan, every hub size `2U + 7`.** -/
theorem fanOdd_liftCheckB4 (U : ℕ) :
    liftCheckB4 (cfFanOdd U) (adjRows (cfFanOdd U).prog)
      (nearMatrix4 (cprsize (cfFanOdd U).prog) (cprsize (cfFanOdd U).prog + cpksize (cfFanOdd U).prog)
        (adjRows (cfFanOdd U).prog)) = true := by
  unfold liftCheckB4
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  rw [fanOdd_prog, cprsize_fan, cpksize_fan,
    show 2 * U + 1 + 7 + (2 * U + 1 + 5) = 2 * (2 * U + 1) + 12 by omega]
  constructor
  · apply liftOK5L_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
    have e1 := fan_lk_eq l1; have e2 := fan_lk_eq l2; have e3 := fan_lk_eq l3; have e4 := fan_lk_eq l4
    have s1 := dart_sp h1; have s2 := dart_sp h2; have s3 := dart_sp h3; have s4 := dart_sp h4
    have s5 := dart_sp h5
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
    exact sp_no_path5 s1 s2 s3 s4 s5 hn
  · apply apexOK_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
    apply apexFree_of
    intro c1 hc1 c2 hc2 c4 hc4 k12 k14
    have e1 := fan_lk_eq l1; have e2 := fan_lk_eq l2; have e3 := fan_lk_eq l3
    have f12 := fan_lk_eq k12; have f14 := fan_lk_eq k14
    subst f12 f14
    have s1 := dart_sp h1; have s2 := dart_sp h2; have s3 := dart_sp h3; have s4 := dart_sp h4
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have a1 := rows_adj (mem_commonNbrs hc1).1
    have a3 := rows_adj (mem_commonNbrs hc2).2
    have a5 := rows_adj (mem_commonNbrs hc4).2
    rw [e2] at a3
    exact sp_no_apex s1 s2 s3 s4 hn a1 a3 a5

/-- **No long lifted path, every odd fan** (`NoLongLiftB₄`, hub degree `2U + 7`). -/
theorem fanOdd_noLongLiftB4 (U : ℕ) :
    (cfmap (cfFanOdd U)).map.NoLongLiftB₄ (cfring (cfFanOdd U)) (cfcontract (cfFanOdd U)) :=
  noLongLiftB4_of_check (fanProg_isConfig _ (by omega)) (fanOdd_liftCheckB4 U)

end FourColor
