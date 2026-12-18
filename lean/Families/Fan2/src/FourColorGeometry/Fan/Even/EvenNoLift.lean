import FourColorGeometry.Fan.Even.EvenMask
import FourColorGeometry.Fan.FanNoLift

/-! # No long lifted path for the sub-contracts of Franklin's even merge, every even n

General tools (any fan contract, any `m`): `ctrmsize_fanG`, `fan_dartG` (a lifted dart of any
contract on `fanProg (m + 6)` runs along a selected kernel edge), `getD_cblocksE0`,
`ring_nbr_pos` (which ring faces a face can touch).  Then `fanP_noLongLiftB4`: `NoLongLiftB₄`
for `cfFanP b d l W` whenever `notSparse l d b = false`. -/

namespace FourColor

open _root_.List

theorem ctrmsize_fanG (m : ℕ) : ctrmsize (fanProg (m + 6)) = 4 * m + 19 := by
  rw [fanProg_eq]
  simp only [ctrmsize, ctrmsize_blocks, fanRest]
  rw [show m + 2 = (m + 1) + 1 by omega, ctrmsize_Ys]
  omega

/-- **Every lifted dart of any contract on the fan program runs along a selected kernel edge.** -/
theorem fan_dartG {cf : Config} {m : ℕ} (hcp : cf.prog = fanProg (m + 6)) {d : ℕ × ℕ × ℕ}
    (hd : d ∈ liftDarts cf) :
    ∃ i ∈ cf.contract, i < 4 * m + 19 ∧ d.1 = i ∧
      ((d.2.1 = ((ctrFanE m).getD i (0, 0)).1 ∧ d.2.2 = ((ctrFanE m).getD i (0, 0)).2) ∨
       (d.2.1 = ((ctrFanE m).getD i (0, 0)).2 ∧ d.2.2 = ((ctrFanE m).getD i (0, 0)).1)) := by
  obtain ⟨i, hi, hm, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  have hL : ctrmsize cf.prog = (ctrFanE m).length := by
    rw [length_ctrFanE, hcp, ctrmsize_fanG]
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add] at hm
  have hb := ctrband_eq_band (fanProg (m + 6)) (range (m + 7)) (range' (m + 7) (m + 5))
    (singleMask (ctrmsize cf.prog) i) (RYH_fanProg _) (fanProg_isConfig _ (by omega)).2
    (by rw [range_append_range']; exact nodup_range) (by simp [cprsize_fan])
    (by simp [cpksize_fan]) (by rw [length_singleMask, hcp])
  rw [ctrE_fan, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, range_append_range', length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  refine ⟨i, hm.2, by rw [← length_ctrFanE, ← hL]; exact hi, h1, ?_⟩
  rcases hbt with h | h <;> rcases hbh with h' | h' <;> simp_all

theorem getD_cblocksE0 (m : ℕ) : ∀ i j t, t < i →
    (cblocksE m j i).getD (3 * t) (0, 0) = (3 + j + t, kf m (4 + j + t)) := by
  intro i; induction i with
  | zero => intro j t h; omega
  | succ i ih =>
    intro j t h
    cases t with
    | zero => simp [cblocksE]
    | succ t =>
      simp only [cblocksE, show 3 * (t + 1) = 3 * t + 1 + 1 + 1 by omega, getD_cons_succ]
      rw [ih (j + 1) t (by omega)]
      simp only [show 3 + (j + 1) + t = 3 + j + (t + 1) by omega, show 4 + (j + 1) + t = 4 + j + (t + 1) by omega]

/-- Which ring faces a face `c` can touch (ring faces are `0 .. m + 6`, `kf m j = m + 7 + j`). -/
theorem ring_nbr_pos {m c x : ℕ} (h : Adj m c x) (hx : x < m + 7) :
    c < 2 * m + 12 ∧ (c = 0 → x = 1 ∨ x = m + 6) ∧ (c = m + 6 → x = m + 5 ∨ x = 0) ∧
      (c = m + 7 → x ≤ 2) ∧ (c = m + 8 → x = 0 ∨ x = m + 6) ∧ (c = m + 9 → m + 4 ≤ x) ∧
      (m + 10 ≤ c → c ≤ x + m + 8 ∧ x + m + 7 ≤ c) := by
  rcases fep_of_adj h with h | h <;> unfold FEP at h <;>
    rcases h with h | ⟨t, h⟩ | h | ⟨t, h⟩ | ⟨t, h⟩ | h | h <;> omega

/-- A neighbour of the hub touches at most one odd ring face, if `m` is even. -/
theorem odd_nbr_unique {m c x y : ℕ} (hm : m % 2 = 0) (hc : c = 0 ∨ c = m + 6 ∨ m + 7 ≤ c)
    (hx : Adj m c x) (hy : Adj m c y)
    (hx1 : x < m + 7) (hy1 : y < m + 7) (hx2 : x % 2 = 1) (hy2 : y % 2 = 1) : x = y := by
  have a := ring_nbr_pos hx hx1; have b := ring_nbr_pos hy hy1
  omega

/-! ### The contract graph of `fccP` -/

/-- The edges of `fccP b d l W` as face pairs (`m = 2W`, hub `kf m 1`). -/
def SpE (b d l : Bool) (W x y : ℕ) : Prop :=
  (x = 1 ∧ y = kf (2 * W) 0) ∨ (x = kf (2 * W) 0 ∧ y = kf (2 * W) 1) ∨
  (x = 2 * W + 5 ∧ y = kf (2 * W) 2) ∨ (b = true ∧ x = kf (2 * W) 2 ∧ y = kf (2 * W) 1) ∨
  (∃ i, i ≤ W ∧ x = 3 + 2 * i ∧ y = kf (2 * W) (4 + 2 * i)) ∨
  (d = true ∧ x = kf (2 * W) (2 * W + 4) ∧ y = kf (2 * W) 2) ∨
  (∃ t, t < W ∧ x = kf (2 * W) 1 ∧ y = kf (2 * W) (4 + 2 * t)) ∨
  (l = true ∧ x = kf (2 * W) 1 ∧ y = kf (2 * W) (2 * W + 4))

theorem spE_of_fccP {b d l : Bool} {W i : ℕ} (hi : i ∈ fccP b d l W) :
    SpE b d l W ((ctrFanE (2 * W)).getD i (0, 0)).1 ((ctrFanE (2 * W)).getD i (0, 0)).2 := by
  set m := 2 * W with hm
  have hA : (cheadE m).length = 14 := rfl
  have hB : (cblocksE m 0 (m + 1)).length = 3 * (m + 1) := length_cblocksE _ _ _
  have head : ∀ j, j < 14 → (ctrFanE m).getD j (0, 0) = (cheadE m).getD j (0, 0) := by
    intro j hj
    rw [ctrFanE, append_assoc, gD_app_left _ _ _ _ (by rw [hA]; exact hj)]
  have blk : ∀ t, t ≤ m → (ctrFanE m).getD (14 + 3 * t) (0, 0) = (3 + t, kf m (4 + t)) := by
    intro t ht
    rw [ctrFanE, append_assoc, gD_app_right _ _ _ _ (by rw [hA]; omega), hA,
      show 14 + 3 * t - 14 = 3 * t by omega,
      gD_app_left _ _ _ _ (by rw [hB]; omega), getD_cblocksE0 m (m + 1) 0 t (by omega)]
  have tl0 : (ctrFanE m).getD (14 + 3 * (m + 1)) (0, 0) = (kf m (m + 4), kf m 2) := by
    rw [ctrFanE, gD_app_right _ _ _ _ (by simp [hA, hB]),
      show (cheadE m ++ cblocksE m 0 (m + 1)).length = 14 + 3 * (m + 1) by simp [hA, hB],
      Nat.sub_self]
    rfl
  have tl : ∀ t, t ≤ m → (ctrFanE m).getD (14 + 3 * (m + 1) + (t + 1)) (0, 0) = (kf m 1, kf m (4 + t)) := by
    intro t ht
    rw [ctrFanE, gD_app_right _ _ _ _ (by simp [hA, hB]),
      show (cheadE m ++ cblocksE m 0 (m + 1)).length = 14 + 3 * (m + 1) by simp [hA, hB],
      show 14 + 3 * (m + 1) + (t + 1) - (14 + 3 * (m + 1)) = t + 1 by omega, getD_ctailE _ _ ht]
  rw [mem_fccP] at hi
  rcases hi with (rfl | rfl | rfl) | ⟨hb, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨hd, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨hl, rfl⟩
  · rw [head 0 (by omega)]; simp [SpE, cheadE, hm]
  · rw [head 5 (by omega)]; simp [SpE, cheadE, hm]
  · rw [head 6 (by omega)]; simp [SpE, cheadE, hm]
  · rw [head 9 (by omega)]; simp [SpE, cheadE, hb, hm]
  · rw [show 14 + 6 * j = 14 + 3 * (2 * j) by ring, blk _ (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega, rfl, rfl⟩))))
  · rw [show 6 * W + 17 = 14 + 3 * (m + 1) by omega, tl0]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, by simp [kf]; omega, rfl⟩)))))
  · rw [show 6 * W + 18 + 2 * j = 14 + 3 * (m + 1) + (2 * j + 1) by omega, tl _ (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩))))))
  · rw [show 8 * W + 18 = 14 + 3 * (m + 1) + (m + 1) by omega, tl _ le_rfl]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, rfl, by simp [kf]; omega⟩))))))

def SpSE (b d l : Bool) (W x y : ℕ) : Prop := SpE b d l W x y ∨ SpE b d l W y x

theorem SpSE.symm {b d l : Bool} {W x y : ℕ} (h : SpSE b d l W x y) : SpSE b d l W y x := Or.symm h

theorem hs_of_notSparse {b d l : Bool} (hs : notSparse l d b = false) : d = true → b = false ∧ l = false := by
  cases b <;> cases d <;> cases l <;> simp_all [notSparse]

/-- A ring face has at most one contract neighbour. -/
theorem spE_ring_unique {b d l : Bool} {W x y z : ℕ} (hx : x < 2 * W + 7) (hy : SpSE b d l W x y)
    (hz : SpSE b d l W x z) : y = z := by
  unfold SpSE SpE at hy hz; simp only [kf] at hy hz
  rcases hy with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨hd, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨hl, h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨hd, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨hl, h1, h2⟩) <;>
  rcases hz with (⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨gb, g1, g2⟩ | ⟨i', gi, g1, g2⟩ | ⟨gd, g1, g2⟩ | ⟨t', gt, g1, g2⟩ | ⟨gl, g1, g2⟩) | (⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨gb, g1, g2⟩ | ⟨i', gi, g1, g2⟩ | ⟨gd, g1, g2⟩ | ⟨t', gt, g1, g2⟩ | ⟨gl, g1, g2⟩) <;> omega

/-- Kernel-kernel contract edges when the flip edge is absent: they meet the hub. -/
theorem spE_kernF {b l : Bool} {W x y : ℕ} (hx : 2 * W + 7 ≤ x) (hy : 2 * W + 7 ≤ y)
    (h : SpSE b false l W x y) : x = 2 * W + 8 ∨ y = 2 * W + 8 := by
  unfold SpSE SpE at h; simp only [kf] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨hd, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨hl, h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨hd, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨hl, h1, h2⟩) <;> first | omega | simp at hd

/-- Kernel-kernel contract edges when the flip edge is present. -/
theorem spE_kernT {W x y : ℕ} (hx : 2 * W + 7 ≤ x) (hy : 2 * W + 7 ≤ y)
    (h : SpSE false true false W x y) :
    (x = 2 * W + 8 ∧ y ≠ 4 * W + 11 ∧ y ≠ 2 * W + 9) ∨ (y = 2 * W + 8 ∧ x ≠ 4 * W + 11 ∧ x ≠ 2 * W + 9) ∨
    (x = 4 * W + 11 ∧ y = 2 * W + 9) ∨ (x = 2 * W + 9 ∧ y = 4 * W + 11) := by
  unfold SpSE SpE at h; simp only [kf] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨hd, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨hl, h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨hd, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨hl, h1, h2⟩) <;> first | omega | simp at hb | simp at hl

/-- The non-hub end of a hub leg's other edge is an odd ring face. -/
theorem spE_foot {b d l : Bool} {W x y : ℕ} (hs : d = true → b = false ∧ l = false)
    (hxH : x ≠ 2 * W + 8) (hyH : y ≠ 2 * W + 8)
    (h : SpSE b d l W x y) (hy : SpSE b d l W y (2 * W + 8)) : x < 2 * W + 7 ∧ x % 2 = 1 := by
  unfold SpSE SpE at h hy; simp only [kf] at h hy
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨hd, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨hl, h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨hd, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨hl, h1, h2⟩) <;>
  rcases hy with (⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨gb, g1, g2⟩ | ⟨i', gi, g1, g2⟩ | ⟨gd, g1, g2⟩ | ⟨t', gt, g1, g2⟩ | ⟨gl, g1, g2⟩) | (⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨gb, g1, g2⟩ | ⟨i', gi, g1, g2⟩ | ⟨gd, g1, g2⟩ | ⟨t', gt, g1, g2⟩ | ⟨gl, g1, g2⟩) <;> first | omega | simp_all

theorem spE_kern_cases {b d l : Bool} {W x y : ℕ} (hs : notSparse l d b = false)
    (hx : 2 * W + 7 ≤ x) (hy : 2 * W + 7 ≤ y) (h : SpSE b d l W x y) :
    (d = false ∧ (x = 2 * W + 8 ∨ y = 2 * W + 8)) ∨ (d = true ∧
    ((x = 2 * W + 8 ∧ y ≠ 4 * W + 11 ∧ y ≠ 2 * W + 9) ∨ (y = 2 * W + 8 ∧ x ≠ 4 * W + 11 ∧ x ≠ 2 * W + 9) ∨
    (x = 4 * W + 11 ∧ y = 2 * W + 9) ∨ (x = 2 * W + 9 ∧ y = 4 * W + 11))) := by
  cases d
  · exact Or.inl ⟨rfl, spE_kernF hx hy h⟩
  · obtain ⟨rfl, rfl⟩ := hs_of_notSparse hs rfl
    exact Or.inr ⟨rfl, spE_kernT hx hy h⟩

/-- The contract graph has no path of five edges. -/
theorem spE_no_path5 {b d l : Bool} {W f1 f2 f3 f4 f5 f6 : ℕ} (hs : notSparse l d b = false)
    (h1 : SpSE b d l W f1 f2) (h2 : SpSE b d l W f2 f3) (h3 : SpSE b d l W f3 f4)
    (h4 : SpSE b d l W f4 f5) (h5 : SpSE b d l W f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : 2 * W + 7 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (spE_ring_unique (by omega) h1.symm h2)
  have k3 : 2 * W + 7 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (spE_ring_unique (by omega) h2.symm h3)
  have k4 : 2 * W + 7 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2.1 (spE_ring_unique (by omega) h3.symm h4)
  have k5 : 2 * W + 7 ≤ f5 := by
    by_contra h; exact hnd.2.2.2.1.2 (spE_ring_unique (by omega) h4.symm h5)
  have a := spE_kern_cases hs k2 k3 h2
  have b' := spE_kern_cases hs k3 k4 h3
  have c := spE_kern_cases hs k4 k5 h4
  cases d <;> simp at a b' c <;> omega

/-- No face touches both ends and the middle of a four-edge contract path. -/
theorem spE_no_apex {b d l : Bool} {W f1 f2 f3 f4 f5 c : ℕ} (hs : notSparse l d b = false)
    (h1 : SpSE b d l W f1 f2) (h2 : SpSE b d l W f2 f3)
    (h3 : SpSE b d l W f3 f4) (h4 : SpSE b d l W f4 f5) (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : Adj (2 * W) c f1) (a3 : Adj (2 * W) c f3) (a5 : Adj (2 * W) c f5) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : 2 * W + 7 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (spE_ring_unique (by omega) h1.symm h2)
  have k3 : 2 * W + 7 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (spE_ring_unique (by omega) h2.symm h3)
  have k4 : 2 * W + 7 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2 (spE_ring_unique (by omega) h3.symm h4)
  have a := spE_kern_cases hs k2 k3 h2
  have b' := spE_kern_cases hs k3 k4 h3
  have hub : f3 = 2 * W + 8 := by cases d <;> simp at a b' <;> omega
  subst hub
  have r1 : f1 < 2 * W + 7 := by
    by_contra h
    have := spE_kern_cases hs (by omega) k2 h1
    cases d <;> simp at a this <;> omega
  have r5 : f5 < 2 * W + 7 := by
    by_contra h
    have := spE_kern_cases hs k4 (by omega) h4
    cases d <;> simp at b' this <;> omega
  have hs' := hs_of_notSparse hs
  have o1 := spE_foot hs' (by omega) (by omega) h1 h2
  have o5 := spE_foot hs' (by omega) (by omega) h4.symm h3.symm
  have hc := hub_nbr (m := 2 * W) (c := c) (by simpa [kf] using a3)
  have := odd_nbr_unique (m := 2 * W) (by omega) hc a1 a5 (by omega) (by omega) o1.2 o5.2
  omega

theorem dart_spE {b d l : Bool} {W : ℕ} {e : ℕ × ℕ × ℕ} (he : e ∈ liftDarts (cfFanP b d l W)) :
    SpSE b d l W e.2.1 e.2.2 := by
  obtain ⟨i, hi, -, -, h⟩ := fan_dartG (m := 2 * W) rfl he
  have := spE_of_fccP (b := b) (d := d) (l := l) hi
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact Or.inl this
  · rw [h1, h2]; exact Or.inr this

/-- **The port's lift check passes for every sparse sub-contract of Franklin's merge, every even n.** -/
theorem fanP_liftCheckB4 {b d l : Bool} (hs : notSparse l d b = false) (W : ℕ) :
    liftCheckB4 (cfFanP b d l W) (adjRows (cfFanP b d l W).prog)
      (nearMatrix4 (cprsize (cfFanP b d l W).prog)
        (cprsize (cfFanP b d l W).prog + cpksize (cfFanP b d l W).prog)
        (adjRows (cfFanP b d l W).prog)) = true := by
  unfold liftCheckB4
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  rw [show (cfFanP b d l W).prog = fanProg (2 * W + 6) from rfl, cprsize_fan, cpksize_fan,
    show 2 * W + 7 + (2 * W + 5) = 2 * (2 * W) + 12 by omega]
  constructor
  · apply liftOK5L_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
    have e1 := fan_lk_eq l1; have e2 := fan_lk_eq l2; have e3 := fan_lk_eq l3; have e4 := fan_lk_eq l4
    have s1 := dart_spE h1; have s2 := dart_spE h2; have s3 := dart_spE h3; have s4 := dart_spE h4
    have s5 := dart_spE h5
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
    exact spE_no_path5 hs s1 s2 s3 s4 s5 hn
  · apply apexOK_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
    apply apexFree_of
    intro c1 hc1 c2 hc2 c4 hc4 k12 k14
    have e1 := fan_lk_eq l1; have e2 := fan_lk_eq l2; have e3 := fan_lk_eq l3
    have f12 := fan_lk_eq k12; have f14 := fan_lk_eq k14
    subst f12 f14
    have s1 := dart_spE h1; have s2 := dart_spE h2; have s3 := dart_spE h3; have s4 := dart_spE h4
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have a1 := rows_adj (mem_commonNbrs hc1).1
    have a3 := rows_adj (mem_commonNbrs hc2).2
    have a5 := rows_adj (mem_commonNbrs hc4).2
    rw [e2] at a3
    exact spE_no_apex hs s1 s2 s3 s4 hn a1 a3 a5

/-- **No long lifted path** (`NoLongLiftB₄`) for every sparse sub-contract, every even hub `2W + 6`. -/
theorem fanP_noLongLiftB4 {b d l : Bool} (hs : notSparse l d b = false) (W : ℕ) :
    (cfmap (cfFanP b d l W)).map.NoLongLiftB₄ (cfring (cfFanP b d l W)) (cfcontract (cfFanP b d l W)) :=
  noLongLiftB4_of_check (fanProg_isConfig _ (by omega)) (fanP_liftCheckB4 hs W)

theorem fanA_noLongLiftB4 (W : ℕ) :
    (cfmap (cfFanA W)).map.NoLongLiftB₄ (cfring (cfFanA W)) (cfcontract (cfFanA W)) :=
  fanP_noLongLiftB4 (b := true) (d := false) (l := false) rfl W
theorem fanB_noLongLiftB4 (W : ℕ) :
    (cfmap (cfFanB W)).map.NoLongLiftB₄ (cfring (cfFanB W)) (cfcontract (cfFanB W)) :=
  fanP_noLongLiftB4 (b := false) (d := false) (l := true) rfl W
theorem fanC_noLongLiftB4 (W : ℕ) :
    (cfmap (cfFanC W)).map.NoLongLiftB₄ (cfring (cfFanC W)) (cfcontract (cfFanC W)) :=
  fanP_noLongLiftB4 (b := false) (d := true) (l := false) rfl W

end FourColor

