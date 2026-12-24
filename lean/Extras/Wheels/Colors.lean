module

public import Wheels.Contract
public import Fam.Chains

@[expose] public section

/-!
# Ring colors that extend to a wheel

The wheel is given by the list `w` of the sizes of the hub's neighbors, in order (`ofSizes`). `Fits` colors the neighbors one after the other
while it reads the colors of the ring, and `good_of_extends` turns this into a coloring of the configuration.
-/

namespace Wheels

open Fam Fam.Color
open FCT.Dred (Conf get)

/-- the numbers of ring edges at the neighbors: 1 for a pentagon, 2 for a hexagon -/
def edges (w : List ℕ) : List ℕ := w.map (· - 4)

/-- **The hub whose neighbors have the sizes `w`.** -/
def ofSizes (w : List ℕ) : Wheel where
  n := w.length
  r := (edges w).sum
  st i := ((edges w).take i).sum
  ow q := Nat.findGreatest (fun i => ((edges w).take i).sum ≤ q) (w.length - 1)

theorem take_succ_sum (l : List ℕ) {i : ℕ} (hi : i < l.length) : (l.take (i + 1)).sum = (l.take i).sum + l.getD i 0 := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]; simp

theorem ok_ofSizes {w : List ℕ} (h3 : 3 ≤ w.length) (h5 : ∀ x ∈ w, 5 ≤ x) : (ofSizes w).Ok := by
  have hl : (edges w).length = w.length := by simp [edges]
  have pos : ∀ i < w.length, 1 ≤ (edges w).getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [edges, List.getElem_map]
    have := h5 _ (List.getElem_mem hi); omega
  have lt : ∀ i < w.length, ((edges w).take i).sum < ((edges w).take (i + 1)).sum := fun i hi => by
    rw [take_succ_sum _ (by omega)]; have := pos i hi; omega
  have full : ((edges w).take w.length).sum = (edges w).sum := by rw [List.take_of_length_le (by omega)]
  refine ⟨h3, by simp [ofSizes], full, lt, fun q hq => ?_⟩
  have a : (ofSizes w).ow q ≤ w.length - 1 := Nat.findGreatest_le _
  refine ⟨show (ofSizes w).ow q < w.length by omega, Nat.findGreatest_spec (P := fun i => ((edges w).take i).sum ≤ q) (Nat.zero_le _) (by simp), ?_⟩
  by_cases e : (ofSizes w).ow q = w.length - 1
  · show q < ((edges w).take _).sum
    rw [e, Nat.sub_add_cancel (by omega), full]; exact hq
  · exact not_le.1 (Nat.findGreatest_is_greatest (P := fun i => ((edges w).take i).sum ≤ q) (Nat.lt_succ_self _) (by
      change (ofSizes w).ow q + 1 ≤ _; omega))

namespace Wheel

variable {W : Wheel} (h : W.Ok)
include h

/-- colors of the ring, of the neighbors (`s`) and of the hub (`a`) that differ along all edges -/
theorem good_of {v : List ℕ} {s : ℕ → ℕ} {a : ℕ} (hv : v.length = W.r) (h4 : ∀ d ∈ v, d < 4) (hs : ∀ i, s i < 4) (ha : a < 4)
    (h1 : ∀ i < W.n, s i ≠ a ∧ s i ≠ s (W.sc i)) (h2 : ∀ q < W.r, s (W.ow q) ≠ get v q ∧ s (W.ow q) ≠ get v (W.wr (q + 1))) :
    W.conf.Good v := by
  have hr := r3 h
  let κ : ℕ → ℕ := fun f => if f < W.r then get v f else if f < W.r + W.n then s (f - W.r) else a
  have k1 : ∀ q < W.r, κ q = get v q := fun q hq => ite_eq_left hq
  have k2 : ∀ i < W.n, κ (W.r + i) = s i := fun i hi => by
    simp only [κ]; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have k3 : κ (W.r + W.n) = a := by simp only [κ]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have key : ∀ d, W.In d → W.E d ≠ d → W.F d ≠ W.F (W.E d) ∧ κ (W.F d) ≠ κ (W.F (W.E d)) := by
    have sym : ∀ d, W.In d → (W.F (W.E d) ≠ W.F (W.E (W.E d)) ∧ κ (W.F (W.E d)) ≠ κ (W.F (W.E (W.E d)))) →
        W.F d ≠ W.F (W.E d) ∧ κ (W.F d) ≠ κ (W.F (W.E d)) := fun d hd h' => by rw [E_E h hd] at h'; exact ⟨h'.1.symm, h'.2.symm⟩
    have n1 : ∀ i < W.n, W.F (.h i 1) ≠ W.F (W.E (.h i 1)) ∧ κ (W.F (.h i 1)) ≠ κ (W.F (W.E (.h i 1))) := fun i hi => by
      simp only [E, F, k2 i hi, k3]; exact ⟨by omega, (h1 i hi).1⟩
    have n2 : ∀ i < W.n, W.F (.h i 2) ≠ W.F (W.E (.h i 2)) ∧ κ (W.F (.h i 2)) ≠ κ (W.F (W.E (.h i 2))) := fun i hi => by
      simp only [E, F, k2 i hi, k2 _ (sc_lt h hi)]
      refine ⟨fun e => ?_, (h1 i hi).2.symm⟩
      unfold sc at e; have := h.n3; split_ifs at e <;> omega
    have n3 : ∀ q < W.r, W.F (.p q 1) ≠ W.F (W.E (.p q 1)) ∧ κ (W.F (.p q 1)) ≠ κ (W.F (W.E (.p q 1))) := fun q hq => by
      rw [F_E_p1 h hq, k2 _ (h.ow q hq).1]; simp only [F, k1 q hq]; exact ⟨by omega, (h2 q hq).1.symm⟩
    have n4 : ∀ i < W.n, W.F (.c i 2) ≠ W.F (W.E (.c i 2)) ∧ κ (W.F (.c i 2)) ≠ κ (W.F (W.E (.c i 2))) := fun i hi => by
      have hq := st_lt h (sc_lt h hi)
      have hl := h.lt i hi; have hle := st_le h (show i + 1 ≤ W.n by omega)
      simp only [E, F, ow_last h hi, k2 i hi, wr_st h hi, k1 _ hq]
      refine ⟨by omega, ?_⟩
      have := (h2 (W.st (i + 1) - 1) (by omega)).2
      rw [ow_last h hi, Nat.sub_add_cancel (by omega), wr_st h hi] at this; exact this.symm
    intro d hd hne
    rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨g1, g2⟩ := hd <;> interval_cases s
    · exact sym _ ⟨g1, g2⟩ (n1 _ (sc_lt h g1))
    · exact n1 i g1
    · exact n2 i g1
    · refine sym _ ⟨g1, g2⟩ ?_; simp only [E, wr_st h g1]; exact n3 _ (st_lt h (sc_lt h g1))
    · exact sym _ ⟨g1, g2⟩ (n2 i g1)
    · exact n4 i g1
    · refine sym _ ⟨g1, g2⟩ ?_
      have := in_E h (d := .p q 0) ⟨g1, g2⟩
      simp only [E] at this ⊢
      split_ifs at this ⊢ with e
      · exact n4 _ this.1
      · exact n3 _ this.1
    · exact n3 q g1
    · exact absurd rfl hne
  refine ⟨(List.range (W.r + W.n + 1)).map κ, by simp, fun d hd => ?_, fun i hi => ?_, fun pq hpq hlt => ?_⟩
  · obtain ⟨f, -, rfl⟩ := List.mem_map.1 hd
    simp only [κ]; split_ifs
    · exact Fam.get_lt h4 f
    · exact hs _
    · exact ha
  · rw [hv] at hi; rw [FCT.Dred.get_map_range _ (by omega), k1 i hi]
  · simp only [Conf.pairs, List.mem_map, List.mem_filter, List.mem_range] at hpq
    obtain ⟨y, ⟨hy, hin⟩, rfl⟩ := hpq
    obtain ⟨d, hd, rfl⟩ := exists_dart hy
    obtain ⟨g1, g2⟩ := key d hd ((inner_iff h hd).1 hin)
    have l1 := F_lt h hd; have l2 := F_lt h (in_E h hd)
    simp only [eC_eq hd, face_eq hd, face_eq (in_E h hd)]
    rw [FCT.Dred.get_map_range _ (by omega), FCT.Dred.get_map_range _ (by omega)]
    refine ⟨by omega, ?_⟩
    rcases Nat.lt_or_ge (W.F d) (W.F (W.E d)) with hl | hl
    · rw [min_eq_left hl.le, max_eq_right hl.le]; exact g2
    · rw [min_eq_right hl, max_eq_left hl]; exact g2.symm

end Wheel

/-- `Fits h ds p c z q`: the neighbors with `ds` ring edges can be colored one after the other. `h` is the hub's color, `p` that of the
neighbor before, `c` that of the ring face where they begin, `z` are the ring colors after it, and `q` is the last neighbor's color. -/
def Fits (h : Color) : List ℕ → Color → Color → List Color → Color → Prop
  | [], p, _, z, q => z = [] ∧ q = p
  | k :: ds, p, c, z, q => ∃ s, s ≠ h ∧ s ≠ p ∧ s ≠ c ∧ (∀ x ∈ z.take k, s ≠ x) ∧ k ≤ z.length ∧ Fits h ds s (z.getD (k - 1) 0) (z.drop k) q

/-- the ring colors `z` extend to the wheel -/
def Extends (ds : List ℕ) : List Color → Prop
  | [] => False
  | c :: z => ∃ h p, p ≠ h ∧ Fits h ds p c (z ++ [c]) p

theorem fits_index {h : Color} : ∀ {ds : List ℕ} {p c : Color} {z : List Color} {q : Color}, (∀ k ∈ ds, 1 ≤ k) → Fits h ds p c z q →
    ∃ s : ℕ → Color, z.length = ds.sum ∧ (∀ i < ds.length, s i ≠ h ∧ ∀ j ≤ ds.getD i 0, s i ≠ (c :: z).getD ((ds.take i).sum + j) 0) ∧
      (∀ i, i + 1 < ds.length → s i ≠ s (i + 1)) ∧ (ds ≠ [] → s 0 ≠ p ∧ s (ds.length - 1) = q)
  | [], p, c, z, q, _, ⟨h1, _⟩ => ⟨fun _ => 0, by simp [h1], by simp, by simp, by simp⟩
  | k :: ds, p, c, z, q, hk, ⟨s0, a1, a2, a3, a4, a5, a6⟩ => by
    have k1 : 1 ≤ k := hk k (by simp)
    obtain ⟨s, b1, b2, b3, b4⟩ := fits_index (fun k hk' => hk k (by simp [hk'])) a6
    refine ⟨fun i => Nat.casesOn i s0 s, by simp at b1 ⊢; omega, fun i hi => ?_, fun i hi => ?_, fun _ => ⟨a2, ?_⟩⟩
    · obtain _ | i := i
      · refine ⟨a1, fun j hj => ?_⟩
        simp only [List.take_zero, List.sum_nil, Nat.zero_add]
        obtain _ | j := j
        · exact a3
        · have hj : j + 1 ≤ k := hj
          simp only [List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by omega)]
          refine a4 _ (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
      · obtain ⟨c1, c2⟩ := b2 i (by simpa using hi)
        refine ⟨c1, fun j hj => ?_⟩
        have := c2 j (by simpa using hj)
        convert this using 1
        simp only [List.take_succ_cons, List.sum_cons]
        rcases Nat.eq_zero_or_pos ((ds.take i).sum + j) with e | e
        · rw [show k + (ds.take i).sum + j = k - 1 + 1 by omega, e]; simp
        · obtain ⟨m, hm⟩ : ∃ m, (ds.take i).sum + j = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos e).symm⟩
          rw [show k + (ds.take i).sum + j = k + m + 1 by omega, hm]
          simp [List.getD_eq_getElem?_getD]
    · obtain _ | i := i
      · have : ds ≠ [] := by rintro rfl; simp at hi
        exact (b4 this).1.symm
      · exact b3 i (by simpa using hi)
    · obtain _ | ⟨k', ds'⟩ := ds
      · exact a6.2.symm
      · exact (b4 (by simp)).2

/-- **Ring colors that fit extend to the configuration.** -/
theorem good_of_extends {w : List ℕ} (h3 : 3 ≤ w.length) (h5 : ∀ x ∈ w, 5 ≤ x) {z : List Color} (hz : Extends (edges w) z) :
    (ofSizes w).conf.Good (z.map num) := by
  obtain _ | ⟨c, z⟩ := z
  · exact hz.elim
  have ok := ok_ofSizes h3 h5
  obtain ⟨a, p, hp, hf⟩ := hz
  have hl : (edges w).length = w.length := by simp [edges]
  obtain ⟨s, b1, b2, b3, b4⟩ := fits_index (fun k hk => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk; have := h5 x hx; omega) hf
  obtain ⟨b4, b5⟩ := b4 (by intro e; rw [e] at hl; simp at hl; omega)
  have b1 : z.length + 1 = (ofSizes w).r := (by simpa using b1 : z.length + 1 = (edges w).sum)
  have ne : ∀ {x y : Color}, x ≠ y → num x ≠ num y := fun h e => h (by revert e; revert h; cases ‹Color› <;> cases ‹Color› <;> decide)
  have gt : ∀ q, q < (ofSizes w).r → get ((c :: z).map num) q = num ((c :: (z ++ [c])).getD q 0) := fun q hq => by
    unfold FCT.Dred.get
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
    congr 1
    obtain _ | q := q
    · rfl
    · have hz : q < z.length := by omega
      simp [List.getElem_append_left hz]
  refine Wheel.good_of ok (s := fun i => num (s i)) (a := num a) (by simpa using b1) (by simp; exact ⟨by cases c <;> decide, fun x _ => by cases x <;> decide⟩)
    (fun i => by generalize s i = x; cases x <;> decide) (by cases a <;> decide) (fun i hi => ⟨ne (b2 i (by rw [hl]; exact hi)).1, ne ?_⟩) (fun q hq => ?_)
  · have hi : i < w.length := hi
    unfold Wheel.sc
    split_ifs with e
    · have e : i + 1 = w.length := e
      rw [show i = (edges w).length - 1 by omega, b5]; exact b4.symm
    · have e : i + 1 ≠ w.length := e
      exact b3 i (by omega)
  · obtain ⟨o1, o2, o3⟩ := ok.ow q hq
    have o1 : (ofSizes w).ow q < w.length := o1
    have hd : (ofSizes w).st ((ofSizes w).ow q + 1) = (ofSizes w).st ((ofSizes w).ow q) + (edges w).getD ((ofSizes w).ow q) 0 := take_succ_sum _ (by omega)
    obtain ⟨-, g⟩ := b2 _ (by rw [hl]; exact o1)
    have g1 := g (q - (ofSizes w).st ((ofSizes w).ow q)) (by omega)
    have g2 := g (q + 1 - (ofSizes w).st ((ofSizes w).ow q)) (by omega)
    change _ ≠ (c :: (z ++ [c])).getD ((ofSizes w).st _ + _) 0 at g1 g2
    rw [show ∀ a, a ≤ q → a + (q - a) = q by intro a h; omega] at g1
    · rw [show ∀ a, a ≤ q → a + (q + 1 - a) = q + 1 by intro a h; omega] at g2
      · refine ⟨by rw [gt q hq]; exact ne g1, ?_⟩
        by_cases e : q + 1 = (ofSizes w).r
        · rw [show (ofSizes w).wr (q + 1) = 0 from ite_eq_left e, gt 0 (by omega)]
          rw [show q + 1 = z.length + 1 by omega] at g2
          refine ne (by simpa using g2)
        · rw [show (ofSizes w).wr (q + 1) = q + 1 from ite_eq_right e, gt _ (by omega)]; exact ne g2
      · exact o2
    · exact o2

end Wheels
