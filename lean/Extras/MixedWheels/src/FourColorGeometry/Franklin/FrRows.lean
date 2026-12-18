import FourColorGeometry.Franklin.FrAdj
import FourColorGeometry.F7.F7Near

/-! # Franklin's wheel: adjacency rows, near ring pairs, radius two, embeddable, every `n = m + 5` -/

namespace FourColor

open _root_.List

theorem fr_range (m : ℕ) : range (3 * m + 14) = range (2 * m + 8) ++ range' (kn m 0) (m + 6) := by
  rw [show 3 * m + 14 = (2 * m + 8) + (m + 6) by omega, range_add]
  simp [range'_eq_map_range, add_comm]

/-- **The adjacency rows of Franklin's wheel**, in closed form from `frE`. -/
theorem adjRow_fr (m i : ℕ) : adjRow (frN m) i = (range (3 * m + 14)).map (nbr (frE m) (fun p => p == i)) := by
  have hR := cprsize_frN m
  have hK := cpksize_frN m
  have hmask : posMask (cprsize (frN m)) (cpksize (frN m)) i =
      ⟨(range (2 * m + 8)).map (fun p => p == i), (range' (kn m 0) (m + 6)).map (fun p => p == i)⟩ := by
    rw [posMask, hR, hK, singleMask_eq, show 2 * m + 8 + (m + 6) = 3 * m + 14 by omega, fr_range, map_append]
    simp
  have hnd : (range (2 * m + 8) ++ range' (kn m 0) (m + 6)).Nodup := by
    rw [← fr_range]; exact nodup_range
  rw [adjRow, hmask, cpadj_eq_nbr _ _ _ _ (RYH_frN m) hnd (by simp [hR]) (by simp [hK]),
    adjE_frN, fr_range, map_append]

theorem rows_adjF {m k p : ℕ} (h : ((adjRows (frN m)).getD k []).getD p false = true) : AdjF m p k := by
  unfold adjRows at h
  rw [getD_map_range] at h
  split_ifs at h with hk
  · rw [adjRow_fr, getD_map_range] at h
    split_ifs at h with hp
    · simpa [AdjF] using h
  · simp at h

theorem adjF_rows {m k p : ℕ} (hk : k < 3 * m + 14) (hp : p < 3 * m + 14) (h : AdjF m p k) :
    ((adjRows (frN m)).getD k []).getD p false = true := by
  unfold adjRows
  have hN : cprsize (frN m) + cpksize (frN m) = 3 * m + 14 := by
    rw [cprsize_frN, cpksize_frN]; omega
  rw [hN, getD_map_range, if_pos hk, adjRow_fr, getD_map_range, if_pos hp]
  simpa [AdjF] using h

/-- **Every two ring faces of Franklin's wheel are near** (inner distance at most four, via the hub). -/
theorem fr_ring_near (m p q : ℕ) (hp : p < 2 * m + 8) (hq : q < 2 * m + 8) :
    ((nearMatrix5 (2 * m + 8) (3 * m + 14) (adjRows (frN m))).getD p []).getD q false = true := by
  unfold nearMatrix5
  rw [getD_map_range, if_pos (by omega), getD_map_range, if_pos (by omega)]
  obtain ⟨f, f0, f1, fp, fH⟩ := ring_footF m p hp
  obtain ⟨g, g0, g1, gq, gH⟩ := ring_footF m q hq
  have n2 : ∀ {a b c : Bool}, b = true → (a || b || c) = true := fun h => by simp [h]
  unfold nearPair5 nearPair4
  exact n2 (dist4_intro f (kn m (m + 5)) g (by omg) (by omg) (by omg) (by omg) (by omg) (by omg)
    (adjF_rows (by omg) (by omg) (adjF_symm fp)) (adjF_rows (by omg) (by omg) (adjF_symm fH))
    (adjF_rows (by omg) (by omg) gH) (adjF_rows (by omg) (by omg) (adjF_symm gq)))

/-- So the lift link of Franklin's wheel is plain equality. -/
theorem fr_lk_eq {m h t : ℕ}
    (hl : liftLkA (2 * m + 8) (nearMatrix5 (2 * m + 8) (3 * m + 14) (adjRows (frN m))) h t = true) :
    h = t := by
  unfold liftLkA at hl
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  rcases hl with h | ⟨⟨hh, ht⟩, hM⟩
  · exact h
  · rw [fr_ring_near m h t hh ht] at hM; exact absurd hM (by simp)

theorem cfmask1_fr (m : ℕ) : cfmask1 (frN m) (m + 5) =
    ⟨(range (2 * m + 8)).map (fun p => p == kn m (m + 5)),
      (range' (kn m 0) (m + 6)).map (fun p => p == kn m (m + 5))⟩ := by
  rw [cfmask1, cprsize_frN, cpksize_frN]
  congr 1
  · symm; apply eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [mem_map, mem_range] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    simp; omg
  · rw [range'_eq_map_range, map_map]
    apply map_congr_left
    intro x _
    simp only [Function.comp]
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omg

/-- Every kernel face has a wheel neighbor adjacent to the hub. -/
theorem kernel_nbr_hubF (m x : ℕ) (h1 : kn m 0 ≤ x) (h2 : x < kn m 0 + (m + 6)) :
    ∃ y, kn m 0 ≤ y ∧ AdjF m x y ∧ AdjF m y (kn m (m + 5)) := by
  rcases (by omg : x = kn m (m + 5) ∨ x = kn m 0 ∨ (kn m 1 ≤ x ∧ x ≤ kn m (m + 4))) with rfl | rfl | h
  · exact ⟨kn m 0, by omg, by adjf, by adjf⟩
  · exact ⟨kn m 1, by omg, by adjf, by adjf⟩
  · refine ⟨x - 1, by omg, ?_, ?_⟩
    · apply adjF_iff.mpr; apply Or.inl
      simp only [FL, frHeadE, kn, mem_cons, not_mem_nil, or_false, Prod.mk.injEq] at *; omega
    · rcases (by omg : x = kn m 1 ∨ kn m 2 ≤ x) with rfl | h3
      · exact adjF_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omg⟩)))))
      · exact adjF_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omg, by omg, Or.inl rfl⟩)))))

/-- **Radius two of the kernel of Franklin's wheel, every n.** -/
theorem fr_radius2 (m : ℕ) : cpradius2 (frN m) (cpksize (frN m)) = true := by
  apply cpradius2_of_index _ (m + 5) _ _ (by rw [cpksize_frN]; omega)
  have hnd : (range (2 * m + 8) ++ range' (kn m 0) (m + 6)).Nodup := by
    rw [← fr_range]; exact nodup_range
  have hR := cprsize_frN m
  have hK := cpksize_frN m
  rw [cfmask1_fr]
  dsimp only
  rw [cpadj_eq_nbr _ _ _ _ (RYH_frN m) hnd (by simp [hR]) (by simp [hK]), adjE_frN]
  dsimp only
  set S1 := nbr (frE m) (fun p => p == kn m (m + 5)) with hS1
  set S2 : ℕ → Bool := fun x => decide (kn m 0 ≤ x) && S1 x with hS2
  have e1 : (range (2 * m + 8)).map (fun p => p == kn m (m + 5)) = (range (2 * m + 8)).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range] at hx
    have a : (x == kn m (m + 5)) = false := by simp; omg
    have b : decide (kn m 0 ≤ x) = false := by simp; omg
    simp only [hS2, a, b, Bool.false_and]
  have e2 : (range' (kn m 0) (m + 6)).map S1 = (range' (kn m 0) (m + 6)).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range'_1] at hx
    have b : decide (kn m 0 ≤ x) = true := by simp; omg
    simp only [hS2, b, Bool.true_and]
  rw [e1, e2, cpadj_eq_nbr _ _ _ _ (RYH_frN m) hnd (by simp [hR]) (by simp [hK]), adjE_frN]
  dsimp only
  rw [all_eq_true]
  intro b hb
  simp only [mem_map, mem_range'_1] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  obtain ⟨y, y1, hxy, hyh⟩ := kernel_nbr_hubF m x hx.1 hx.2
  show nbr (frE m) S2 x = true
  have hxy' : nbr (frE m) (fun p => p == y) x = true := hxy
  simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hxy' ⊢
  obtain ⟨e, he, h⟩ := hxy'
  have hy2 : S2 y = true := by
    simp only [hS2, hS1, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨y1, hyh⟩
  refine ⟨e, he, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by rw [h2]; exact hy2⟩
  · exact Or.inr ⟨h1, by rw [h2]; exact hy2⟩

/-- **Franklin's wheel is embeddable for every hub degree `m + 5`.** -/
theorem embeddable_frN (m : ℕ) : (cpmap (frN m)).map.Embeddable (cpmap (frN m)).cpring.reverse :=
  embeddable_of_ringAr (frN_isConfig m) (fr_ringAr m) (fr_radius2 m)

end FourColor
