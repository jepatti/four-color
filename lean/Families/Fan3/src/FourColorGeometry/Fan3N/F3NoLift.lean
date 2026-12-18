import FourColorGeometry.Fan3N.F3Darts
import Lean632.SparseCheck
import Lean632.LiftCheckB5

/-! # No long lifted path and sparseness for the n − 3 fan contract, every `n = m + 6`

The contract is a star round the hub of two-edge legs `hub – five – ring` (plus, for odd `n`,
the path `m + 5 – end five – 0`), so it has no simple path of five edges, and the only paths of
four edges run `ring – five – hub – five – ring`; no face touches the hub and two such ring
ends. -/

namespace FourColor

open _root_.List

theorem fan3_dart {m : ℕ} {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfFan3N m)) : SpS3 m d.2.1 d.2.2 := by
  obtain ⟨i, hi, hm, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  have hL : ctrmsize (cfFan3N m).prog = (ctr3E m).length := by
    rw [length_ctr3E, cfFan3N_prog, ctrmsize_fan3]
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add] at hm
  have hcp := cfFan3N_prog m
  have hb := ctrband_eq_band (fan3N (m + 6)) (range (m + 7)) (range' (m + 7) (m + 4))
    (singleMask (ctrmsize (cfFan3N m).prog) i) (RYH_fan3 _) (fan3N_isConfig _ (by omega)).2
    (by rw [range_append_range']; exact nodup_range) (by simp [cprsize_fan3])
    (by simp [cpksize_fan3]) (by rw [length_singleMask, hcp])
  rw [ctrE_fan3, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, range_append_range', length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  have hs := sp3_of_cc (mem_fan3CC.mp hm.2)
  rcases hbt with h | h <;> rcases hbh with h' | h'
  · exact absurd (h.symm.trans h') hne
  · rw [← h, ← h']; exact Or.inl hs
  · rw [← h, ← h']; exact Or.inr hs
  · exact absurd (h.symm.trans h') hne

/-- A ring face has at most one contract neighbour. -/
theorem sp_ring_unique3 {m x y z : ℕ} (hx : x < m + 7) (hy : SpS3 m x y) (hz : SpS3 m x z) :
    y = z := by
  unfold SpS3 Sp3 at hy hz
  split_hyp3 hy
  all_goals split_hyp3 hz
  all_goals omega

/-- Contract edges between kernel faces meet the hub. -/
theorem sp_kk3 {m x y : ℕ} (hx : m + 7 ≤ x) (hy : m + 7 ≤ y) (h : SpS3 m x y) :
    x = m + 7 ∨ y = m + 7 := by
  unfold SpS3 Sp3 at h
  split_hyp3 h
  all_goals omega

/-- Ring faces joined to the hub by a two-edge contract path. -/
theorem sp_foot3 {m x y : ℕ} (hx : x < m + 7) (h1 : SpS3 m x y) (h2 : SpS3 m y (m + 7))
    (hy : y ≠ m + 7) :
    x = 3 ∨ (6 ≤ x ∧ x ≤ m + 4 ∧ x % 2 = 0) ∨ (m % 2 = 0 ∧ x = m + 6) := by
  unfold SpS3 Sp3 at h1 h2
  split_hyp3 h1
  all_goals split_hyp3 h2
  all_goals omega

theorem hub_nbr3 {m c : ℕ} (h : Adj3 m c (m + 7)) : c ≤ 2 ∨ (m + 8 ≤ c ∧ c ≤ 2 * m + 10) := by
  rw [adj3_iff_fep] at h
  unfold FEP3 at h
  split_hyp3 h
  all_goals omega

theorem ring_nbr3 {m c x : ℕ} (hx : x < m + 7) (hc : c ≤ 2 ∨ m + 8 ≤ c) (h : Adj3 m c x) :
    (c ≤ 2 ∧ (x + 1 = c ∨ c + 1 = x ∨ (c = 0 ∧ x = m + 6))) ∨
    (c = m + 8 ∧ (x = m + 5 ∨ x = m + 6 ∨ x = 0)) ∨ (c = m + 9 ∧ x = 2) ∨
    (m + 9 ≤ c ∧ c ≤ 2 * m + 10 ∧ (x + m + 5 = c ∨ x + m + 6 = c)) := by
  rw [adj3_iff_fep] at h
  unfold FEP3 at h
  split_hyp3 h
  all_goals omega

theorem sp_no_path5_3 {m f1 f2 f3 f4 f5 f6 : ℕ} (h1 : SpS3 m f1 f2) (h2 : SpS3 m f2 f3)
    (h3 : SpS3 m f3 f4) (h4 : SpS3 m f4 f5) (h5 : SpS3 m f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : m + 7 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (sp_ring_unique3 (by omega) h1.symm h2)
  have k3 : m + 7 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (sp_ring_unique3 (by omega) h2.symm h3)
  have k4 : m + 7 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2.1 (sp_ring_unique3 (by omega) h3.symm h4)
  have k5 : m + 7 ≤ f5 := by
    by_contra h; exact hnd.2.2.2.1.2 (sp_ring_unique3 (by omega) h4.symm h5)
  have a := sp_kk3 k2 k3 h2
  have b := sp_kk3 k3 k4 h3
  have c := sp_kk3 k4 k5 h4
  omega

/-- No face touches the ends and the middle of a four-edge contract path. -/
theorem sp_no_apex3 {m f1 f2 f3 f4 f5 c : ℕ} (h1 : SpS3 m f1 f2) (h2 : SpS3 m f2 f3)
    (h3 : SpS3 m f3 f4) (h4 : SpS3 m f4 f5) (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : Adj3 m c f1) (a3 : Adj3 m c f3) (a5 : Adj3 m c f5) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : m + 7 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (sp_ring_unique3 (by omega) h1.symm h2)
  have k3 : m + 7 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (sp_ring_unique3 (by omega) h2.symm h3)
  have k4 : m + 7 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2 (sp_ring_unique3 (by omega) h3.symm h4)
  have hub : f3 = m + 7 := by
    have a := sp_kk3 k2 k3 h2; have b := sp_kk3 k3 k4 h3; omega
  subst hub
  have r1 : f1 < m + 7 := by
    by_contra h; have := sp_kk3 (by omega) k2 h1; omega
  have r5 : f5 < m + 7 := by
    by_contra h; have := sp_kk3 k4 (by omega) h4; omega
  have e1 := sp_foot3 r1 h1 h2 (by omega)
  have e5 := sp_foot3 r5 h4.symm h3.symm (by omega)
  have hc := hub_nbr3 a3
  have g1 := ring_nbr3 r1 (by omega) a1
  have g5 := ring_nbr3 r5 (by omega) a5
  omega

theorem no_loop3 {m x : ℕ} (h : Adj3 m x x) : False := by
  rw [adj3_iff_fep] at h
  unfold FEP3 at h
  split_hyp3 h
  all_goals omega

/-- Contract neighbours of a ring face. -/
theorem sp_ring3 {m x y : ℕ} (hx : x < m + 7) (h : SpS3 m x y) :
    (x = 3 ∧ y = m + 9) ∨ (6 ≤ x ∧ x ≤ m + 4 ∧ x % 2 = 0 ∧ y = x + m + 5) ∨
    (m % 2 = 0 ∧ x = m + 6 ∧ y = m + 8) ∨ (m % 2 = 1 ∧ (x = m + 5 ∨ x = 0) ∧ y = m + 8) := by
  unfold SpS3 Sp3 at h
  split_hyp3 h
  all_goals omega

/-- Contract neighbours of a kernel face. -/
theorem sp_kern3 {m x y : ℕ} (hx : m + 7 ≤ x) (h : SpS3 m x y) :
    (x = m + 7 ∧ (y = m + 9 ∨ (m % 2 = 0 ∧ y = m + 8) ∨
      (m + 11 ≤ y ∧ y < 2 * m + 10 ∧ (y - (m + 10)) % 2 = 1))) ∨
    (y = m + 7 ∧ (x = m + 9 ∨ (m % 2 = 0 ∧ x = m + 8) ∨
      (m + 11 ≤ x ∧ x < 2 * m + 10 ∧ (x - (m + 10)) % 2 = 1))) ∨ (y < m + 7) := by
  unfold SpS3 Sp3 at h
  split_hyp3 h
  all_goals omega

theorem ring_ring3 {m x y : ℕ} (hx : x < m + 7) (hy : y < m + 7) (h : Adj3 m x y) :
    x + 1 = y ∨ y + 1 = x ∨ (x = 0 ∧ y = m + 6) ∨ (y = 0 ∧ x = m + 6) := by
  rw [adj3_iff_fep] at h
  unfold FEP3 at h
  split_hyp3 h
  all_goals omega

/-- No triangle with two contract edges. -/
theorem sp_no_tri3 {m a b c : ℕ} (h1 : SpS3 m a b) (h2 : SpS3 m b c) (h3 : Adj3 m c a) : False := by
  by_cases hac : a = c
  · subst hac; exact no_loop3 h3
  by_cases hb : b < m + 7
  · exact hac (sp_ring_unique3 hb h1.symm h2)
  have ka := sp_kern3 (by omega) h1.symm
  have kc := sp_kern3 (by omega) h2
  rcases (by omega : a < m + 7 ∨ m + 7 ≤ a) with ra | ra <;>
    rcases (by omega : c < m + 7 ∨ m + 7 ≤ c) with rc | rc
  · have sa := sp_ring3 ra h1
    have sc := sp_ring3 rc h2.symm
    have g := ring_ring3 rc ra h3
    omega
  · have sa := sp_ring3 ra h1
    by_cases hc : c = m + 7
    · subst hc; have g := hub_nbr3 (adj3_symm h3); omega
    · have g := ring_nbr3 ra (by omega) h3; omega
  · have sc := sp_ring3 rc h2.symm
    by_cases ha : a = m + 7
    · subst ha; have g := hub_nbr3 h3; omega
    · have g := ring_nbr3 rc (by omega) (adj3_symm h3); omega
  · rw [adj3_iff_fep] at h3
    unfold FEP3 at h3
    split_hyp3 h3
    all_goals omega

theorem mem_commonNbrs3 {rows : List (List Bool)} {N t h c : ℕ} (hc : c ∈ commonNbrs rows N t h) :
    (rows.getD t []).getD c false = true ∧ (rows.getD h []).getD c false = true := by
  unfold commonNbrs at hc
  simp only [mem_filter, Bool.and_eq_true] at hc
  exact hc.2

/-- **The Near5 lift check passes for the n − 3 fan, every hub degree `m + 6`.** -/
theorem fan3_liftCheckB5 (m : ℕ) :
    liftCheckB5 (cfFan3N m) (adjRows (cfFan3N m).prog)
      (nearMatrix5 (cprsize (cfFan3N m).prog) (cprsize (cfFan3N m).prog + cpksize (cfFan3N m).prog)
        (adjRows (cfFan3N m).prog)) = true := by
  unfold liftCheckB5
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  rw [cfFan3N_prog, cprsize_fan3, cpksize_fan3, show m + 7 + (m + 4) = 2 * m + 11 by omega]
  constructor
  · apply liftOK5L_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
    have e1 := fan3_lk_eq l1; have e2 := fan3_lk_eq l2; have e3 := fan3_lk_eq l3
    have e4 := fan3_lk_eq l4
    have s1 := fan3_dart h1; have s2 := fan3_dart h2; have s3 := fan3_dart h3
    have s4 := fan3_dart h4; have s5 := fan3_dart h5
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
    exact sp_no_path5_3 s1 s2 s3 s4 s5 hn
  · apply apexOK_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
    apply apexFree_of
    intro c1 hc1 c2 hc2 c4 hc4 k12 k14
    have e1 := fan3_lk_eq l1; have e2 := fan3_lk_eq l2; have e3 := fan3_lk_eq l3
    have f12 := fan3_lk_eq k12; have f14 := fan3_lk_eq k14
    subst f12 f14
    have s1 := fan3_dart h1; have s2 := fan3_dart h2; have s3 := fan3_dart h3
    have s4 := fan3_dart h4
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have a1 := rows_adj3 (mem_commonNbrs3 hc1).1
    have a3 := rows_adj3 (mem_commonNbrs3 hc2).2
    have a5 := rows_adj3 (mem_commonNbrs3 hc4).2
    rw [e2] at a3
    exact sp_no_apex3 s1 s2 s3 s4 hn a1 a3 a5

/-- **No long lifted path, every n − 3 fan.** -/
theorem fan3_noLongLiftB5 (m : ℕ) :
    (cfmap (cfFan3N m)).map.NoLongLiftB₅ (cfring (cfFan3N m)) (cfcontract (cfFan3N m)) :=
  noLongLiftB5_of_check (fan3N_isConfig _ (by omega)) (fan3_liftCheckB5 m)

/-- **The n − 3 fan contract is sparse, every n.** -/
theorem fan3_sparse (m : ℕ) :
    (cfmap (cfFan3N m)).map.Sparse ((cfmap (cfFan3N m)).map.insertE (cfcontract (cfFan3N m))) := by
  refine sparse_of_check (fan3N_isConfig _ (by omega)) rfl ?_
  intro d₁ h1 d₂ h2 he
  have s1 := fan3_dart h1; have s2 := fan3_dart h2
  rw [he] at s1
  by_contra hb
  rw [Bool.not_eq_false] at hb
  exact sp_no_tri3 s1 s2 (rows_adj3 hb)

end FourColor

