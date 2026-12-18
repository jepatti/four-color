import FourColorGeometry.F7.F7Darts
import Lean632.SparseCheck

/-! # No long lifted path and sparseness for the F7 contract, every odd n

`f7_noLongLiftB5`: the Near5 safety condition `NoLongLiftB₅` holds for `cfF7 U` (hub degree
`2U + 9`) for every `U`; `f7_sparse`: its contract is sparse. -/

namespace FourColor

open _root_.List

/-- A ring face has at most one contract neighbour. -/
theorem sp_ring_unique7 {j x y z : ℕ} (hx : x < j + 11) (hy : SpS7 j x y) (hz : SpS7 j x z) :
    y = z := by
  unfold SpS7 Sp7 at hy hz; omega

/-- Contract edges between kernel faces: hub to a five, or `v1 – S`. -/
theorem sp_kk7 {j x y : ℕ} (hx : j + 11 ≤ x) (hy : j + 11 ≤ y) (h : SpS7 j x y) :
    (x = j + 13 ∧ y ≤ 2 * j + 15 ∧ y ≠ j + 13) ∨ (y = j + 13 ∧ x ≤ 2 * j + 15 ∧ x ≠ j + 13) ∨
      (x = 2 * j + 16 ∧ y = 2 * j + 17) ∨ (x = 2 * j + 17 ∧ y = 2 * j + 16) := by
  unfold SpS7 Sp7 at h; omega

/-- A ring face joined to a five is a foot: odd and at most `j + 4`. -/
theorem sp_foot7 {j x y : ℕ} (hj : j % 2 = 1) (hx : x < j + 11) (h : SpS7 j x y)
    (hy : y ≤ 2 * j + 15) : x % 2 = 1 ∧ x ≤ j + 4 := by
  unfold SpS7 Sp7 at h; omega

/-- The contract forest has no path of five edges. -/
theorem sp_no_path5_7 {j f1 f2 f3 f4 f5 f6 : ℕ} (h1 : SpS7 j f1 f2) (h2 : SpS7 j f2 f3)
    (h3 : SpS7 j f3 f4) (h4 : SpS7 j f4 f5) (h5 : SpS7 j f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : j + 11 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (sp_ring_unique7 (by omega) h1.symm h2)
  have k3 : j + 11 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (sp_ring_unique7 (by omega) h2.symm h3)
  have k4 : j + 11 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2.1 (sp_ring_unique7 (by omega) h3.symm h4)
  have k5 : j + 11 ≤ f5 := by
    by_contra h; exact hnd.2.2.2.1.2 (sp_ring_unique7 (by omega) h4.symm h5)
  have a := sp_kk7 k2 k3 h2
  have b := sp_kk7 k3 k4 h3
  have c := sp_kk7 k4 k5 h4
  omega

/-- No face is adjacent to both ends and the middle of a four-edge contract path. -/
theorem sp_no_apex7 {j f1 f2 f3 f4 f5 c : ℕ} (hj : j % 2 = 1) (h1 : SpS7 j f1 f2)
    (h2 : SpS7 j f2 f3) (h3 : SpS7 j f3 f4) (h4 : SpS7 j f4 f5) (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : Adj7 j c f1) (a3 : Adj7 j c f3) (a5 : Adj7 j c f5) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : j + 11 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (sp_ring_unique7 (by omega) h1.symm h2)
  have k3 : j + 11 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (sp_ring_unique7 (by omega) h2.symm h3)
  have k4 : j + 11 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2 (sp_ring_unique7 (by omega) h3.symm h4)
  have a := sp_kk7 k2 k3 h2
  have b := sp_kk7 k3 k4 h3
  have hub : f3 = j + 13 := by omega
  subst hub
  have r1 : f1 < j + 11 := by
    by_contra h; have := sp_kk7 (by omega) k2 h1; omega
  have r5 : f5 < j + 11 := by
    by_contra h; have := sp_kk7 k4 (by omega) h4; omega
  have e1 := sp_foot7 hj r1 h1 (by omega)
  have e5 := sp_foot7 hj r5 h4.symm (by omega)
  have g1 := hub_nbr_feet a3 a1 e1.2
  have g5 := hub_nbr_feet a3 a5 e5.2
  omega

set_option maxHeartbeats 4000000 in
/-- Two consecutive contract edges never close a triangle (and no face touches itself). -/
theorem sp_no_tri7 {j a b c : ℕ} (hj : j % 2 = 1) (h1 : SpS7 j a b) (h2 : SpS7 j b c)
    (h3 : Adj7 j c a) : False := by
  have hne : a ≠ c := fun h => no_loop7 (h ▸ h3)
  unfold SpS7 Sp7 at h1 h2
  rcases h1 with (h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1) | (h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1) <;>
    rcases h2 with (h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2) | (h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2) <;>
    first
      | omega
      | (fep_unfold at h3
         rcases h3 with (h | ⟨t, ht, b', hb, h⟩ | ⟨b', hb, h⟩) | (h | ⟨t, ht, b', hb, h⟩ | ⟨b', hb, h⟩) <;>
           omega)

/-- **The Near5 lift check passes for F7, every hub size `2U + 9`.** -/
theorem f7_liftCheckB5 (U : ℕ) :
    liftCheckB5 (cfF7 U) (adjRows (cfF7 U).prog)
      (nearMatrix5 (cprsize (cfF7 U).prog) (cprsize (cfF7 U).prog + cpksize (cfF7 U).prog)
        (adjRows (cfF7 U).prog)) = true := by
  have hj : (2 * U + 1) % 2 = 1 := by omega
  unfold liftCheckB5
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  rw [cfF7_prog, cprsize_f7, cpksize_f7,
    show 2 * U + 1 + 11 + (2 * U + 1 + 8) = 2 * (2 * U + 1) + 19 by omega]
  constructor
  · apply liftOK5L_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
    have e1 := f7_lk_eq l1; have e2 := f7_lk_eq l2; have e3 := f7_lk_eq l3; have e4 := f7_lk_eq l4
    have s1 := f7_dart h1; have s2 := f7_dart h2; have s3 := f7_dart h3; have s4 := f7_dart h4
    have s5 := f7_dart h5
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
    exact sp_no_path5_7 s1 s2 s3 s4 s5 hn
  · apply apexOK_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
    apply apexFree_of
    intro c1 hc1 c2 hc2 c4 hc4 k12 k14
    have e1 := f7_lk_eq l1; have e2 := f7_lk_eq l2; have e3 := f7_lk_eq l3
    have f12 := f7_lk_eq k12; have f14 := f7_lk_eq k14
    subst f12 f14
    have s1 := f7_dart h1; have s2 := f7_dart h2; have s3 := f7_dart h3; have s4 := f7_dart h4
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have a1 := rows_adj7 (mem_commonNbrs hc1).1
    have a3 := rows_adj7 (mem_commonNbrs hc2).2
    have a5 := rows_adj7 (mem_commonNbrs hc4).2
    rw [e2] at a3
    exact sp_no_apex7 hj s1 s2 s3 s4 hn a1 a3 a5

/-- **No long lifted path, every odd F7** (`NoLongLiftB₅`, hub degree `2U + 9`). -/
theorem f7_noLongLiftB5 (U : ℕ) :
    (cfmap (cfF7 U)).map.NoLongLiftB₅ (cfring (cfF7 U)) (cfcontract (cfF7 U)) :=
  noLongLiftB5_of_check (f7Prog_isConfig _) (f7_liftCheckB5 U)

/-- **The F7 contract is sparse, every odd n.** -/
theorem f7_sparse (U : ℕ) :
    (cfmap (cfF7 U)).map.Sparse ((cfmap (cfF7 U)).map.insertE (cfcontract (cfF7 U))) := by
  refine sparse_of_check (f7Prog_isConfig _) rfl ?_
  intro d₁ h1 d₂ h2 he
  have s1 := f7_dart h1; have s2 := f7_dart h2
  rw [he] at s1
  by_contra hb
  rw [Bool.not_eq_false] at hb
  exact sp_no_tri7 (by omega) s1 s2 (rows_adj7 hb)

end FourColor

