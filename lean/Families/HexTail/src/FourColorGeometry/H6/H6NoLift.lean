import FourColorGeometry.H6.H6Darts
import Lean632.SparseCheck
import Lean632.LiftCheckB5X

/-! # No long lifted path and sparseness for the H6 contracts, every hub degree `j + 9`

Even hub (`j` odd, E2): the plain Near5 check `liftCheckB5` passes.  Odd hub (`j` even, O1):
the check passes with the hexagon `q3 = 2j + 19` exempt as an apex (`liftCheckB5X`); the
only apex is `q3` over the path `r_(4|6) – q0 – q1 – q2 – r_8`. -/

namespace FourColor

open _root_.List

/-- Split every disjunction in hypothesis `h` into separate goals. -/
macro "split_hyp" h:ident : tactic =>
  `(tactic| (revert $h:ident; simp only [or_imp, and_imp, forall_and]; and_intros <;> intros))

/-- Close a disjunctive goal by trying each disjunct with `omega`. -/
macro "pick" : tactic =>
  `(tactic| ((repeat' (first | (apply Or.inl; omega; done) | (apply Or.inr))) <;> omega))

/-- Ring neighbours of any face. -/
theorem ring_nbr6 {j c p : ℕ} (hp : p < j + 11) (h : Adj6 j c p) :
    (c < j + 11 ∧ (c + 1 = p ∨ p + 1 = c ∨ (c = 0 ∧ p = j + 10) ∨ (p = 0 ∧ c = j + 10))) ∨
    (c = j + 11 ∧ p ≤ 2) ∨ (c = j + 12 ∧ p = 0) ∨
    (j + 12 ≤ c ∧ c ≤ 2 * j + 12 ∧ (c + p = 2 * j + 23 ∨ c + p = 2 * j + 22)) ∨
    (c = 2 * j + 13 ∧ (p = 9 ∨ p = 10)) ∨ (c = 2 * j + 14 ∧ 2 ≤ p ∧ p ≤ 4) ∨
    (c = 2 * j + 15 ∧ p = 9) ∨ (c = 2 * j + 16 ∧ 4 ≤ p ∧ p ≤ 6) ∨
    (c = 2 * j + 18 ∧ (p = 8 ∨ p = 9)) ∨ (c = 2 * j + 19 ∧ 6 ≤ p ∧ p ≤ 8) := by
  lin_unfold at h
  split_hyp h
  all_goals pick

theorem q1_nbr6 {j x : ℕ} (h : Adj6 j x (2 * j + 17)) :
    x = 2 * j + 14 ∨ x = 2 * j + 15 ∨ x = 2 * j + 16 ∨ x = 2 * j + 18 ∨ x = 2 * j + 19 := by
  lin_unfold at h
  split_hyp h
  all_goals pick

/-- A ring face has at most one contract neighbour. -/
theorem sp_ring_unique6 {j x y z : ℕ} (hx : x < j + 11) (hy : SpS6 j x y) (hz : SpS6 j x z) :
    y = z := by
  unfold SpS6 Sp6 at hy hz
  split_hyp hy
  all_goals split_hyp hz
  all_goals omega

/-- Contract edges of a ring face. -/
theorem sp_ring6 {j x y : ℕ} (hx : x < j + 11) (h : SpS6 j x y) :
    (x = 1 ∧ y = j + 11) ∨ (11 ≤ x ∧ x ≤ j + 10 ∧ (x + j) % 2 = 0 ∧ x + y = 2 * j + 23) ∨
    (j % 2 = 0 ∧ x = 10 ∧ y = 2 * j + 13) ∨ (j % 2 = 0 ∧ x = 4 ∧ y = 2 * j + 16) ∨
    (j % 2 = 0 ∧ x = 6 ∧ y = 2 * j + 16) ∨ (j % 2 = 0 ∧ x = 8 ∧ y = 2 * j + 18) ∨
    (j % 2 = 1 ∧ x = 9 ∧ y = 2 * j + 15) ∨ (j % 2 = 1 ∧ x = 5 ∧ y = 2 * j + 16) ∨
    (j % 2 = 1 ∧ x = 7 ∧ y = 2 * j + 19) := by
  unfold SpS6 Sp6 at h
  split_hyp h
  all_goals pick

/-- Contract edges between kernel faces: spokes at the hub, or (odd hub) `q0 – q1 – q2`. -/
theorem sp_kk6 {j x y : ℕ} (hx : j + 11 ≤ x) (hy : j + 11 ≤ y) (h : SpS6 j x y) :
    (x = 2 * j + 14 ∧ y ≠ 2 * j + 14 ∧ y ≠ 2 * j + 17 ∧ y ≠ 2 * j + 18 ∧ y ≠ 2 * j + 19 ∧
      (y = 2 * j + 16 → j % 2 = 1)) ∨
    (y = 2 * j + 14 ∧ x ≠ 2 * j + 14 ∧ x ≠ 2 * j + 17 ∧ x ≠ 2 * j + 18 ∧ x ≠ 2 * j + 19 ∧
      (x = 2 * j + 16 → j % 2 = 1)) ∨
    (j % 2 = 0 ∧ x = 2 * j + 16 ∧ y = 2 * j + 17) ∨ (j % 2 = 0 ∧ x = 2 * j + 17 ∧ y = 2 * j + 16) ∨
    (j % 2 = 0 ∧ x = 2 * j + 17 ∧ y = 2 * j + 18) ∨ (j % 2 = 0 ∧ x = 2 * j + 18 ∧ y = 2 * j + 17) := by
  unfold SpS6 Sp6 at h
  split_hyp h
  all_goals pick

/-- Feet of the hub's legs. -/
theorem sp_hubfoot6 {j x y : ℕ} (hx : x < j + 11) (h1 : SpS6 j x y) (h2 : SpS6 j y (2 * j + 14)) :
    x = 1 ∨ (11 ≤ x ∧ x ≤ j + 10 ∧ (x + j) % 2 = 0) ∨ (j % 2 = 0 ∧ x = 10) ∨
      (j % 2 = 1 ∧ x = 9) ∨ (j % 2 = 1 ∧ x = 5) := by
  have e := sp_ring6 hx h1
  unfold SpS6 Sp6 at h2
  split_hyp e
  all_goals split_hyp h2
  all_goals pick

/-- The contract forest has no path of five edges. -/
theorem sp_no_path5_6 {j f1 f2 f3 f4 f5 f6 : ℕ} (h1 : SpS6 j f1 f2) (h2 : SpS6 j f2 f3)
    (h3 : SpS6 j f3 f4) (h4 : SpS6 j f4 f5) (h5 : SpS6 j f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : j + 11 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (sp_ring_unique6 (by omega) h1.symm h2)
  have k3 : j + 11 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (sp_ring_unique6 (by omega) h2.symm h3)
  have k4 : j + 11 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2.1 (sp_ring_unique6 (by omega) h3.symm h4)
  have k5 : j + 11 ≤ f5 := by
    by_contra h; exact hnd.2.2.2.1.2 (sp_ring_unique6 (by omega) h4.symm h5)
  have a := sp_kk6 k2 k3 h2
  have b := sp_kk6 k3 k4 h3
  have c := sp_kk6 k4 k5 h4
  obtain ⟨n1, n2, n3, n4, n5⟩ := hnd
  clear h1 h2 h3 h4 h5 n1 n5
  split_hyp a
  all_goals split_hyp b
  all_goals split_hyp c
  all_goals omega

/-- A neighbour of the hub touches at most one foot of a hub leg. -/
theorem hub_two_feet6 {j c p q : ℕ} (hc : Adj6 j c (2 * j + 14)) (hp : p < j + 11) (hq : q < j + 11)
    (hpq : p ≠ q) (ap : Adj6 j c p) (aq : Adj6 j c q)
    (fp : p = 1 ∨ (11 ≤ p ∧ p ≤ j + 10 ∧ (p + j) % 2 = 0) ∨ (j % 2 = 0 ∧ p = 10) ∨
      (j % 2 = 1 ∧ p = 9) ∨ (j % 2 = 1 ∧ p = 5))
    (fq : q = 1 ∨ (11 ≤ q ∧ q ≤ j + 10 ∧ (q + j) % 2 = 0) ∨ (j % 2 = 0 ∧ q = 10) ∨
      (j % 2 = 1 ∧ q = 9) ∨ (j % 2 = 1 ∧ q = 5)) : False := by
  have g := hub_nbr6 hc
  have gp := ring_nbr6 hp ap
  have gq := ring_nbr6 hq aq
  clear hc ap aq
  split_hyp gp
  all_goals split_hyp gq
  all_goals omega

set_option maxHeartbeats 4000000 in
/-- No face other than `q3` is adjacent to both ends and the middle of a four-edge contract path;
`q3` only matters for an odd hub. -/
theorem sp_no_apex6 {j f1 f2 f3 f4 f5 c : ℕ} (hc : j % 2 = 0 → c ≠ 2 * j + 19)
    (h1 : SpS6 j f1 f2) (h2 : SpS6 j f2 f3) (h3 : SpS6 j f3 f4) (h4 : SpS6 j f4 f5)
    (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : Adj6 j c f1) (a3 : Adj6 j c f3) (a5 : Adj6 j c f5) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : j + 11 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (sp_ring_unique6 (by omega) h1.symm h2)
  have k3 : j + 11 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (sp_ring_unique6 (by omega) h2.symm h3)
  have k4 : j + 11 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2 (sp_ring_unique6 (by omega) h3.symm h4)
  have a := sp_kk6 k2 k3 h2
  have b := sp_kk6 k3 k4 h3
  have r1 : f1 < j + 11 := by
    by_contra h; have := sp_kk6 (by omega) k2 h1
    have n := hnd.1
    have n' := hnd.2.1
    clear h1 h2 h3 h4 a1 a3 a5 hc hnd
    split_hyp this <;> split_hyp a <;> split_hyp b <;> omega
  have r5 : f5 < j + 11 := by
    by_contra h; have := sp_kk6 k4 (by omega) h4
    have n := hnd.2.1
    have n' := hnd.2.2.1
    clear h1 h2 h3 h4 a1 a3 a5 hc hnd
    split_hyp this <;> split_hyp a <;> split_hyp b <;> omega
  have hf : f3 = 2 * j + 14 ∨ (j % 2 = 0 ∧ f3 = 2 * j + 17 ∧
      ((f2 = 2 * j + 16 ∧ f4 = 2 * j + 18) ∨ (f2 = 2 * j + 18 ∧ f4 = 2 * j + 16))) := by
    have n := hnd.2.1.2.1
    clear h1 h2 h3 h4 a1 a3 a5 hc hnd
    split_hyp a <;> split_hyp b <;> pick
  rcases hf with hf | ⟨hj, hf, hq⟩
  · subst hf
    exact hub_two_feet6 a3 r1 r5 hnd.1.2.2.2 a1 a5
      (sp_hubfoot6 r1 h1 h2) (sp_hubfoot6 r5 h4.symm h3.symm)
  · subst hf
    have g3 := q1_nbr6 a3
    have e1 := sp_ring6 r1 h1
    have e5 := sp_ring6 r5 h4.symm
    have g1 := ring_nbr6 r1 a1
    have g5 := ring_nbr6 r5 a5
    have hc' := hc hj
    clear h1 h2 h3 h4 a b a1 a3 a5 hnd hc
    split_hyp e1
    all_goals split_hyp e5
    all_goals split_hyp g1
    all_goals split_hyp g5
    all_goals omega

set_option maxHeartbeats 8000000 in
/-- Two consecutive contract edges never close a triangle (and no face touches itself). -/
theorem sp_no_tri6 {j a b c : ℕ} (h1 : SpS6 j a b) (h2 : SpS6 j b c) (h3 : Adj6 j c a) : False := by
  unfold SpS6 Sp6 at h1 h2
  split_hyp h1
  all_goals split_hyp h2
  all_goals first | omega | skip
  all_goals (lin_unfold at h3; split_hyp h3)
  all_goals omega

end FourColor
