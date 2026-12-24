module

public import FranklinWheel.Ring
public import FranklinWheel.MergeKit

@[expose] public section

/-!
# Merging the hub, the even wheel faces and the odd ring faces

Delete every edge between two of the merged regions (`inMReg`): the hub, the wheel faces `i`
with `i` even and `i ≤ n - 2`, and the odd ring faces. The result `G.merge WheelKeep` is a smaller
planar bridgeless plain precubic map, so a minimal counterexample colors it. Read on the kept
darts, that coloring `κ` is constant along faces where the face keeps going (`K1`) and across a
deleted edge (`K2`).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace FCT

open Equiv Function

universe u

namespace Map

variable {D : Type u} (G : Map D)

/-- Darts on a merged region. -/
def InM (x : D) (n : ℕ) (z : D) : Prop :=
  ∃ k < 3 * n - 1, inMReg n k ∧ G.SameFace (G.region x n k) z

/-- Kept darts: not on an edge between two merged regions. -/
def WheelKeep (x : D) (n : ℕ) (z : D) : Prop := ¬ (G.InM x n z ∧ G.InM x n (G.e z))

variable {G}

theorem keep_eclosed (hp : G.Plain) (x : D) (n : ℕ) : G.EClosed (G.WheelKeep x n) := by
  intro z; unfold WheelKeep; rw [(hp z).1]; tauto

theorem inM_f (x : D) (n : ℕ) (z : D) : G.InM x n (G.f z) ↔ G.InM x n z := by
  unfold InM
  constructor
  · rintro ⟨k, hk, hm, hs⟩; exact ⟨k, hk, hm, hs.trans (G.sameFace_f z).symm⟩
  · rintro ⟨k, hk, hm, hs⟩; exact ⟨k, hk, hm, hs.trans (G.sameFace_f z)⟩

theorem inM_sameFace {x : D} {n : ℕ} {z w : D} (hzw : G.SameFace z w) :
    G.InM x n z ↔ G.InM x n w := by
  unfold InM
  constructor
  · rintro ⟨k, hk, hm, hs⟩; exact ⟨k, hk, hm, hs.trans hzw⟩
  · rintro ⟨k, hk, hm, hs⟩; exact ⟨k, hk, hm, hs.trans hzw.symm⟩

variable [Finite D] {x : D} {n : ℕ}

namespace FranklinAt

variable (h : G.FranklinAt x n)
include h

theorem inM_reg {z : D} (hz : G.InM x n z) {l : ℕ} (hl : l < 3 * n - 1)
    (hs : G.SameFace (G.region x n l) z) : inMReg n l := by
  obtain ⟨k, hk, hm, hk'⟩ := hz
  rwa [← h.reg_inj hk hl hk' hs]

theorem keep_of_reg {z : D} {l : ℕ} (hl : l < 3 * n - 1) (hs : G.SameFace (G.region x n l) z)
    (hm : ¬ inMReg n l) : G.WheelKeep x n z := fun hk => hm (h.inM_reg hk.1 hl hs)

theorem keep_of_reg_e {z : D} {l : ℕ} (hl : l < 3 * n - 1)
    (hs : G.SameFace (G.region x n l) (G.e z)) (hm : ¬ inMReg n l) : G.WheelKeep x n z :=
  fun hk => hm (h.inM_reg hk.2 hl hs)

theorem not_keep {z : D} {l l' : ℕ} (hl : l < 3 * n - 1) (hl' : l' < 3 * n - 1)
    (hs : G.SameFace (G.region x n l) z) (hs' : G.SameFace (G.region x n l') (G.e z))
    (hm : inMReg n l) (hm' : inMReg n l') : ¬ G.WheelKeep x n z :=
  fun hk => hk ⟨⟨l, hl, hm, hs⟩, ⟨l', hl', hm', hs'⟩⟩

/-- Two odd ring faces never share an edge. -/
theorem odd_ring_edge {z : D} {q q' : ℕ} (hq : q < 2 * n - 2) (hq' : q' < 2 * n - 2)
    (ho : q % 2 = 1) (ho' : q' % 2 = 1) (hs : G.SameFace (G.rfc x n q) z)
    (hs' : G.SameFace (G.rfc x n q') (G.e z)) : False := by
  have h5 := h.hn5
  rcases h.ring_induced q hq q' hq' ⟨z, hs, hs'⟩ with e | e
  · rw [rnx_eq_mod h5 hq] at e; have := rnx_parity h5 hq; omega
  · rw [rnx_eq_mod h5 hq'] at e; have := rnx_parity h5 hq'; omega

variable (hp : G.Plain)
include hp

/-- A deleted dart on a ring face is a wheel side of an even wheel face. -/
theorem del_ring {w : D} {q : ℕ} (hq : q < 2 * n - 2) (hs : G.SameFace (G.rfc x n q) w)
    (hw : ¬ G.WheelKeep x n w) :
    ∃ i j, w = G.side x i j ∧ i % 2 = 0 ∧ i + 2 ≤ n ∧ 2 ≤ j ∧ j + 2 ≤ wsize n i ∧
      pos n i j = q ∧ q % 2 = 1 := by
  have h5 := h.hn5
  unfold WheelKeep at hw; push Not at hw
  obtain ⟨hw1, hw2⟩ := hw
  rw [← G.region_r] at hs
  have hqo := h.inM_reg hw1 (by omega) hs
  unfold inMReg at hqo
  have hqo : q % 2 = 1 := by omega
  obtain ⟨l, hl, hm, hl'⟩ := hw2
  unfold inMReg at hm
  rcases hm with rfl | ⟨m1, m2, m3⟩ | ⟨m1, m2⟩
  · rw [region_zero] at hl'
    obtain ⟨m, hm, e⟩ := h.hub_iter_lt hl'
    have : w = G.wd x m := by rw [← (hp w).1, ← e]; rfl
    have := h.reg_inj (by omega) (by omega) hs (this ▸ (h.w_face hm 0))
    omega
  · have hi : l - 1 < n := by omega
    rw [show l = 1 + (l - 1) by omega, G.region_w x hi] at hl'
    obtain ⟨j, hj, e⟩ := h.wd_iter_lt hi hl'
    have ew : w = G.side x (l - 1) j := by rw [← (hp w).1, ← e]; rfl
    obtain ⟨sf, sl⟩ := h.side_face hp hi hj
    rw [← ew] at sf
    obtain ⟨j2, jl, pq⟩ := sideReg_ring h5 hi hj (h.reg_inj sl (by omega) sf hs)
    exact ⟨l - 1, j, ew, m3, by omega, j2, jl, pq, hqo⟩
  · have hq' : l - 1 - n < 2 * n - 2 := by omega
    rw [show l = 1 + n + (l - 1 - n) by omega, G.region_r] at hl'
    rw [G.region_r] at hs
    exact (h.odd_ring_edge hq hq' hqo m2 hs hl').elim

theorem del_ring_unique {w w' : D} {q : ℕ} (hq : q < 2 * n - 2)
    (hs : G.SameFace (G.rfc x n q) w) (hs' : G.SameFace (G.rfc x n q) w')
    (hw : ¬ G.WheelKeep x n w) (hw' : ¬ G.WheelKeep x n w') : w = w' := by
  obtain ⟨i, j, rfl, a1, a2, a3, a4, a5, a6⟩ := h.del_ring hp hq hs hw
  obtain ⟨i', j', rfl, b1, b2, b3, b4, b5, -⟩ := h.del_ring hp hq hs' hw'
  obtain ⟨rfl, rfl⟩ := pos_odd_unique h.hn5 a1 b1 a2 b2 a3 a4 b3 b4 (a5 ▸ a6) (a5.trans b5.symm)
  rfl

/-- Darts on the hub or a wheel face are inner darts of the wheel. -/
theorem inner_of_hubw {z : D} {l : ℕ} (hl : l ≤ n) (hs : G.SameFace (G.region x n l) z) :
    G.Inner (G.KN x n) z := by
  by_cases l0 : l = 0
  · subst l0; rw [region_zero] at hs
    obtain ⟨m, hm, rfl⟩ := h.hub_iter_lt hs
    refine ⟨h.kn_hub hp m, ?_⟩
    have e : G.e ((⇑G.f)^[m] x) = (⇑G.f)^[0] (G.wd x m) := rfl
    rw [e]; exact h.kn_w hm (by have := h.wsize_ge m; omega)
  · have hi : l - 1 < n := by omega
    rw [show l = 1 + (l - 1) by omega, G.region_w x hi] at hs
    obtain ⟨j, hj, rfl⟩ := h.wd_iter_lt hi hs
    exact ⟨h.kn_w hi hj, h.kn_side hp hi hj⟩

/-- Deleted darts are inner darts of the wheel. -/
theorem inner_of_not_keep {z : D} (hz : ¬ G.WheelKeep x n z) : G.Inner (G.KN x n) z := by
  have h5 := h.hn5
  unfold WheelKeep at hz; push Not at hz
  obtain ⟨⟨l, hl, hm, hs⟩, ⟨l', hl', hm', hs'⟩⟩ := hz
  by_cases hln : l ≤ n
  · exact h.inner_of_hubw hp hln hs
  by_cases hln' : l' ≤ n
  · have := h.inner_of_hubw hp hln' hs'
    obtain ⟨t1, t2⟩ := this
    rw [(hp z).1] at t2
    exact ⟨t2, t1⟩
  unfold inMReg at hm hm'
  rw [show l = 1 + n + (l - 1 - n) by omega, G.region_r] at hs
  rw [show l' = 1 + n + (l' - 1 - n) by omega, G.region_r] at hs'
  exact (h.odd_ring_edge (q := l - 1 - n) (q' := l' - 1 - n) (by omega) (by omega)
    (by omega) (by omega) hs hs').elim

omit h hp in
theorem inM_zero : inMReg n 0 := Or.inl rfl

omit h hp in
theorem inM_w {i : ℕ} (hi : i < n) : inMReg n (1 + i) ↔ (i + 2 ≤ n ∧ i % 2 = 0) := by
  unfold inMReg; constructor <;> intro <;> omega

omit h hp in
theorem inM_r {q : ℕ} : inMReg n (1 + n + q) ↔ q % 2 = 1 := by
  unfold inMReg; constructor <;> intro <;> omega

theorem keep_hub {m : ℕ} (hm : m < n) (ho : ¬ (m + 2 ≤ n ∧ m % 2 = 0)) :
    G.WheelKeep x n ((⇑G.f)^[m] x) :=
  h.keep_of_reg_e (l := 1 + m) (by omega) (h.w_face hm 0) (by rw [inM_w hm]; exact ho)

theorem del_hub {i : ℕ} (hi : i + 2 ≤ n) (he : i % 2 = 0) : ¬ G.WheelKeep x n ((⇑G.f)^[i] x) :=
  h.not_keep (l := 0) (l' := 1 + i) (by omega) (by omega) (by rw [region_zero]; exact G.sameFace_iter _ _)
    (h.w_face (by omega) 0) inM_zero ((inM_w (by omega)).2 ⟨hi, he⟩)

theorem keep_w {k j : ℕ} (hk : k < n) (hj : j < wsize n k) (hm : ¬ inMReg n (sideReg n k j)) :
    G.WheelKeep x n ((⇑G.f)^[j] (G.wd x k)) :=
  h.keep_of_reg_e (h.side_face hp hk hj).2 (h.side_face hp hk hj).1 hm

theorem del_w {k j : ℕ} (hk : k + 2 ≤ n) (he : k % 2 = 0) (hj : j < wsize n k)
    (hm : inMReg n (sideReg n k j)) : ¬ G.WheelKeep x n ((⇑G.f)^[j] (G.wd x k)) :=
  h.not_keep (by omega) (h.side_face hp (by omega) hj).2 (h.w_face (by omega) j)
    (h.side_face hp (by omega) hj).1 ((inM_w (by omega)).2 ⟨hk, he⟩) hm

theorem keep_side {k j : ℕ} (hk : k < n) (hj : j < wsize n k) (hm : ¬ inMReg n (1 + k)) :
    G.WheelKeep x n (G.side x k j) :=
  h.keep_of_reg_e (by omega) (by rw [h.e_side hp]; exact h.w_face hk j) hm

theorem del_side {k j : ℕ} (hk : k + 2 ≤ n) (he : k % 2 = 0) (hj : j < wsize n k)
    (hm : inMReg n (sideReg n k j)) : ¬ G.WheelKeep x n (G.side x k j) :=
  h.not_keep (h.side_face hp (by omega) hj).2 (by omega) (h.side_face hp (by omega) hj).1
    (by rw [h.e_side hp]; exact h.w_face (by omega) j) hm ((inM_w (by omega)).2 ⟨hk, he⟩)

theorem keep_rr {q : ℕ} (hq : q < 2 * n - 2) : G.WheelKeep x n (G.rr x n q) := by
  have h5 := h.hn5
  by_cases he : q % 2 = 0
  · exact h.keep_of_reg (by omega) (h.rr_face q) (by rw [inM_r]; omega)
  · have F := h.e_rr_face hp (rpv_lt h5 hq)
    rw [rnx_rpv h5 hq] at F
    refine h.keep_of_reg_e (by have := rpv_lt h5 hq; omega) F ?_
    rw [inM_r]; have := rnx_parity h5 (rpv_lt h5 hq); rw [rnx_rpv h5 hq] at this; omega

theorem f_side2_rfc {k : ℕ} (hk : k < n) : G.f (G.side x k 2) = G.rfc x n (pos n k 2) := by
  have h5 := h.hn5
  have hi := prv_lt (by omega : 0 < n) hk
  have hw := wsize_cases (n := n) (prv n k)
  obtain ⟨e1, e2, -⟩ := pos_rIJ h5 hi (j := wsize n (prv n k) - 2) (by omega) (by omega)
  rw [h.f_side2 hp hk, pos_two h5 hk, rd_eq_side, e1, e2]

section chain

variable [DecidableEq D] {κs : {z // G.WheelKeep x n z} → Fin 4}
  (hκ : ∀ z, κs ((G.merge (G.WheelKeep x n)).f z) = κs z)
include hκ

theorem step1 {u v : D} (hu : G.WheelKeep x n u) (hv : G.f u = v) (kv : G.WheelKeep x n v) :
    liftCol κs v = liftCol κs u := by
  subst hv; exact col_f hp (keep_eclosed hp x n) hκ hu kv

theorem step2 {u v w : D} (hu : G.WheelKeep x n u) (hv : G.f u = v) (dv : ¬ G.WheelKeep x n v)
    (hw : G.f (G.e v) = w) (kw : G.WheelKeep x n w) : liftCol κs w = liftCol κs u := by
  subst hv hw; exact col_f2 hp (keep_eclosed hp x n) hκ hu dv kw

/-- Kept darts on one ring face share a color. -/
theorem ring_const {q : ℕ} (hq : q < 2 * n - 2) {w w' : D} (hw : G.SameFace (G.rfc x n q) w)
    (hw' : G.SameFace (G.rfc x n q) w') (kw : G.WheelKeep x n w) (kw' : G.WheelKeep x n w') :
    liftCol κs w = liftCol κs w' :=
  col_face hp (keep_eclosed hp x n) hκ
    (fun _ _ a b c d => h.del_ring_unique hp hq a b c d) hw hw' kw kw'

/-- Round an even wheel face: the two hub darts beside it, and the corners next to it, share a
color. -/
theorem chain {i : ℕ} (hi : i + 2 ≤ n) (he : i % 2 = 0) :
    liftCol κs ((⇑G.f)^[i + 1] x) = liftCol κs ((⇑G.f)^[prv n i] x) ∧
    liftCol κs (G.rr x n (pos n i 2)) = liftCol κs ((⇑G.f)^[prv n i] x) ∧
    (i + 2 < n → liftCol κs (G.rr x n (pos n i 4)) = liftCol κs ((⇑G.f)^[prv n i] x)) ∧
    (∀ j < wsize n i, G.WheelKeep x n ((⇑G.f)^[j] (G.wd x i)) →
      liftCol κs ((⇑G.f)^[j] (G.wd x i)) = liftCol κs ((⇑G.f)^[prv n i] x)) := by
  have h5 := h.hn5
  have hin : i < n := by omega
  have hw := wsize_cases (n := n) i
  have hP := prv_lt (by omega : 0 < n) hin
  have hPw := wsize_cases (n := n) (prv n i)
  have hPo : ¬ (prv n i + 2 ≤ n ∧ prv n i % 2 = 0) := by unfold prv; split_ifs <;> omega
  have hPm : ¬ inMReg n (1 + prv n i) := by rw [inM_w hP]; exact hPo
  set b := G.wd x i with hb
  set P := prv n i
  -- hub to wheel face
  have kP : G.WheelKeep x n ((⇑G.f)^[P] x) := h.keep_hub hp hP hPo
  have fP : G.f ((⇑G.f)^[P] x) = (⇑G.f)^[i] x := by
    rw [← G.f_iter_succ, ← h.f_iter_mod, ← nxt_eq_mod hP, nxt_prv (by omega) hin]
  have s1 : sideReg n i 1 = 1 + P := by unfold sideReg; simp; rfl
  have k1 : G.WheelKeep x n ((⇑G.f)^[1] b) := h.keep_w hp hin (by omega) (by rw [s1]; exact hPm)
  have c1 : liftCol κs ((⇑G.f)^[1] b) = liftCol κs ((⇑G.f)^[P] x) :=
    h.step2 hp hκ kP fP (h.del_hub hp hi he) rfl k1
  -- across side 2 into the corner before
  have s2 : sideReg n i 2 = 1 + n + pos n i 2 := sideReg_of_ring le_rfl (by omega)
  have p2 := pos_lt h5 hin (j := 2) le_rfl (by omega)
  have p2o : pos n i 2 % 2 = 1 := by
    unfold pos; split_ifs <;> (try contradiction) <;> omega
  have d2 : ¬ G.WheelKeep x n ((⇑G.f)^[2] b) :=
    h.del_w hp hi he (by omega) (by rw [s2, inM_r]; exact p2o)
  have kr2 : G.WheelKeep x n (G.rfc x n (pos n i 2)) := by
    rw [← h.f_side2_rfc hp hin, h.f_side2 hp hin]
    refine h.keep_side hp hP ?_ hPm; have := h.wsize_ge (prv n i); omega
  have c2 : liftCol κs (G.rfc x n (pos n i 2)) = liftCol κs ((⇑G.f)^[1] b) :=
    h.step2 hp hκ k1 (by rw [← G.f_iter_succ]) d2 (h.f_side2_rfc hp hin) kr2
  have c3 : liftCol κs (G.rr x n (pos n i 2)) = liftCol κs (G.rfc x n (pos n i 2)) :=
    h.step1 hp hκ kr2 rfl (h.keep_rr hp p2)
  -- round the corner to the spoke `pos i 3`
  have ps3 : pos n i 3 = rnx n (pos n i 2) := pos_succ h5 hin (j := 2) le_rfl (by omega)
  have p3 := pos_lt h5 hin (j := 3) (by omega) (by omega)
  have Fe := h.e_rr_face hp p2
  rw [← ps3, region_r] at Fe
  have ke3 : G.WheelKeep x n (G.e (G.rr x n (pos n i 3))) :=
    (keep_eclosed hp x n _).2 (h.keep_rr hp p3)
  have c4 : liftCol κs (G.e (G.rr x n (pos n i 3))) = liftCol κs (G.rr x n (pos n i 2)) :=
    h.ring_const hp hκ p2 Fe (G.sameFace_f _) ke3 (h.keep_rr hp p2)
  -- back into the wheel face at its side 3
  obtain ⟨r1, r2, -⟩ := pos_rIJ h5 hin (j := 3) le_rfl (by omega)
  have fe3 : G.f (G.e (G.rr x n (pos n i 3))) = G.side x i 2 := by
    have ie : ∀ w, G.n⁻¹ (G.n w) = w := fun w => by simp
    rw [G.f_e, h.rr_eq hp p3, ie, r1, r2]; exact h.n_iter_wd hp (by omega)
  have s3 : sideReg n i 3 = 1 + n + pos n i 3 := sideReg_of_ring (by omega) (by omega)
  have p3e : pos n i 3 % 2 = 0 := by rw [ps3]; have := rnx_parity h5 p2; omega
  have k3 : G.WheelKeep x n ((⇑G.f)^[3] b) :=
    h.keep_w hp hin (by omega) (by rw [s3, inM_r]; omega)
  have c5 : liftCol κs ((⇑G.f)^[3] b) = liftCol κs (G.e (G.rr x n (pos n i 3))) :=
    h.step2 hp hκ ke3 fe3 (h.del_side hp hi he (by omega) (by rw [s2, inM_r]; exact p2o))
      (by rw [h.e_side hp, ← G.f_iter_succ]) k3
  -- the hub dart after
  have kn : G.WheelKeep x n ((⇑G.f)^[i + 1] x) :=
    h.keep_hub hp (by omega) (by omega)
  have fb : G.f (G.e b) = (⇑G.f)^[i + 1] x := by
    rw [hb]; unfold wd; rw [(hp _).1, G.f_iter_succ]
  have db : ¬ G.WheelKeep x n b := by
    have := h.del_w hp hi he (j := 0) (by omega) (by unfold sideReg; simp [inM_zero])
    exact this
  rcases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
  · -- a hexagon
    have s4 : sideReg n i 4 = 1 + n + pos n i 4 := sideReg_of_ring (by omega) (by omega)
    have ps4 : pos n i 4 = rnx n (pos n i 3) := pos_succ h5 hin (j := 3) (by omega) (by omega)
    have p4 := pos_lt h5 hin (j := 4) (by omega) (by omega)
    have p4o : pos n i 4 % 2 = 1 := by rw [ps4]; have := rnx_parity h5 p3; omega
    have c6 : liftCol κs (G.rr x n (pos n i 4)) = liftCol κs ((⇑G.f)^[3] b) :=
      h.step2 hp hκ k3 (by rw [← G.f_iter_succ])
        (h.del_w hp hi he (by omega) (by rw [s4, inM_r]; exact p4o)) (by
          rw [show G.e ((⇑G.f)^[4] b) = G.side x i 4 from rfl]
          exact h.f_side_r hp hin (by omega) (by omega)) (h.keep_rr hp p4)
    -- the corner after, entered from wheel face `i + 1`
    have hi1 : i + 1 < n := by omega
    have pv : prv n (i + 1) = i := by unfold prv; simp
    have hw1' := wsize_cases (n := n) (i + 1)
    have pt : pos n (i + 1) 2 = pos n i 4 := by
      rw [pos_two h5 hi1, pv, hw2]
    have ks : G.WheelKeep x n (G.side x (i + 1) 2) :=
      h.keep_side hp hi1 (by omega) (by rw [inM_w hi1]; omega)
    have Fs := (h.side_face hp hi1 (j := 2) (by omega)).1
    rw [sideReg_of_ring le_rfl (by omega), pt, region_r] at Fs
    have c7 : liftCol κs (G.side x (i + 1) 2) = liftCol κs (G.rr x n (pos n i 4)) :=
      h.ring_const hp hκ p4 Fs (G.sameFace_f _) ks (h.keep_rr hp p4)
    have fs : G.f (G.side x (i + 1) 2) = G.side x i 4 := by
      rw [h.f_side2 hp hi1, pv, hw2]
    have s5 : sideReg n i 5 = 1 + nxt n i := by unfold sideReg; simp [hw2]
    have k5 : G.WheelKeep x n ((⇑G.f)^[5] b) := h.keep_w hp hin (by omega) (by
      rw [s5, show nxt n i = i + 1 by unfold nxt; simp; omega, inM_w hi1]; omega)
    have c8 : liftCol κs ((⇑G.f)^[5] b) = liftCol κs (G.side x (i + 1) 2) :=
      h.step2 hp hκ ks fs (h.del_side hp hi he (by omega) (by rw [s4, inM_r]; exact p4o))
        (by rw [h.e_side hp, ← G.f_iter_succ]) k5
    have f6 : G.f ((⇑G.f)^[5] b) = b := by
      rw [← G.f_iter_succ, hb, show 5 + 1 = wsize n i by omega]; exact h.wd_wrap hin
    have c9 : liftCol κs ((⇑G.f)^[i + 1] x) = liftCol κs ((⇑G.f)^[5] b) :=
      h.step2 hp hκ k5 f6 db fb kn
    refine ⟨?_, ?_, fun _ => ?_, ?_⟩
    · rw [c9, c8, c7, c6, c5, c4, c3, c2, c1]
    · rw [c3, c2, c1]
    · rw [c6, c5, c4, c3, c2, c1]
    · intro j hj kj
      rw [hw2] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd kj db
      · exact c1
      · exact absurd kj d2
      · rw [c5, c4, c3, c2, c1]
      · exact absurd kj (h.del_w hp hi he (by omega) (by rw [s4, inM_r]; exact p4o))
      · rw [c8, c7, c6, c5, c4, c3, c2, c1]
  · -- the pentagon `n - 2`
    have s4 : sideReg n i 4 = 1 + nxt n i := by unfold sideReg; simp [hw2]
    have k4 : G.WheelKeep x n ((⇑G.f)^[4] b) := h.keep_w hp hin (by omega) (by
      rw [s4, show nxt n i = i + 1 by unfold nxt; simp; omega, inM_w (by omega)]; omega)
    have c6 : liftCol κs ((⇑G.f)^[4] b) = liftCol κs ((⇑G.f)^[3] b) :=
      h.step1 hp hκ k3 (by rw [← G.f_iter_succ]) k4
    have f5 : G.f ((⇑G.f)^[4] b) = b := by
      rw [← G.f_iter_succ, hb, show 4 + 1 = wsize n i by omega]; exact h.wd_wrap hin
    have c7 : liftCol κs ((⇑G.f)^[i + 1] x) = liftCol κs ((⇑G.f)^[4] b) :=
      h.step2 hp hκ k4 f5 db fb kn
    refine ⟨?_, ?_, fun h' => by omega, ?_⟩
    · rw [c7, c6, c5, c4, c3, c2, c1]
    · rw [c3, c2, c1]
    · intro j hj kj
      rw [hw2] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
      · exact absurd kj db
      · exact c1
      · exact absurd kj d2
      · rw [c5, c4, c3, c2, c1]
      · rw [c6, c5, c4, c3, c2, c1]

theorem hub_B {m : ℕ} (hm : m < n) (ho : m % 2 = 1) :
    liftCol κs ((⇑G.f)^[m] x) = liftCol κs ((⇑G.f)^[n - 1] x) := by
  have h5 := h.hn5
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases m1 : m = 1
    · subst m1
      have := (h.chain hp hκ (i := 0) (by omega) rfl).1
      rw [this]; rfl
    · have := (h.chain hp hκ (i := m - 1) (by omega) (by omega)).1
      rw [show m - 1 + 1 = m by omega, show prv n (m - 1) = m - 2 by unfold prv; split_ifs <;> omega]
        at this
      rw [this, ih (m - 2) (by omega) (by omega) (by omega)]

theorem prv_B {i : ℕ} (hi : i + 2 ≤ n) (he : i % 2 = 0) :
    liftCol κs ((⇑G.f)^[prv n i] x) = liftCol κs ((⇑G.f)^[n - 1] x) := by
  by_cases i0 : i = 0
  · subst i0; rfl
  · rw [show prv n i = i - 1 by unfold prv; simp [i0]]
    exact h.hub_B hp hκ (by omega) (by omega)

/-- Every odd ring face gets the hub color `κ (f^(n-1) x)`. -/
theorem corner_B {q : ℕ} (hq : q < 2 * n - 2) (ho : q % 2 = 1) :
    liftCol κs (G.rr x n q) = liftCol κs ((⇑G.f)^[n - 1] x) := by
  rcases odd_pos h.hn5 hq ho with ⟨i, he, hi, rfl⟩ | ⟨i, he, hi, rfl⟩
  · rw [(h.chain hp hκ hi he).2.1, h.prv_B hp hκ hi he]
  · rw [(h.chain hp hκ (by omega) he).2.2.1 hi, h.prv_B hp hκ (by omega) he]

/-- The merged coloring read on the collapsed map is a coloring. -/
theorem coloring_O (hκc : (G.merge (G.WheelKeep x n)).Coloring κs) :
    (G.shrink (G.Outer (G.KN x n))).Coloring (fun z => liftCol κs z.1) := by
  have hK := keep_eclosed hp x n
  have kO : ∀ {z}, G.Outer (G.KN x n) z → G.WheelKeep x n z := fun hz =>
    not_not.1 (fun hk => hz (h.inner_of_not_keep hp hk))
  intro z
  refine ⟨?_, ?_⟩
  · show liftCol κs ((G.shrink _).f z).1 = liftCol κs z.1
    rw [shrink_f]
    obtain ⟨j, -, hj, hP, -⟩ := isFR_frPerm G.f (G.Outer (G.KN x n)) z.2
    have hsc : G.SameFace z.1 (frPerm G.f (G.Outer (G.KN x n)) z.1) := by
      rw [hj]; exact G.sameFace_iter _ _
    refine col_face hp hK hκ (z := z.1) ?_ hsc (Perm.SameCycle.refl _ _) (kO hP) (kO z.2)
    intro w w' hw hw' dw dw'
    have dw2 : G.InM x n w ∧ G.InM x n (G.e w) := by unfold WheelKeep at dw; tauto
    obtain ⟨⟨l, hl, hm, hs⟩, -⟩ := dw2
    have hzl : G.SameFace (G.region x n l) z.1 := hs.trans hw.symm
    by_cases hln : l ≤ n
    · exact absurd (h.inner_of_hubw hp hln hzl) z.2
    · have hq : l - 1 - n < 2 * n - 2 := by omega
      rw [show l = 1 + n + (l - 1 - n) by omega, region_r] at hzl
      exact h.del_ring_unique hp hq (hzl.trans hw) (hzl.trans hw') dw dw'
  · show liftCol κs ((G.shrink _).e z).1 ≠ liftCol κs z.1
    rw [shrink_e G hp (G.outer_eclosed hp _)]
    exact col_e hp hK hκc (kO z.2)

end chain

/-- **The merged map is smaller and still a candidate**, so a minimal counterexample colors it. -/
theorem merged_colorable [DecidableEq D] (hG : G.MinCounterexample) :
    (G.merge (G.WheelKeep x n)).FourColorable := by
  obtain ⟨hM, hb, -, hc, -, hmin⟩ := hG
  have hK := keep_eclosed hp x n
  refine hmin _ (planar_merge G hp hK hM)
    (bridgeless_merge hp hK (Q := G.InM x n) (fun z => inM_f x n z)
      (fun z hz hk => hz hk.1) (fun z hk => hk) hb)
    (plain_merge G hp hK) (precubic_merge G hc) ?_
  exact card_merge_lt (K := G.WheelKeep x n) (z := x) (by
    have := h.del_hub hp (i := 0) (by have := h.hn5; omega) rfl; simpa using this)

end FranklinAt

end Map

end FCT
