module

public import FranklinWheel.Darts
public import FranklinWheel.Index

@[expose] public section

/-!
# Faces round a Franklin wheel

Which region (hub, wheel face, ring face) each dart round the wheel lies on, the darts at the
nodes of the wheel, and the spoke darts `rr q` that leave the wheel at ring position `q`.
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function

universe u

namespace Map

variable {D : Type u} (G : Map D)

/-- The spoke dart leaving the wheel on ring face `q`. -/
def rr (x : D) (n q : ℕ) : D := G.f (G.rfc x n q)

/-- Darts at the nodes round the wheel (the kernel). -/
def KN (x : D) (n : ℕ) (z : D) : Prop :=
  ∃ k < n, ∃ j < wsize n k, G.n.SameCycle ((⇑G.f)^[j] (G.wd x k)) z

theorem rd_eq_side (x : D) (n q : ℕ) : G.rfc x n q = G.side x (rI n q) (rJ n q) := by
  unfold rfc rI rJ; split_ifs <;> rfl

theorem region_zero (x : D) (n : ℕ) : G.region x n 0 = x := by simp [region]

theorem region_w (x : D) {n i : ℕ} (hi : i < n) : G.region x n (1 + i) = G.wd x i := by
  unfold region; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega

theorem region_r (x : D) (n q : ℕ) : G.region x n (1 + n + q) = G.rfc x n q := by
  unfold region; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega

theorem sameFace_f (u : D) : G.SameFace u (G.f u) := Perm.SameCycle.refl _ _ |>.trans
  ((Perm.sameCycle_apply_right).2 (Perm.SameCycle.refl _ _))

theorem sameFace_iter (u : D) (k : ℕ) : G.SameFace u ((⇑G.f)^[k] u) := sameCycle_iter G.f k u

theorem nclosed_KN (x : D) (n : ℕ) (z : D) : G.KN x n (G.n z) ↔ G.KN x n z := by
  unfold KN
  constructor
  · rintro ⟨k, hk, j, hj, h⟩; exact ⟨k, hk, j, hj, (Perm.sameCycle_apply_right).1 h⟩
  · rintro ⟨k, hk, j, hj, h⟩; exact ⟨k, hk, j, hj, (Perm.sameCycle_apply_right).2 h⟩

variable {G}

variable [Finite D] {x : D} {n : ℕ}

namespace FranklinShape

variable (h : G.FranklinShape x n)
include h

theorem hn5 : 5 ≤ n := h.five_le

theorem hub_iter_lt {z : D} (hz : G.SameFace x z) : ∃ m < n, (⇑G.f)^[m] x = z := by
  have := exists_iter_lt G.f hz; rwa [show minimalPeriod G.f x = n from h.hub_size] at this

theorem wd_iter_lt {k : ℕ} (hk : k < n) {z : D} (hz : G.SameFace (G.wd x k) z) :
    ∃ j < wsize n k, (⇑G.f)^[j] (G.wd x k) = z := by
  have := exists_iter_lt G.f hz
  rwa [show minimalPeriod G.f (G.wd x k) = wsize n k from h.wheel_size k hk] at this

theorem wd_wrap {k : ℕ} (hk : k < n) : (⇑G.f)^[wsize n k] (G.wd x k) = G.wd x k := by
  have := G.iter_faceSize (G.wd x k); rwa [h.wheel_size k hk] at this

theorem wd_iter_inj {k : ℕ} (hk : k < n) {a b : ℕ} (ha : a < wsize n k) (hb : b < wsize n k)
    (hab : (⇑G.f)^[a] (G.wd x k) = (⇑G.f)^[b] (G.wd x k)) : a = b := by
  rw [← h.wheel_size k hk] at ha hb
  exact iterate_injOn_Iio_minimalPeriod (f := G.f) (x := G.wd x k) (show a ∈ Set.Iio _ from ha)
    (show b ∈ Set.Iio _ from hb) hab

variable (hp : G.Plain)
include hp

/-- The region across each side of each wheel face. -/
theorem side_face {k j : ℕ} (hk : k < n) (hj : j < wsize n k) :
    G.SameFace (G.region x n (sideReg n k j)) (G.side x k j) ∧ sideReg n k j < 3 * n - 1 := by
  have h5 := h.hn5
  have hw := wsize_cases (n := n) k
  unfold sideReg
  by_cases j0 : j = 0
  · subst j0; rw [ite_eq_left rfl, region_zero, G.side_zero hp]
    exact ⟨G.sameFace_iter x k, by omega⟩
  rw [ite_eq_right j0]
  by_cases j1 : j = 1
  · subst j1; rw [ite_eq_left rfl, G.region_w x (prv_lt (by omega) hk)]
    refine ⟨?_, by have := prv_lt (by omega : 0 < n) hk; omega⟩
    have e := h.side_one' hp (prv_lt (by omega) hk)
    rw [← nxt_eq_mod (prv_lt (by omega) hk), nxt_prv (by omega) hk] at e
    rw [e]; exact G.sameFace_iter _ _
  rw [ite_eq_right j1]
  by_cases jl : j + 1 = wsize n k
  · rw [ite_eq_left jl, G.region_w x (nxt_lt (by omega) hk)]
    refine ⟨?_, by have := nxt_lt (by omega : 0 < n) hk; omega⟩
    have e := h.side_last' hp hk
    rw [← nxt_eq_mod hk, show wsize n k - 1 = j by omega] at e
    rw [e]; exact G.sameFace_f _
  rw [ite_eq_right jl, region_r]
  refine ⟨?_, by have := pos_lt h5 hk (j := j) (by omega) (by omega); omega⟩
  by_cases j2 : j = 2
  · subst j2
    have hi := prv_lt (by omega : 0 < n) hk
    have hwi := wsize_cases (n := n) (prv n k)
    obtain ⟨e1, e2, -⟩ := pos_rIJ h5 hi (j := wsize n (prv n k) - 2) (by omega) (by omega)
    rw [pos_two h5 hk, rd_eq_side, e1, e2]
    have e := h.side_corner' hp hi
    rw [← nxt_eq_mod hi, nxt_prv (by omega) hk] at e
    rw [e]; exact (G.sameFace_f _).symm
  · obtain ⟨e1, e2, -⟩ := pos_rIJ h5 hk (j := j) (by omega) (by omega)
    rw [rd_eq_side, e1, e2]; exact Perm.SameCycle.refl _ _

theorem e_side (k j : ℕ) : G.e (G.side x k j) = (⇑G.f)^[j] (G.wd x k) := (hp _).1

theorem n_iter_wd {k j : ℕ} (hj : 1 ≤ j) :
    G.n ((⇑G.f)^[j] (G.wd x k)) = G.side x k (j - 1) := by
  have := G.n_wd_succ hp x k (j - 1); rwa [show j - 1 + 1 = j by omega] at this

theorem n_wd0 {k : ℕ} (hk : k < n) : G.n (G.wd x k) = G.side x k (wsize n k - 1) := by
  have hw := h.wsize_ge k
  conv_lhs => rw [← h.wd_wrap hk, show wsize n k = wsize n k - 1 + 1 by omega, G.f_iter_succ]
  rw [G.n_f hp]; rfl

theorem nn_iter {k j : ℕ} (hk : k < n) (hj : j < wsize n k) :
    G.n (G.n ((⇑G.f)^[j] (G.wd x k))) = G.f (G.side x k j) := by
  rw [G.n_n_eq_ninv (h.cub hk hj), G.ninv_wd hp]

omit h hp in
theorem node3 {y z : D} (hc : minimalPeriod G.n y = 3) (hs : G.n.SameCycle y z) :
    z = y ∨ z = G.n y ∨ z = G.n (G.n y) := by
  obtain ⟨j, hj, rfl⟩ := exists_iter_lt G.n hs
  rw [hc] at hj
  rcases j with _ | _ | _ | j
  · simp
  · simp
  · simp
  · omega

theorem f_side0 {k : ℕ} (hk : k < n) : G.f (G.side x k 0) = G.side x (nxt n k) 0 := by
  rw [G.side_zero hp, G.side_zero hp, ← G.f_iter_succ, nxt_eq_mod hk, h.f_iter_mod]

theorem f_side1 {k : ℕ} (hk : k < n) : G.f (G.side x k 1) = G.wd x (prv n k) := by
  have hi := prv_lt (by have := h.hn5; omega : 0 < n) hk
  have e := h.side_one' hp hi
  rw [← nxt_eq_mod hi, nxt_prv (by have := h.hn5; omega) hk] at e
  have hw := h.wsize_ge (prv n k)
  rw [e, ← G.f_iter_succ, show wsize n (prv n k) - 1 + 1 = wsize n (prv n k) by omega, h.wd_wrap hi]

theorem f_sidel {k : ℕ} (hk : k < n) :
    G.f (G.side x k (wsize n k - 1)) = (⇑G.f)^[2] (G.wd x (nxt n k)) := by
  rw [h.side_last' hp hk, ← nxt_eq_mod hk]; rfl

theorem f_side2 {k : ℕ} (hk : k < n) :
    G.f (G.side x k 2) = G.side x (prv n k) (wsize n (prv n k) - 2) := by
  have hi := prv_lt (by have := h.hn5; omega : 0 < n) hk
  have e := h.side_corner' hp hi
  rw [← nxt_eq_mod hi, nxt_prv (by have := h.hn5; omega) hk] at e
  exact e.symm

theorem f_side_r {k j : ℕ} (hk : k < n) (hj : 3 ≤ j) (hj' : j + 2 ≤ wsize n k) :
    G.f (G.side x k j) = G.rr x n (pos n k j) := by
  obtain ⟨e1, e2, -⟩ := pos_rIJ h.hn5 hk hj hj'
  unfold rr; rw [rd_eq_side, e1, e2]

theorem rr_eq {q : ℕ} (hq : q < 2 * n - 2) :
    G.rr x n q = G.n (G.n ((⇑G.f)^[rJ n q] (G.wd x (rI n q)))) := by
  obtain ⟨h1, h2, h3, -⟩ := rIJ h.hn5 hq
  unfold rr; rw [rd_eq_side, h.nn_iter hp h1 (by omega)]

/-- Every kernel dart is a wheel dart, a dart across a wheel side, or a spoke. -/
theorem kdart {z : D} (hz : G.KN x n z) :
    (∃ k < n, ∃ j < wsize n k, z = (⇑G.f)^[j] (G.wd x k)) ∨
    (∃ k < n, ∃ j < wsize n k, z = G.side x k j) ∨ (∃ q < 2 * n - 2, z = G.rr x n q) := by
  have h5 := h.hn5
  obtain ⟨k, hk, j, hj, hs⟩ := hz
  have hw := wsize_cases (n := n) k
  rcases FranklinShape.node3 (h.cub hk hj) hs with rfl | rfl | rfl
  · exact Or.inl ⟨k, hk, j, hj, rfl⟩
  · right; left
    by_cases j0 : j = 0
    · subst j0; exact ⟨k, hk, wsize n k - 1, by omega, h.n_wd0 hp hk⟩
    · exact ⟨k, hk, j - 1, by omega, h.n_iter_wd hp (by omega)⟩
  · rw [h.nn_iter hp hk hj]
    by_cases j0 : j = 0
    · subst j0; right; left
      exact ⟨nxt n k, nxt_lt (by omega) hk, 0, by have := h.wsize_ge (nxt n k); omega,
        h.f_side0 hp hk⟩
    by_cases j1 : j = 1
    · subst j1; left
      exact ⟨prv n k, prv_lt (by omega) hk, 0, by have := h.wsize_ge (prv n k); omega,
        h.f_side1 hp hk⟩
    by_cases jl : j + 1 = wsize n k
    · left
      refine ⟨nxt n k, nxt_lt (by omega) hk, 2, by have := h.wsize_ge (nxt n k); omega, ?_⟩
      rw [show j = wsize n k - 1 by omega]; exact h.f_sidel hp hk
    by_cases j2 : j = 2
    · subst j2; right; left
      exact ⟨prv n k, prv_lt (by omega) hk, wsize n (prv n k) - 2,
        by have := h.wsize_ge (prv n k); omega, h.f_side2 hp hk⟩
    · right; right
      exact ⟨pos n k j, pos_lt h5 hk (by omega) (by omega), h.f_side_r hp hk (by omega) (by omega)⟩

omit hp in
theorem kn_w {k j : ℕ} (hk : k < n) (hj : j < wsize n k) : G.KN x n ((⇑G.f)^[j] (G.wd x k)) :=
  ⟨k, hk, j, hj, Perm.SameCycle.refl _ _⟩

omit h hp in
theorem sc_n (y : D) : G.n.SameCycle y (G.n y) :=
  (Perm.sameCycle_apply_right).2 (Perm.SameCycle.refl _ _)

omit h hp in
theorem sc_nn (y : D) : G.n.SameCycle y (G.n (G.n y)) :=
  (Perm.sameCycle_apply_right).2 (sc_n y)

theorem kn_side {k j : ℕ} (hk : k < n) (hj : j < wsize n k) : G.KN x n (G.side x k j) := by
  by_cases hl : j + 1 < wsize n k
  · refine ⟨k, hk, j + 1, hl, ?_⟩
    have e := h.n_iter_wd hp (k := k) (j := j + 1) (by omega)
    rw [show j + 1 - 1 = j by omega] at e
    rw [← e]; exact sc_n _
  · refine ⟨k, hk, 0, by omega, ?_⟩
    rw [show j = wsize n k - 1 by omega, ← h.n_wd0 hp hk]; exact sc_n _

theorem kn_rr {q : ℕ} (hq : q < 2 * n - 2) : G.KN x n (G.rr x n q) := by
  obtain ⟨h1, h2, h3, -⟩ := rIJ h.hn5 hq
  exact ⟨_, h1, rJ n q, by omega, by rw [h.rr_eq hp hq]; exact sc_nn _⟩

theorem kn_hub (m : ℕ) : G.KN x n ((⇑G.f)^[m] x) := by
  have h5 := h.hn5
  rw [← h.f_iter_mod, ← G.side_zero hp]
  exact h.kn_side hp (Nat.mod_lt _ (by omega)) (by have := h.wsize_ge (m % n); omega)

omit hp in
theorem rr_face (q : ℕ) : G.SameFace (G.region x n (1 + n + q)) (G.rr x n q) := by
  rw [region_r]; exact G.sameFace_f _

/-- The face across the spoke at ring position `rnx p` is ring face `p`. -/
theorem e_rr_face {p : ℕ} (hp' : p < 2 * n - 2) :
    G.SameFace (G.region x n (1 + n + p)) (G.e (G.rr x n (rnx n p))) := by
  have h5 := h.hn5
  have hq := rnx_lt h5 hp'
  obtain ⟨h1, h2, h3, h4⟩ := rIJ h5 hq
  set I := rI n (rnx n p)
  set J := rJ n (rnx n p)
  have hf : G.f (G.e (G.rr x n (rnx n p))) = G.side x I (J - 1) := by
    have ie : ∀ w, G.n⁻¹ (G.n w) = w := fun w => by simp
    rw [G.f_e, h.rr_eq hp hq, ie]
    exact h.n_iter_wd hp (by omega)
  have hsf := (h.side_face hp h1 (j := J - 1) (by omega)).1
  rw [sideReg_of_ring (by omega) (by omega)] at hsf
  have hps := pos_succ h5 h1 (j := J - 1) (by omega) (by omega)
  rw [show J - 1 + 1 = J by omega, h4] at hps
  rw [← rnx_inj h5 hp' (pos_lt h5 h1 (by omega) (by omega)) hps] at hsf
  rw [← hf] at hsf
  exact hsf.trans (G.sameFace_f _).symm

omit hp in
theorem w_face {k : ℕ} (hk : k < n) (j : ℕ) :
    G.SameFace (G.region x n (1 + k)) ((⇑G.f)^[j] (G.wd x k)) := by
  rw [G.region_w x hk]; exact G.sameFace_iter _ _

end FranklinShape

namespace FranklinAt

variable (h : G.FranklinAt x n)
include h

theorem reg_inj {k l : ℕ} (hk : k < 3 * n - 1) (hl : l < 3 * n - 1) {z : D}
    (h1 : G.SameFace (G.region x n k) z) (h2 : G.SameFace (G.region x n l) z) : k = l :=
  h.distinct k hk l hl (h1.trans h2.symm)

variable (hp : G.Plain)
include hp

/-- The far end of a spoke is not at a node of the wheel. -/
theorem not_kn_e_rr {q : ℕ} (hq : q < 2 * n - 2) : ¬ G.KN x n (G.e (G.rr x n q)) := by
  have h5 := h.hn5
  rintro ⟨k, hk, j, hj, hs⟩
  have hw := wsize_cases (n := n) k
  have Frr := h.rr_face q
  have Ferr := h.e_rr_face hp (rpv_lt h5 hq)
  rw [rnx_rpv h5 hq] at Ferr
  have hfr : G.f (G.rr x n q) = G.n⁻¹ (G.e (G.rr x n q)) := G.f_eq_ninv_e hp _
  have Ffrr : G.SameFace (G.region x n (1 + n + q)) (G.f (G.rr x n q)) :=
    Frr.trans (G.sameFace_f _)
  have hNq : 1 + n + q < 3 * n - 1 := by omega
  obtain ⟨h1, h2, h3, h4⟩ := rIJ h5 hq
  rcases FranklinShape.node3 (h.cub hk hj) hs with hA | hB | hC
  · -- the spoke would be a wheel side
    have e1 : G.rr x n q = G.side x k j := by
      rw [← (hp (G.rr x n q)).1, hA]; rfl
    obtain ⟨sf, sl⟩ := h.side_face hp hk hj
    rw [← e1] at sf
    obtain ⟨j2, jl, pq⟩ := sideReg_ring h5 hk hj (h.reg_inj sl hNq sf Frr)
    have e2 := h.n_iter_wd hp (k := k) (j := j + 1) (by omega)
    rw [show j + 1 - 1 = j by omega, ← e1, h.rr_eq hp hq] at e2
    have e3 := G.n.injective e2
    rw [h.n_iter_wd hp (by omega)] at e3
    obtain ⟨sf', sl'⟩ := h.side_face hp h1 (j := rJ n q - 1) (by omega)
    rw [← e3] at sf'
    have := h.reg_inj sl' (by omega) sf' (h.w_face hk (j + 1))
    rw [sideReg_of_ring (by omega) (by omega)] at this; omega
  · have ie : ∀ w, G.n⁻¹ (G.n w) = w := fun w => by simp
    rw [hB, ie] at hfr
    rw [hfr] at Ffrr
    have := h.reg_inj hNq (by omega) Ffrr (h.w_face hk j); omega
  · have ie : ∀ w, G.n⁻¹ (G.n w) = w := fun w => by simp
    rw [hC, ie] at hfr
    rw [hC, h.nn_iter hp hk hj] at Ferr
    obtain ⟨sf, sl⟩ := h.side_face hp hk hj
    have ef : G.SameFace (G.region x n (sideReg n k j)) (G.f (G.side x k j)) :=
      sf.trans (G.sameFace_f _)
    obtain ⟨jj2, jjl, pj⟩ := sideReg_ring h5 hk hj
      (h.reg_inj sl (by have := rpv_lt h5 hq; omega) ef Ferr)
    rw [h.n_iter_wd hp (by omega)] at hfr
    rw [hfr] at Ffrr
    obtain ⟨sf2, sl2⟩ := h.side_face hp hk (j := j - 1) (by omega)
    obtain ⟨j2, jl, pq⟩ := sideReg_ring h5 hk (by omega) (h.reg_inj sl2 hNq sf2 Ffrr)
    have ps := pos_succ h5 hk (j := j - 1) (by omega) (by omega)
    rw [show j - 1 + 1 = j by omega, pj, pq] at ps
    have := rnx_rpv h5 hq
    rw [ps] at this
    exact rnx_rnx h5 hq this

end FranklinAt

end Map

end FCT
