module

public import FranklinWheel.Kernel

@[expose] public section

/-!
# The ring round the collapsed wheel

In `O = G.shrink (Outer KN)` the spokes `rr 0, rr 1, …, rr (2n-3)` are the darts of one node, in
order: `O.n (rr q) = rr (q + 1)`. So the Kempe-chain interface of `KempeRing` applies at that
node with ring position `q` = spoke `rr q`.
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function

universe u

namespace Map

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D} {x : D} {n : ℕ}

namespace FranklinAt

variable (h : G.FranklinAt x n) (hp : G.Plain)
include h hp

theorem outer_rr {q : ℕ} (hq : q < 2 * n - 2) : G.Outer (G.KN x n) (G.rr x n q) :=
  fun hI => h.not_kn_e_rr hp hq hI.2

theorem not_outer_side {k j : ℕ} (hk : k < n) (hj : j < wsize n k) :
    ¬ G.Outer (G.KN x n) (G.side x k j) := fun ho =>
  ho ⟨h.kn_side hp hk hj, by rw [h.e_side hp]; exact h.kn_w hk hj⟩

/-- The spoke `rr q` as a dart of the collapsed map. -/
def rO {q : ℕ} (hq : q < 2 * n - 2) : {z // G.Outer (G.KN x n) z} := ⟨G.rr x n q, h.outer_rr hp hq⟩

/-- The ring step: walking the face from the far side of spoke `q + 1` reaches spoke `q`
after one or two wheel sides. -/
theorem ring_fr {q : ℕ} (hq : q < 2 * n - 2) :
    frPerm G.f (G.Outer (G.KN x n)) (G.e (G.rr x n (rnx n q))) = G.rr x n q := by
  have h5 := h.hn5
  have hq' := rnx_lt h5 hq
  obtain ⟨i1, i2, i3, -⟩ := rIJ h5 hq'
  obtain ⟨j1, j2, j3, -⟩ := rIJ h5 hq
  have hP : G.Outer (G.KN x n) (G.e (G.rr x n (rnx n q))) :=
    (G.outer_eclosed hp _ _).2 (h.outer_rr hp hq')
  have ie : ∀ w, G.n⁻¹ (G.n w) = w := fun w => by simp
  have hf1 : G.f (G.e (G.rr x n (rnx n q))) = G.side x (rI n (rnx n q)) (rJ n (rnx n q) - 1) := by
    rw [G.f_e, h.rr_eq hp hq', ie]; exact h.n_iter_wd hp (by omega)
  have hrr : G.f (G.rfc x n q) = G.rr x n q := rfl
  apply frPerm_eq _ _ hP
  rcases ring_step h5 hq with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · refine ⟨2, by omega, ?_, h.outer_rr hp hq, ?_⟩
    · show _ = G.f (G.f _)
      rw [hf1, a1, ← a2, show 4 - 1 = rJ n q by omega, ← rd_eq_side, hrr]
    · intro i hi hi2
      obtain rfl : i = 1 := by omega
      show ¬ G.Outer _ (G.f _)
      rw [hf1]; exact h.not_outer_side hp i1 (by omega)
  · have hs2 : G.f (G.side x (rI n (rnx n q)) 2) = G.rfc x n q := by
      rw [h.f_side2 hp i1, ← a2, ← a3, ← rd_eq_side]
    refine ⟨3, by omega, ?_, h.outer_rr hp hq, ?_⟩
    · show _ = G.f (G.f (G.f _))
      rw [hf1, a1, hs2, hrr]
    · intro i hi hi3
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · show ¬ G.Outer _ (G.f _)
        rw [hf1, a1]; exact h.not_outer_side hp i1 (by omega)
      · show ¬ G.Outer _ (G.f (G.f _))
        rw [hf1, a1, hs2, rd_eq_side]; exact h.not_outer_side hp j1 (by omega)

theorem rO_n {q : ℕ} (hq : q < 2 * n - 2) :
    (G.shrink (G.Outer (G.KN x n))).n (h.rO hp hq) = h.rO hp (rnx_lt h.hn5 hq) := by
  set O := G.shrink (G.Outer (G.KN x n))
  have hK := G.outer_eclosed hp (G.KN x n)
  rw [← Perm.eq_inv_iff_eq, ← O.f_e]
  apply Subtype.ext
  rw [shrink_f, shrink_e G hp hK]
  exact (h.ring_fr hp hq).symm

theorem rO_iter {p : ℕ} (hp' : p < 2 * n - 2) :
    (⇑(G.shrink (G.Outer (G.KN x n))).n)^[p] (h.rO hp (q := 0) (by have := h.hn5; omega)) =
      h.rO hp hp' := by
  have h5 := h.hn5
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [iterate_succ_apply', ih (by omega), h.rO_n hp]
    congr 1
    unfold rnx; rw [ite_eq_right (by omega)]

theorem rO_inj {p q : ℕ} (hp' : p < 2 * n - 2) (hq : q < 2 * n - 2)
    (e : h.rO hp hp' = h.rO hp hq) : p = q := by
  have h5 := h.hn5
  have e1 : G.rr x n p = G.rr x n q := congrArg Subtype.val e
  have := h.reg_inj (by omega) (by omega) (h.rr_face p) (e1 ▸ h.rr_face q)
  omega

theorem period_ge :
    2 * n - 2 ≤ minimalPeriod (⇑(G.shrink (G.Outer (G.KN x n))).n)
      (h.rO hp (q := 0) (by have := h.hn5; omega)) := by
  have h5 := h.hn5
  by_contra hlt
  push Not at hlt
  have hpos := periodic_pos (G.shrink (G.Outer (G.KN x n))).n
    (h.rO hp (q := 0) (by omega))
  have := iterate_minimalPeriod (f := ⇑(G.shrink (G.Outer (G.KN x n))).n)
    (x := h.rO hp (q := 0) (by omega))
  rw [h.rO_iter hp hlt] at this
  have := h.rO_inj hp hlt (by omega) this
  omega

theorem ring_rd {p : ℕ} (hp' : p < 2 * n - 2) :
    (G.shrink (G.Outer (G.KN x n))).rd (h.rO hp (q := 0) (by have := h.hn5; omega)) p =
      h.rO hp hp' := h.rO_iter hp hp'

/-- Neighboring ring faces get different colors. -/
theorem ring_ne {κO : {z // G.Outer (G.KN x n) z} → Fin 4}
    (hO : (G.shrink (G.Outer (G.KN x n))).Coloring κO) {q : ℕ} (hq : q < 2 * n - 2) :
    κO (h.rO hp hq) ≠ κO (h.rO hp (rnx_lt h.hn5 hq)) := by
  set O := G.shrink (G.Outer (G.KN x n))
  have e : h.rO hp hq = O.f (O.e (h.rO hp (rnx_lt h.hn5 hq))) := by
    rw [O.f_e, ← h.rO_n hp hq]; exact (Equiv.symm_apply_apply _ _).symm
  rw [e, (hO _).1]; exact (hO _).2

end FranklinAt

end Map

end FCT
