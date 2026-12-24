module

public import FranklinWheel.Defs
public import FranklinWheel.Dual

@[expose] public section

/-!
# Darts round a Franklin wheel

Identities between the darts of the hub, the wheel faces and the ring, from `n f e = 1`,
plainness and three darts at each node round the wheel.
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function

universe u

namespace Map

variable {D : Type u} (G : Map D)

/-! ### Generic identities -/

theorem f_eq_ninv_e (hp : G.Plain) (y : D) : G.f y = G.n⁻¹ (G.e y) := by
  rw [← G.f_e, (hp y).1]

theorem n_f (hp : G.Plain) (y : D) : G.n (G.f y) = G.e y := by
  rw [G.f_eq_ninv_e hp]; simp

theorem ninv_eq_f_e (z : D) : G.n⁻¹ z = G.f (G.e z) := (G.f_e z).symm

theorem f_iter_succ (j : ℕ) (y : D) : (⇑G.f)^[j + 1] y = G.f ((⇑G.f)^[j] y) :=
  iterate_succ_apply' _ _ _

/-- A node with three darts: `n⁻¹ = n ∘ n`. -/
theorem n3 {w : D} (h : minimalPeriod G.n w = 3) : G.n (G.n (G.n w)) = w := by
  have := iterate_minimalPeriod (f := G.n) (x := w)
  rw [h] at this; simpa using this

theorem n_n_eq_ninv {w : D} (h : minimalPeriod G.n w = 3) : G.n (G.n w) = G.n⁻¹ w := by
  rw [Perm.eq_inv_iff_eq]; exact G.n3 h

theorem n_eq_ninv_ninv {w : D} (h : minimalPeriod G.n w = 3) : G.n w = G.n⁻¹ (G.n⁻¹ w) := by
  rw [Perm.eq_inv_iff_eq, Perm.eq_inv_iff_eq]; exact G.n3 h

theorem iter_faceSize (y : D) : (⇑G.f)^[G.faceSize y] y = y := iterate_minimalPeriod

/-! ### The wheel -/

variable (hp : G.Plain) (x : D) {n : ℕ}

include hp

/-- Across side `0` of wheel face `i` is the hub dart `f^i x`. -/
theorem side_zero (i : ℕ) : G.side x i 0 = (⇑G.f)^[i] x := by
  simp [side, wd, (hp _).1]

/-- Node identity: `n (f^(j+1) (wd i)) = side i j`. -/
theorem n_wd_succ (i j : ℕ) : G.n ((⇑G.f)^[j + 1] (G.wd x i)) = G.side x i j := by
  rw [G.f_iter_succ, G.n_f hp]; rfl

/-- At a node with three darts round wheel face `i`:
`n (side i j) = f (side i (j+1))`. -/
theorem n_side (i j : ℕ) (hc : minimalPeriod G.n ((⇑G.f)^[j + 1] (G.wd x i)) = 3) :
    G.n (G.side x i j) = G.f (G.side x i (j + 1)) := by
  rw [← G.n_wd_succ hp x i j, G.n_n_eq_ninv hc, G.ninv_eq_f_e]; rfl

/-- `n⁻¹ (f^j (wd i)) = f (side i j)`. -/
theorem ninv_wd (i j : ℕ) : G.n⁻¹ ((⇑G.f)^[j] (G.wd x i)) = G.f (G.side x i j) := by
  rw [G.ninv_eq_f_e]; rfl

/-- The last side of wheel face `i` faces wheel face `i + 1`: `side i (s - 1) = f (wd (i+1))`,
where `s` is the size of wheel face `i`. -/
theorem side_last (i s : ℕ) (hs : G.faceSize (G.wd x i) = s) (hs1 : 1 ≤ s)
    (hc : minimalPeriod G.n (G.wd x i) = 3) :
    G.side x i (s - 1) = G.f (G.wd x (i + 1)) := by
  have hb : G.f ((⇑G.f)^[s - 1] (G.wd x i)) = G.wd x i := by
    rw [← G.f_iter_succ, show s - 1 + 1 = s by omega, ← hs, G.iter_faceSize]
  -- e (f^(s-1) b) = n b
  have h1 : G.side x i (s - 1) = G.n (G.wd x i) := by
    unfold side
    conv_rhs => rw [← hb]
    rw [G.n_f hp]
  rw [h1, G.n_eq_ninv_ninv hc]
  -- n⁻¹ b = f (e b) = f (f^i x)
  rw [G.ninv_eq_f_e (G.wd x i)]
  unfold wd
  rw [(hp _).1, ← G.f_iter_succ, G.ninv_eq_f_e]

/-- The corner between wheel faces `i` and `i + 1`: `side i (s - 2) = f (side (i+1) 2)`. -/
theorem side_corner (i s : ℕ) (hs : G.faceSize (G.wd x i) = s) (hs3 : 3 ≤ s)
    (hc0 : minimalPeriod G.n (G.wd x i) = 3)
    (hc : minimalPeriod G.n ((⇑G.f)^[s - 1] (G.wd x i)) = 3) :
    G.side x i (s - 2) = G.f (G.side x (i + 1) 2) := by
  have h := G.n_side hp x i (s - 2) (by rw [show s - 2 + 1 = s - 1 by omega]; exact hc)
  rw [show s - 2 + 1 = s - 1 by omega, G.side_last hp x i s hs (by omega) hc0] at h
  -- n (side i (s-2)) = f (f (wd (i+1))) = f^2 (wd (i+1))
  have h2 : G.side x i (s - 2) = G.n⁻¹ ((⇑G.f)^[2] (G.wd x (i + 1))) := by
    rw [Perm.eq_inv_iff_eq, h]; rfl
  rw [h2, G.ninv_wd hp x]

/-- Across side `1` of wheel face `i + 1` lies wheel face `i`. -/
theorem side_one (i s : ℕ) (hs : G.faceSize (G.wd x i) = s) (hs1 : 1 ≤ s)
    (hc : minimalPeriod G.n (G.wd x i) = 3) :
    G.side x (i + 1) 1 = (⇑G.f)^[s - 1] (G.wd x i) := by
  have := G.side_last hp x i s hs hs1 hc
  unfold side at this
  show G.e (G.f (G.wd x (i + 1))) = _
  rw [← this, (hp _).1]

end Map

end FCT

namespace FCT

open Equiv Function

universe u

namespace Map

variable {D : Type u} {G : Map D} {x : D} {n : ℕ}

namespace FranklinShape

variable (h : G.FranklinShape x n)
include h

theorem n_pos : 0 < n := by have := h.five_le; omega

theorem hub_iter : (⇑G.f)^[n] x = x := by
  have := G.iter_faceSize x; rwa [h.hub_size] at this

theorem f_iter_mod (i : ℕ) : (⇑G.f)^[i % n] x = (⇑G.f)^[i] x := by
  have := iterate_mod_minimalPeriod_eq (f := G.f) (x := x) (n := i)
  unfold faceSize at *; rw [← h.hub_size]; exact this

theorem wd_mod (i : ℕ) : G.wd x (i % n) = G.wd x i := by
  unfold wd; rw [h.f_iter_mod]

theorem wd_n : G.wd x n = G.wd x 0 := by
  rw [← h.wd_mod n, Nat.mod_self]

theorem side_mod (i j : ℕ) : G.side x (i % n) j = G.side x i j := by
  unfold side; rw [h.wd_mod]

theorem wsize_ge (i : ℕ) : 5 ≤ wsize n i := by unfold wsize; split_ifs <;> omega
theorem wsize_le (i : ℕ) : wsize n i ≤ 6 := by unfold wsize; split_ifs <;> omega

theorem cub {i j : ℕ} (hi : i < n) (hj : j < wsize n i) :
    minimalPeriod G.n ((⇑G.f)^[j] (G.wd x i)) = 3 := h.cubic i hi j hj

theorem cub0 {i : ℕ} (hi : i < n) : minimalPeriod G.n (G.wd x i) = 3 :=
  h.cub hi (j := 0) (by have := h.wsize_ge i; omega)

variable (hp : G.Plain)
include hp

/-- Last side of wheel face `i` faces wheel face `i + 1` (indices mod `n`). -/
theorem side_last' {i : ℕ} (hi : i < n) :
    G.side x i (wsize n i - 1) = G.f (G.wd x ((i + 1) % n)) := by
  rw [h.wd_mod]
  exact G.side_last hp x i _ (h.wheel_size i hi) (by have := h.wsize_ge i; omega) (h.cub0 hi)

theorem side_corner' {i : ℕ} (hi : i < n) :
    G.side x i (wsize n i - 2) = G.f (G.side x ((i + 1) % n) 2) := by
  rw [h.side_mod]
  exact G.side_corner hp x i _ (h.wheel_size i hi) (by have := h.wsize_ge i; omega) (h.cub0 hi)
    (h.cub hi (by have := h.wsize_ge i; omega))

theorem side_one' {i : ℕ} (hi : i < n) :
    G.side x ((i + 1) % n) 1 = (⇑G.f)^[wsize n i - 1] (G.wd x i) := by
  rw [h.side_mod]
  exact G.side_one hp x i _ (h.wheel_size i hi) (by have := h.wsize_ge i; omega) (h.cub0 hi)

theorem n_side' {i j : ℕ} (hi : i < n) (hj : j + 1 < wsize n i) :
    G.n (G.side x i j) = G.f (G.side x i (j + 1)) :=
  G.n_side hp x i j (h.cub hi hj)

end FranklinShape

end Map

end FCT
