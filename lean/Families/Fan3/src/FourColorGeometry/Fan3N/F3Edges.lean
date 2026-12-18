import FourColorGeometry.Fan3N.F3Map
import FourColorGeometry.Fan.FanAllN

/-! # The edges of the n − 3 fan, every hub degree `n = m + 6`

Positions: ring `0 .. m + 6` (`h_a = 0`, `h_b = 1`, `h_c = 2`, stretch `3 .. m + 6`), kernel
`m + 7` (hub), `m + 8` (the end five, touching `m + 5, m + 6, 0`), `m + 8 + t` for
`1 ≤ t ≤ m + 2` (the run fives, touching `t + 2, t + 3`).
The n − 2 fan is `[H, R 1] ++ fan3N n`; its edge lists `fanE`, `ctrFanE` after the first step,
renamed by `pi3`, are the edge lists of the n − 3 fan. -/

namespace FourColor

open _root_.List

/-- The n − 3 fan program (same as `fan3Prog`). -/
def fan3N (n : ℕ) : CProg :=
  [.H, .R 2, .H, .R n, .Y, .R (n - 2), .H, .R 1, .Y, .R (n - 2)] ++
  (List.replicate (n - 5) [CpStep.H, .R (n - 2)]).flatten ++
  [.Y, .R (n - 4)] ++ List.replicate (n - 4) CpStep.Y

theorem fanProg_split (n : ℕ) : fanProg n = .H :: .R 1 :: fan3N n := rfl

/-- Fan names to fan-3 positions. -/
def pi3 (m x : ℕ) : ℕ :=
  if x = m + 6 then 0 else if x = 0 then 1 else if x = m + 7 then 2 else if x ≤ m + 5 then x + 1
  else x - 1

/-- The n − 3 fan's ring and kernel names in the n − 2 fan's naming. -/
def r3 (m : ℕ) : List ℕ := (m + 6) :: 0 :: (m + 7) :: range' 2 (m + 4)

theorem rotrL_app3 {P Q : List ℕ} {n : ℕ} (hn : n = Q.length) (hP : 0 < P.length) :
    rotrL n (P ++ Q) = Q ++ P := by
  subst hn
  rw [rotrL, Nat.mod_eq_of_lt (by simp; omega)]
  have : (P ++ Q).length - Q.length = P.length := by simp
  rw [this]
  exact rotate_append_length_eq P Q

theorem map_range'_shift (f : ℕ → ℕ) (c : ℕ) : ∀ k s, (∀ x, s ≤ x → x < s + k → f x = x + c) →
    (range' s k).map f = range' (s + c) k := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro s h
    rw [range'_succ, map_cons, h s le_rfl (by omega), ih (s + 1) (fun x h1 h2 => h x (by omega) (by omega)),
      range'_succ]
    congr 2; omega

theorem map_range'_down (f : ℕ → ℕ) (c : ℕ) : ∀ k s, (∀ x, s ≤ x → x < s + k → f x + c = x) →
    (range' s k).map f = range' (s - c) k := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro s h
    have hs := h s le_rfl (by omega)
    rw [range'_succ, map_cons, ih (s + 1) (fun x h1 h2 => h x (by omega) (by omega)), range'_succ]
    congr 1
    · omega
    · congr 1; omega

theorem rot_r3 (m : ℕ) : rotrL 1 (0 :: (m + 7) :: range' 2 (m + 5)) = r3 m := by
  rw [show range' 2 (m + 5) = range' 2 (m + 4) ++ [m + 6] by
    rw [show m + 5 = (m + 4) + 1 by omega, range'_concat]; congr 2; omega]
  have h := @rotrL_app3 (0 :: (m + 7) :: range' 2 (m + 4)) [m + 6] 1 (by simp) (by simp)
  simpa [r3] using h

theorem map_r3 (m : ℕ) : (r3 m).map (pi3 m) = range (m + 7) := by
  rw [r3, map_cons, map_cons, map_cons]
  have h0 : pi3 m (m + 6) = 0 := by simp [pi3]
  have h1 : pi3 m 0 = 1 := by simp [pi3]
  have h2 : pi3 m (m + 7) = 2 := by simp [pi3]
  rw [h0, h1, h2, map_range'_shift _ 1 _ _ (fun x h1 h2 => by unfold pi3; split_ifs <;> omega)]
  rw [range_eq_range', show m + 7 = (m + 4) + 1 + 1 + 1 by omega]
  simp only [range'_succ]

/-- The kernel names. -/
theorem map_k3 (m : ℕ) : (range' (m + 8) (m + 4)).map (pi3 m) = range' (m + 7) (m + 4) := by
  rw [map_range'_down _ 1 _ _ (fun x h1 h2 => by unfold pi3; split_ifs <;> omega)]
  rw [show m + 8 - 1 = m + 7 by omega]

theorem range_fan (m : ℕ) : range (m + 7) = 0 :: 1 :: range' 2 (m + 5) := by
  rw [range_eq_range', show m + 7 = (m + 5) + 1 + 1 by omega]; simp only [range'_succ]

theorem range'_fan (m : ℕ) : range' (m + 7) (m + 5) = (m + 7) :: range' (m + 8) (m + 4) := by
  rw [show m + 5 = (m + 4) + 1 by omega, range'_succ]

/-- The adjacency edges of the n − 3 fan. -/
def fan3E (m : ℕ) : List (ℕ × ℕ) := ((fanE m).drop 3).map (Prod.map (pi3 m) (pi3 m))

/-- The kernel edges of the n − 3 fan, in `ctrenum` order. -/
def ctr3E (m : ℕ) : List (ℕ × ℕ) := ((ctrFanE m).drop 3).map (Prod.map (pi3 m) (pi3 m))

theorem adjE_r3 (m : ℕ) : adjE (fan3N (m + 6)) (r3 m) (range' (m + 8) (m + 4)) = (fanE m).drop 3 := by
  have h := adjE_fan m
  rw [fanProg_split, range_fan, range'_fan] at h
  rw [← h, adjE, adjE, rot_r3]; rfl

theorem ctrE_r3 (m : ℕ) : ctrE (fan3N (m + 6)) (r3 m) (range' (m + 8) (m + 4)) =
    (ctrFanE m).drop 3 := by
  have h := ctrE_fan m
  rw [fanProg_split, range_fan, range'_fan] at h
  rw [← h, ctrE, ctrE, rot_r3]; rfl

/-- **The adjacency edges of the n − 3 fan**, every `n = m + 6`. -/
theorem adjE_fan3 (m : ℕ) :
    adjE (fan3N (m + 6)) (range (m + 7)) (range' (m + 7) (m + 4)) = fan3E m := by
  rw [← map_r3, ← map_k3, adjE_map, adjE_r3]; rfl

/-- **The kernel edges of the n − 3 fan**, in `ctrenum` order. -/
theorem ctrE_fan3 (m : ℕ) :
    ctrE (fan3N (m + 6)) (range (m + 7)) (range' (m + 7) (m + 4)) = ctr3E m := by
  rw [← map_r3, ← map_k3, ctrE_map, ctrE_r3]; rfl

theorem cprsize_fan3 (m : ℕ) : cprsize (fan3N (m + 6)) = m + 7 := by
  have h := cprsize_fan m; rw [fanProg_split] at h; simpa [cprsize] using h

theorem cpksize_fan3 (m : ℕ) : cpksize (fan3N (m + 6)) = m + 4 := by
  have h := cpksize_fan m; rw [fanProg_split] at h; simp [cpksize] at h; omega

end FourColor
