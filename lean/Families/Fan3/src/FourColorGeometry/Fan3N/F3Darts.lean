import FourColorGeometry.Fan3N.F3Near
import FourColorGeometry.Fan.FanDarts

/-! # The contract of the n − 3 fan, every `n = m + 6`, and its lifted darts

Even `n` (JE): the hub is merged with stretch positions `0, 3, 5, .., k − 1`, through the
fives `f_0, f_2, f_4, ..` (the last one is the end five).  Odd `n` (R1): the hub is merged with
`0, 3, 5, .., k − 4`, and stretch position `k − 2` with `h_a` through the end five.
In positions: `3 – f₀ – hub`, `5 + t – (m + 10 + t) – hub` for odd `t < m`, and
even: `m + 6 – (m + 8) – hub`; odd: `m + 5 – (m + 8) – 0`. -/

namespace FourColor

open _root_.List

/-- Indices (in `ctr3E` order) of the contract edges. -/
def CC3 (m x : ℕ) : Prop :=
  (m % 2 = 0 ∧ (x = 3 ∨ x = 6)) ∨ (m % 2 = 1 ∧ (x = 4 ∨ x = 5)) ∨ x = 7 ∨ x = 10 ∨
  (16 ≤ x ∧ x < 3 * m + 13 ∧ x % 6 = 4) ∨ (3 * m + 16 ≤ x ∧ x < 4 * m + 15 ∧ (x - (3 * m + 15)) % 2 = 1)

instance (m x : ℕ) : Decidable (CC3 m x) := by unfold CC3; infer_instance

def fan3CC (m : ℕ) : List ℕ := (range (4 * m + 16)).filter fun x => decide (CC3 m x)

theorem mem_fan3CC {m x : ℕ} : x ∈ fan3CC m ↔ CC3 m x := by
  simp only [fan3CC, mem_filter, mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨?_, h⟩; unfold CC3 at h; omega

/-- The n − 3 fan with hub degree `m + 6` and its contract. -/
def cfFan3N (m : ℕ) : Config := ⟨false, fan3CC m, fan3N (m + 6)⟩

theorem cfFan3N_prog (m : ℕ) : (cfFan3N m).prog = fan3N (m + 6) := rfl

theorem fan3N_eq (m : ℕ) : fan3N (m + 6) =
    .H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y ::
      .R (m + 4) :: (fanBlocks m (m + 1) ++ fanRest m) := by
  have h := fanProg_eq m
  rw [fanProg_split] at h
  simpa using h

theorem fan3N_isConfig (n : ℕ) (h : 6 ≤ n) : ConfigProg (fan3N n) := by
  have hf := fanProg_isConfig n h
  rw [fanProg_split] at hf
  refine ⟨fun s hs => hf.1 s (mem_cons_of_mem _ (mem_cons_of_mem _ hs)), ?_⟩
  have h2 := hf.2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [fan3N_eq] at h2 ⊢
  simpa [getLast?_cons_cons] using h2

theorem ctrmsize_fan3 (m : ℕ) : ctrmsize (fan3N (m + 6)) = 4 * m + 16 := by
  rw [fan3N_eq]
  simp only [ctrmsize, ctrmsize_R, ctrmsize_blocks, fanRest]
  rw [show m + 2 = (m + 1) + 1 by omega, ctrmsize_Ys]
  omega

theorem length_ctr3E (m : ℕ) : (ctr3E m).length = 4 * m + 16 := by
  simp [ctr3E, length_ctrFanE]

theorem getD_ctr3E (m i : ℕ) (hi : i + 3 < 4 * m + 19) :
    (ctr3E m).getD i (0, 0) = Prod.map (pi3 m) (pi3 m) ((ctrFanE m).getD (i + 3) (0, 0)) := by
  rw [ctr3E, getD_eq_getElem?_getD, getElem?_map, getElem?_drop, getD_eq_getElem?_getD,
    getElem?_eq_getElem (by rw [length_ctrFanE]; omega)]
  simp only [Option.map_some, Option.getD_some, add_comm 3 i]
  rw [getElem?_eq_getElem (by rw [length_ctrFanE]; omega)]; rfl

/-- The contract edges, in positions. -/
def Sp3 (m x y : ℕ) : Prop :=
  (m % 2 = 0 ∧ ((x = m + 6 ∧ y = m + 8) ∨ (x = m + 8 ∧ y = m + 7))) ∨
  (m % 2 = 1 ∧ ((x = m + 5 ∧ y = m + 8) ∨ (x = 0 ∧ y = m + 8))) ∨
  (x = 3 ∧ y = m + 9) ∨ (x = m + 7 ∧ y = m + 9) ∨
  (5 ≤ x ∧ x < m + 5 ∧ x % 2 = 0 ∧ y = x + m + 5) ∨
  (x = m + 7 ∧ m + 11 ≤ y ∧ y < 2 * m + 10 ∧ (y - (m + 10)) % 2 = 1)

def SpS3 (m x y : ℕ) : Prop := Sp3 m x y ∨ Sp3 m y x

theorem SpS3.symm {m x y : ℕ} (h : SpS3 m x y) : SpS3 m y x := Or.symm h

theorem sp3_of_cc {m i : ℕ} (hi : CC3 m i) :
    Sp3 m ((ctr3E m).getD i (0, 0)).1 ((ctr3E m).getD i (0, 0)).2 := by
  have hA : (cheadE m).length = 14 := rfl
  have hB : (cblocksE m 0 (m + 1)).length = 3 * (m + 1) := length_cblocksE _ _ _
  have head : ∀ j, j < 14 → (ctrFanE m).getD j (0, 0) = (cheadE m).getD j (0, 0) := by
    intro j hj
    rw [ctrFanE, append_assoc, gD_app_left _ _ _ _ (by rw [hA]; exact hj)]
  have blk : ∀ t, t ≤ m → (ctrFanE m).getD (14 + (3 * t + 2)) (0, 0) = (4 + t, kf m (4 + t)) := by
    intro t ht
    rw [ctrFanE, append_assoc, gD_app_right _ _ _ _ (by rw [hA]; omega), hA,
      show 14 + (3 * t + 2) - 14 = 3 * t + 2 by omega,
      gD_app_left _ _ _ _ (by rw [hB]; omega), getD_cblocksE m (m + 1) 0 t (by omega)]
  have tl : ∀ t, t ≤ m → (ctrFanE m).getD (14 + 3 * (m + 1) + (t + 1)) (0, 0) =
      (kf m 1, kf m (4 + t)) := by
    intro t ht
    rw [ctrFanE, gD_app_right _ _ _ _ (by simp [hA, hB]),
      show (cheadE m ++ cblocksE m 0 (m + 1)).length = 14 + 3 * (m + 1) by simp [hA, hB],
      show 14 + 3 * (m + 1) + (t + 1) - (14 + 3 * (m + 1)) = t + 1 by omega, getD_ctailE _ _ ht]
  have hd : ∀ i, i + 3 < 4 * m + 19 → ∀ a b, (ctrFanE m).getD (i + 3) (0, 0) = (a, b) →
      Sp3 m (pi3 m a) (pi3 m b) → Sp3 m ((ctr3E m).getD i (0, 0)).1 ((ctr3E m).getD i (0, 0)).2 := by
    intro i hi a b h hs
    rw [getD_ctr3E m i hi, h]; exact hs
  unfold CC3 at hi
  rcases hi with ⟨hm, rfl | rfl⟩ | ⟨hm, rfl | rfl⟩ | rfl | rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine hd 3 (by omega) _ _ (head 6 (by omega)) ?_
    simp only [cheadE, kf, getD_cons_succ, getD_cons_zero]
    rw [pi3_mid (by omega) le_rfl, pi3_hi (by omega)]; unfold Sp3; omega
  · refine hd 6 (by omega) _ _ (head 9 (by omega)) ?_
    simp only [cheadE, kf, getD_cons_succ, getD_cons_zero]
    rw [pi3_hi (by omega), pi3_hi (by omega)]; unfold Sp3; omega
  · refine hd 4 (by omega) _ _ (head 7 (by omega)) ?_
    simp only [cheadE, kf, getD_cons_succ, getD_cons_zero]
    rw [pi3_mid (by omega) (by omega), pi3_hi (by omega)]; unfold Sp3; omega
  · refine hd 5 (by omega) _ _ (head 8 (by omega)) ?_
    simp only [cheadE, kf, getD_cons_succ, getD_cons_zero]
    rw [pi3_m6, pi3_hi (by omega)]; unfold Sp3; omega
  · refine hd 7 (by omega) _ _ (head 10 (by omega)) ?_
    simp only [cheadE, kf, getD_cons_succ, getD_cons_zero]
    rw [pi3_mid (by omega) (by omega), pi3_hi (by omega)]; unfold Sp3; omega
  · refine hd 10 (by omega) _ _ (head 13 (by omega)) ?_
    simp only [cheadE, kf, getD_cons_succ, getD_cons_zero]
    rw [pi3_hi (by omega), pi3_hi (by omega)]; unfold Sp3; omega
  · obtain ⟨t, rfl⟩ : ∃ t, i = 3 * t + 13 := ⟨(i - 13) / 3, by omega⟩
    refine hd _ (by omega) _ _ (by rw [show 3 * t + 13 + 3 = 14 + (3 * t + 2) by omega, blk t (by omega)]) ?_
    try simp only [kf]
    rw [pi3_mid (by omega) (by omega), pi3_hi (by omega)]; unfold Sp3; omega
  · obtain ⟨t, rfl⟩ : ∃ t, i = 3 * m + 15 + t := ⟨i - (3 * m + 15), by omega⟩
    refine hd _ (by omega) _ _ (by
      rw [show 3 * m + 15 + t + 3 = 14 + 3 * (m + 1) + (t + 1) by omega, tl t (by omega)]) ?_
    try simp only [kf]
    rw [pi3_hi (by omega), pi3_hi (by omega)]; unfold Sp3; omega

end FourColor
