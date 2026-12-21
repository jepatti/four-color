import FourColor.Genred.Fan.FanAllN
import FourColor.CfContract

/-! # The sparse contract of the odd n - 2 fan is valid for every n

`cfctr` (the port's contracted-map compiler) succeeds on the fan program with the
contract cc* for every odd hub size `n = 2U + 7`; evaluated symbolically. -/

namespace FourColor

open _root_.List

local notation:max "F" k:max => replicate k false

/-- `cfctr` succeeds. -/
def CtrOK (cp : CProg) (mr mc : List Bool) : Prop := (cfctr cp mr mc).isSome = true

theorem ctrOK_R {i : ℕ} {cp : CProg} {mr mc : List Bool} (h : CtrOK cp (rotrMask i mr) mc) :
    CtrOK (.R i :: cp) mr mc := by
  simp only [CtrOK, cfctr_R, Option.isSome_map] at h ⊢; exact h

theorem ctrOK_Y {s : CpStep} {cp : CProg} {b₁ b₂ b₃ : Bool} {mr mc : List Bool}
    (hs : notSparse b₁ b₂ b₃ = false) (h : CtrOK (s :: cp) (b₃ :: mr) mc) :
    CtrOK (.Y :: s :: cp) (b₁ :: b₂ :: mr) (b₃ :: mc) := by
  simp only [CtrOK, cfctr_Y_cons, hs, Bool.false_eq_true, if_false, Option.isSome_map] at h ⊢
  exact h

theorem ctrOK_Y1 {b₁ b₂ b₃ : Bool} {mr mc : List Bool} (hs : notSparse b₁ b₂ b₃ = false) :
    CtrOK [.Y] (b₁ :: b₂ :: b₃ :: mr) mc := by
  simp [CtrOK, cfctr_Y_nil, hs]

theorem ctrOK_H {cp : CProg} {b₁ b₂ b₃ b₄ b₅ : Bool} {mr mc : List Bool}
    (h1 : notSparse b₃ b₁ b₄ = false) (h2 : notSparse b₃ b₂ b₅ = false)
    (h3 : (b₁ && b₂ && mr.all id) = false) (h : CtrOK cp (b₄ :: b₅ :: mr) mc) :
    CtrOK (.H :: cp) (b₁ :: b₂ :: mr) (b₃ :: b₄ :: b₅ :: mc) := by
  simp only [CtrOK, cfctr_H, h1, h2, h3, Bool.or_false, Bool.false_eq_true, if_false,
    Option.isSome_map] at h ⊢
  exact h

/-- `(true, false)` repeated. -/
def tf (j : ℕ) : List Bool := (replicate j [true, false]).flatten

theorem tf_succ (j : ℕ) : tf (j + 1) = true :: false :: tf j := by simp [tf, replicate_succ]

theorem tail_ctr (j : ℕ) :
    CtrOK (replicate (2 * j + 1) CpStep.Y) (F (2 * j + 2) ++ [true]) (tf j) ∧
    CtrOK (replicate (2 * j + 2) CpStep.Y) (true :: F (2 * j + 2) ++ [true]) (false :: tf j) := by
  induction j with
  | zero => exact ⟨ctrOK_Y1 rfl, ctrOK_Y rfl (ctrOK_Y1 rfl)⟩
  | succ j ih =>
    have hQ : CtrOK (replicate (2 * (j + 1) + 1) CpStep.Y) (F (2 * (j + 1) + 2) ++ [true])
        (tf (j + 1)) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, replicate_succ,
        show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega, tf_succ]
      rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, replicate_succ]
      have := ih.2
      rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, replicate_succ] at this
      exact ctrOK_Y rfl this
    refine ⟨hQ, ?_⟩
    rw [show 2 * (j + 1) + 2 = (2 * (j + 1) + 1) + 1 by omega, replicate_succ]
    have := hQ
    rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, replicate_succ] at this ⊢
    exact ctrOK_Y rfl this

theorem rest_ctr (U : ℕ) :
    CtrOK (fanRest (2 * U + 1)) (false :: false :: true :: F (2 * U + 3)) (false :: tf (U + 1)) := by
  rw [fanRest]
  apply ctrOK_Y rfl
  apply ctrOK_R
  have h1 : rotrMask (2 * U + 1 + 2) (false :: true :: F (2 * U + 3)) = F (2 * U + 4) ++ [true] := by
    rw [rotrMask_eq _ _ (by simp)]
    simp only [length_cons, length_replicate, show 2 * U + 3 + 1 + 1 - (2 * U + 1 + 2) = 2 by omega,
      rotate_cons_succ, rotate_zero]
    try simp [replicate_succ']
  rw [h1]
  have := (tail_ctr (U + 1)).1
  rw [show 2 * (U + 1) + 1 = 2 * U + 1 + 2 by omega, show 2 * (U + 1) + 2 = 2 * U + 4 by omega] at this
  exact this

theorem rotrMask_one_left (c : ℕ) (x : Bool) (l : List Bool) (hc : c + 1 = l.length + 1) :
    rotrMask c (x :: l) = l ++ [x] := by
  rw [rotrMask_eq _ _ (by simp; omega)]
  simp only [length_cons, show l.length + 1 - c = 1 by omega, rotate_cons_succ, rotate_zero]

theorem pair_step (U a b : ℕ) (hL : a + 4 + b = 2 * U + 6) (X : CProg) (mc : List Bool)
    (h : CtrOK X (F (a + 1) ++ true :: F (b + 2)) mc) :
    CtrOK (.H :: .R (2 * U + 5) :: .H :: .R (2 * U + 5) :: X) (F (a + 3) ++ true :: F b)
      (false :: false :: true :: false :: false :: false :: mc) := by
  show CtrOK _ (false :: false :: (F (a + 1) ++ true :: F b)) _
  apply ctrOK_H rfl rfl rfl
  apply ctrOK_R
  rw [rotrMask_one_left _ _ _ (by simp; omega)]
  show CtrOK _ (true :: false :: (F a ++ true :: F b ++ [false])) _
  apply ctrOK_H rfl rfl rfl
  apply ctrOK_R
  rw [rotrMask_one_left _ _ _ (by simp; omega)]
  have e : (false :: (F a ++ true :: F b ++ [false])) ++ [false] = F (a + 1) ++ true :: F (b + 2) := by
    rw [replicate_succ, replicate_succ', replicate_succ']
    simp
  rw [e]; exact h

/-- The pattern `001000`, `k` times. -/
def sixes (k : ℕ) : List Bool := (replicate k [false, false, true, false, false, false]).flatten

theorem pairs_ctr (U : ℕ) (X : CProg) (mc : List Bool) : ∀ k b, 2 * k + 3 + b = 2 * U + 6 →
    CtrOK X (F 2 ++ true :: F (b + 2 * k)) mc →
    CtrOK (fanBlocks (2 * U + 1) (2 * k) ++ X) (F (2 * k + 2) ++ true :: F b) (sixes k ++ mc) := by
  intro k
  induction k with
  | zero => intro b _ h; simpa [fanBlocks, sixes] using h
  | succ k ih =>
    intro b hb h
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, fanBlocks_succ, fanBlocks_succ,
      show 2 * U + 1 + 4 = 2 * U + 5 by omega]
    have hs : sixes (k + 1) ++ mc =
        false :: false :: true :: false :: false :: false :: (sixes k ++ mc) := by
      simp [sixes, replicate_succ]
    rw [hs, show 2 * k + 1 + 1 + 2 = (2 * k + 1) + 3 by omega]
    apply pair_step U (2 * k + 1) b (by omega)
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    exact ih (b + 2) (by omega) (by rw [show b + 2 + 2 * k = b + 2 * (k + 1) by omega]; exact h)

/-- The contract mask of the odd fan `n = 2U + 7`, as a list. -/
def fanCtrMask (U : ℕ) : List Bool :=
  [false, true, true, false, false, false, true, false, false, true, false, false, false, false] ++
    sixes (U + 1) ++ false :: tf (U + 1)

/-- **`cfctr` succeeds on the odd fan for every `n = 2U + 7`.** -/
theorem fan_ctr (U : ℕ) : CtrOK (fanProg (2 * U + 7)) (F (2 * U + 8)) (fanCtrMask U) := by
  rw [show 2 * U + 7 = (2 * U + 1) + 6 by omega, fanProg_eq, fanCtrMask]
  simp only [cons_append, nil_append, append_assoc]
  -- 1: H
  show CtrOK _ (false :: false :: F (2 * U + 6)) _
  apply ctrOK_H rfl rfl rfl
  -- 2: R 1
  apply ctrOK_R
  rw [show rotrMask 1 (true :: true :: F (2 * U + 6)) = false :: true :: true :: F (2 * U + 5) by
    rw [rotrMask_eq _ _ (by simp)]
    rw [show true :: true :: F (2 * U + 6) = (true :: true :: F (2 * U + 5)) ++ [false] by
      simp [replicate_succ'], rotR' (by simp)]; rfl]
  -- 3: H
  apply ctrOK_H rfl rfl rfl
  -- 4: R 2
  apply ctrOK_R
  rw [show rotrMask 2 (false :: false :: true :: F (2 * U + 5)) =
      false :: false :: false :: false :: true :: F (2 * U + 3) by
    rw [rotrMask_eq _ _ (by simp)]
    rw [show false :: false :: true :: F (2 * U + 5) = (false :: false :: true :: F (2 * U + 3)) ++
      [false, false] by simp [replicate_succ'], rotR' (by simp)]; rfl]
  -- 5: H
  apply ctrOK_H rfl rfl rfl
  -- 6: R (2U + 7)
  apply ctrOK_R
  rw [show 2 * U + 1 + 6 = 2 * U + 7 by omega, rotrMask_one_left _ _ _ (by simp)]
  -- 7: Y
  show CtrOK _ (false :: false :: (false :: true :: (F (2 * U + 3) ++ [false]))) _
  apply ctrOK_Y rfl
  -- 8: R (2U + 5)
  apply ctrOK_R
  rw [show rotrMask (2 * U + 1 + 4) (true :: false :: true :: (F (2 * U + 3) ++ [false])) =
      true :: false :: (F (2 * U + 3) ++ [true, false]) by
    rw [rotrMask_eq _ _ (by simp)]
    simp only [length_cons, length_append, length_replicate, length_singleton,
      show 2 * U + 3 + 1 + 1 + 1 + 1 - (2 * U + 1 + 4) = 2 by omega, rotate_cons_succ, rotate_zero]
    simp [replicate_succ', cons_replicate_append]]
  -- 9: H
  apply ctrOK_H rfl rfl rfl
  -- 10: R 1
  apply ctrOK_R
  rw [show rotrMask 1 (false :: false :: (F (2 * U + 3) ++ [true, false])) =
      false :: false :: false :: (F (2 * U + 3) ++ [true]) by
    rw [rotrMask_eq _ _ (by simp)]
    rw [show false :: false :: (F (2 * U + 3) ++ [true, false]) =
      (false :: false :: (F (2 * U + 3) ++ [true])) ++ [false] by simp, rotR' (by simp)]; rfl]
  -- 11: Y
  apply ctrOK_Y rfl
  -- 12: R (2U + 5)
  apply ctrOK_R
  rw [rotrMask_one_left _ _ _ (by simp)]
  have h := pairs_ctr U (fanRest (2 * U + 1)) (false :: tf (U + 1)) (U + 1) 1 (by omega)
    (by
      have := rest_ctr U
      rw [show 1 + 2 * (U + 1) = 2 * U + 3 by omega]
      exact this)
  rw [show 2 * (U + 1) = 2 * U + 2 by omega, show 2 * U + 1 + 1 = 2 * U + 2 by omega] at h
  have e : false :: (F (2 * U + 3) ++ [true]) ++ [false] = F (2 * U + 2 + 2) ++ true :: F 1 := by
    simp only [cons_append, append_assoc, singleton_append]
    rfl
  rw [show 2 * U + 1 + 1 = 2 * U + 2 by omega, e]
  exact h

/-! ### The contract list cc* and its mask -/

/-- The contract cc* of the odd fan `n = 2U + 7`, as kernel edge indices. -/
def fanCC (U : ℕ) : List ℕ :=
  [1, 2, 6, 9, 16] ++ (range U).map (fun i => 22 + 6 * i) ++ [6 * U + 21] ++
    (range U).map (fun i => 6 * U + 23 + 2 * i)

theorem mem_fanCC (U x : ℕ) : x ∈ fanCC U ↔ (x = 1 ∨ x = 2 ∨ x = 6 ∨ x = 9 ∨ x = 16) ∨
    (∃ j, j < U ∧ 22 + 6 * j = x) ∨ x = 6 * U + 21 ∨ (∃ j, j < U ∧ 6 * U + 23 + 2 * j = x) := by
  simp [fanCC, or_assoc]

theorem ctrmaskRec_add (cci : List ℕ) (i a b : ℕ) :
    ctrmaskRec cci i (a + b) = ctrmaskRec cci i a ++ ctrmaskRec cci (i + a) b := by
  induction a generalizing i with
  | zero => simp [ctrmaskRec]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [ctrmaskRec, ih, cons_append]
    rw [show i + 1 + a = i + (a + 1) by omega]

theorem ctrmsize_Ys (k : ℕ) : ctrmsize (replicate (k + 1) CpStep.Y) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [replicate_succ, replicate_succ, ctrmsize, ← replicate_succ, ih]

theorem ctrmsize_blocks (m j : ℕ) (X : CProg) :
    ctrmsize (fanBlocks m j ++ X) = 3 * j + ctrmsize X := by
  induction j with
  | zero => simp [fanBlocks]
  | succ j ih => rw [fanBlocks_succ, ctrmsize, ctrmsize_R, ih]; ring

theorem ctrmsize_fan (U : ℕ) : ctrmsize (fanProg (2 * U + 7)) = 14 + 6 * (U + 1) + (2 * U + 3) := by
  rw [show 2 * U + 7 = (2 * U + 1) + 6 by omega, fanProg_eq]
  simp only [ctrmsize, ctrmsize_R, ctrmsize_blocks, fanRest]
  rw [show 2 * U + 1 + 2 = (2 * U + 2) + 1 by omega, ctrmsize_Ys]
  omega

theorem not_mem_fanCC {U x : ℕ} (h1 : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 6 ∧ x ≠ 9 ∧ x ≠ 16)
    (h2 : ∀ j, j < U → 22 + 6 * j ≠ x) (h3 : x ≠ 6 * U + 21)
    (h4 : ∀ j, j < U → 6 * U + 23 + 2 * j ≠ x) : decide (x ∈ fanCC U) = false := by
  rw [decide_eq_false_iff_not, mem_fanCC]
  rintro ((h | h | h | h | h) | ⟨j, hj, h⟩ | h | ⟨j, hj, h⟩)
  all_goals first | omega | exact h2 j hj h | exact h4 j hj h

theorem ctrmaskRec_six (cci : List ℕ) (i : ℕ) : ctrmaskRec cci i 6 =
    [decide (i ∈ cci), decide (i + 1 ∈ cci), decide (i + 1 + 1 ∈ cci), decide (i + 1 + 1 + 1 ∈ cci),
      decide (i + 1 + 1 + 1 + 1 ∈ cci), decide (i + 1 + 1 + 1 + 1 + 1 ∈ cci)] := rfl

theorem ctrmaskRec_two (cci : List ℕ) (i : ℕ) : ctrmaskRec cci i 2 =
    [decide (i ∈ cci), decide (i + 1 ∈ cci)] := rfl

theorem seg_six (U k : ℕ) (hk : k ≤ U) :
    ctrmaskRec (fanCC U) (14 + 6 * k) 6 = [false, false, true, false, false, false] := by
  rw [ctrmaskRec_six]
  have ht : decide (14 + 6 * k + 1 + 1 ∈ fanCC U) = true := by
    rw [decide_eq_true_iff, mem_fanCC]
    rcases k with _ | k
    · simp
    · exact Or.inr (Or.inl ⟨k, by omega, by omega⟩)
  rw [ht]
  simp only [cons.injEq, and_true]
  refine ⟨?_, ?_, trivial, ?_, ?_, ?_⟩ <;>
    exact not_mem_fanCC (by omega) (fun j _ => by omega) (by omega) (fun j _ => by omega)

theorem segs (U : ℕ) : ∀ k, k ≤ U + 1 → ctrmaskRec (fanCC U) 14 (6 * k) = sixes k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [show 6 * (k + 1) = 6 * k + 6 by ring, ctrmaskRec_add, ih (by omega), seg_six U k (by omega)]
    simp [sixes, replicate_succ']

theorem seg_two (U k : ℕ) (hk : k ≤ U) :
    ctrmaskRec (fanCC U) (6 * U + 21 + 2 * k) 2 = [true, false] := by
  rw [ctrmaskRec_two]
  have ht : decide (6 * U + 21 + 2 * k ∈ fanCC U) = true := by
    rw [decide_eq_true_iff, mem_fanCC]
    rcases k with _ | k
    · simp
    · exact Or.inr (Or.inr (Or.inr ⟨k, by omega, by omega⟩))
  rw [ht, not_mem_fanCC (by omega) (fun j _ => by omega) (by omega) (fun j _ => by omega)]

theorem tf_succ' (j : ℕ) : tf (j + 1) = tf j ++ [true, false] := by
  simp [tf, replicate_succ']

theorem tails (U : ℕ) : ∀ k, k ≤ U + 1 → ctrmaskRec (fanCC U) (6 * U + 21) (2 * k) = tf k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, ctrmaskRec_add, ih (by omega), seg_two U k (by omega),
      tf_succ']

theorem ctrmaskRec_congr (A B : List ℕ) : ∀ i n, (∀ x, i ≤ x → x < i + n → (x ∈ A ↔ x ∈ B)) →
    ctrmaskRec A i n = ctrmaskRec B i n := by
  intro i n
  induction n generalizing i with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [ctrmaskRec]
    rw [ih (i + 1) (fun x h1 h2 => h x (by omega) (by omega)),
      show decide (i ∈ A) = decide (i ∈ B) from by
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_iff]; exact h i le_rfl (by omega)]

/-- **The mask of cc*.** -/
theorem fan_ctrmask (U : ℕ) : ctrmask (fanProg (2 * U + 7)) (fanCC U) = fanCtrMask U := by
  rw [ctrmask, ctrmsize_fan, ctrmaskRec_add, ctrmaskRec_add, segs U (U + 1) le_rfl, fanCtrMask]
  have hhead : ctrmaskRec (fanCC U) 0 14 =
      [false, true, true, false, false, false, true, false, false, true, false, false, false, false] := by
    rw [ctrmaskRec_congr (fanCC U) [1, 2, 6, 9, 16] 0 14 (fun x _ hx => by
      simp only [mem_fanCC]
      constructor
      · rintro ((h | h | h | h | h) | ⟨j, hj, h⟩ | h | ⟨j, hj, h⟩) <;> simp [h] <;> omega
      · intro h; left; simpa using h)]
    rfl
  rw [hhead]
  have htail : ctrmaskRec (fanCC U) (0 + 14 + 6 * (U + 1)) (2 * U + 3) = false :: tf (U + 1) := by
    rw [show 2 * U + 3 = 1 + 2 * (U + 1) by omega, ctrmaskRec_add,
      show 0 + 14 + 6 * (U + 1) + 1 = 6 * U + 21 by omega, tails U (U + 1) le_rfl]
    rw [show ctrmaskRec (fanCC U) (0 + 14 + 6 * (U + 1)) 1 =
      [decide (0 + 14 + 6 * (U + 1) ∈ fanCC U)] from rfl,
      not_mem_fanCC (by omega) (fun j _ => by omega) (by omega) (fun j _ => by omega)]
    rfl
  rw [show 0 + (14 + 6 * (U + 1)) = 0 + 14 + 6 * (U + 1) by ring, htail]

end FourColor

namespace FourColor

/-- The odd fan configuration with the contract cc*, hub size `n = 2U + 7`. -/
def cfFanOdd (U : ℕ) : Config := ⟨false, fanCC U, fanProg (2 * U + 7)⟩

/-- **The contract cc* compiles for every odd hub size `n ≥ 7`.** -/
theorem cfctr_fanOdd (U : ℕ) : ∃ cpc, cfctr (cfFanOdd U).prog
    (List.replicate (cprsize (cfFanOdd U).prog) false) (cfcontractMask (cfFanOdd U)) = some cpc := by
  have h := fan_ctr U
  simp only [cfFanOdd, cfcontractMask, fan_ctrmask,
    show 2 * U + 7 = (2 * U + 1) + 6 by omega, cprsize_fan] at h ⊢
  rw [show 2 * U + 1 + 7 = 2 * U + 8 by omega]
  exact Option.isSome_iff_exists.mp h

/-- The odd fan configurations we built by hand are instances. -/
example : cfFanOdd 0 = ⟨false, [1, 2, 6, 9, 16, 21], fanProg 7⟩ := rfl
example : cfFanOdd 3 = ⟨false, [1, 2, 6, 9, 16, 22, 28, 34, 39, 41, 43, 45], fanProg 13⟩ := rfl

end FourColor

#print axioms FourColor.cfctr_fanOdd
