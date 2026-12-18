import FourColorGeometry.MW.MWProg
import FourColorGeometry.Fan.KerArity

/-! # Mixed wheels: ring and kernel arities from the program, every word

`ringAr_mw`: every ring face has 3 to 6 sides (in fact 3 to 5).
`kerAr_mw`: the wheel faces have 6 or 5 sides as their kind says, the hub `n`. -/

namespace FourColor
namespace MW

open _root_.List

def ar6 (b : Bool) : ℕ := if b then 6 else 5

theorem ringAr_Ys : ∀ j, ringAr (replicate (j + 1) CpStep.Y) = (j + 2) :: 2 :: replicate j 3 ++ [2]
  | 0 => rfl
  | j + 1 => by
    rw [replicate_succ, ringAr, ringAr_Ys j]
    cases j with
    | zero => rfl
    | succ j => simp [ringArStep, replicate_succ]

theorem rot_last (l : List ℕ) (x k : ℕ) (hk : k = l.length) : (l ++ [x]).rotate k = x :: l := by
  subst hk; rw [rotate_append_length_eq]; rfl

theorem ringAr_hub (j : ℕ) : ringAr (hubTail (j + 1)) = replicate (j + 3) 3 := by
  simp only [hubTail, cons_append, nil_append, ringAr]
  rw [ringAr_Ys]
  simp only [ringArStep]
  rw [show (j + 2) :: 2 :: replicate j 3 ++ [2] = ((j + 2) :: 2 :: replicate j 3) ++ [2] by simp,
    rot_last _ _ _ (by simp)]
  cases j with
  | zero => rfl
  | succ j => simp [replicate_succ]

theorem kerAr_hub (j : ℕ) : kerAr (hubTail (j + 1)) = [j + 3] := by
  simp only [hubTail, cons_append, nil_append, kerAr, ringAr]
  rw [ringAr_Ys]
  simp only [ringArStep]
  rw [show (j + 2) :: 2 :: replicate j 3 ++ [2] = ((j + 2) :: 2 :: replicate j 3) ++ [2] by simp,
    rot_last _ _ _ (by simp)]
  rw [show kerAr (replicate (j + 1) CpStep.Y) = [] by
    induction j with
    | zero => rfl
    | succ j ih => rw [replicate_succ, kerAr, ih]]
  rfl

theorem rot1 (x : ℕ) (t : List ℕ) : (x :: t).rotate 1 = t ++ [x] := by
  simp [rotate_cons_succ]

/-- the state after the last block and hub tail -/
theorem ringAr_base (j : ℕ) (last : Bool) :
    ringAr (blkLast last ++ hubTail (j + 1)) =
      2 :: (ar6 last - 1) :: replicate (j + 1) 3 ++ (if last then [4, 3] else [4]) := by
  cases last with
  | false =>
    simp only [blkLast, cons_append, nil_append, ringAr]
    rw [ringAr_hub]
    simp only [replicate_succ, ringArStep, rot1]
    simp [ar6]
  | true =>
    simp only [blkLast, cons_append, nil_append, ringAr]
    rw [ringAr_hub]
    simp only [replicate_succ, ringArStep, rot1]
    simp [ar6]

theorem kerAr_base (j : ℕ) (last : Bool) : kerAr (blkLast last ++ hubTail (j + 1)) = [j + 3] := by
  cases last <;> simp only [blkLast, cons_append, nil_append, kerAr] <;> exact kerAr_hub j

theorem ringAr_six (X : CProg) (h1 h2 : ℕ) (k : ℕ) (T : List ℕ)
    (hX : ringAr X = h1 :: h2 :: 3 :: (replicate k 3 ++ T)) :
    ringAr (blkMid true ++ X) = 2 :: 5 :: replicate k 3 ++ (T ++ [h1 + 1, 4]) := by
  simp only [blkMid, cons_append, nil_append, ringAr]
  rw [hX]
  simp only [ringArStep, rot1]
  rcases k with _ | k
  · cases T with
    | nil => simp
    | cons t T => simp
  · simp [replicate_succ]

theorem ringAr_five (X : CProg) (h1 h2 : ℕ) (k : ℕ) (T : List ℕ)
    (hX : ringAr X = h1 :: h2 :: 3 :: (replicate k 3 ++ T)) :
    ringAr (blkMid false ++ X) = 3 :: 4 :: replicate k 3 ++ (T ++ [h1 + 1]) := by
  simp only [blkMid, cons_append, nil_append, ringAr]
  rw [hX]
  simp only [ringArStep, rot1]
  simp

theorem kerAr_blk (b : Bool) (X : CProg) (h1 h2 : ℕ) (L : List ℕ) (hX : ringAr X = h1 :: h2 :: L) :
    kerAr (blkMid b ++ X) = (h2 + 1) :: kerAr X := by
  cases b <;> simp [blkMid, kerAr, hX]

/-- **The state after each suffix of blocks.** -/
theorem state (j : ℕ) (last : Bool) : ∀ m : List Bool, m.length ≤ j + 1 →
    ∃ h1 T, ringAr (m.flatMap blkMid ++ (blkLast last ++ hubTail (j + 1))) =
      h1 :: (ar6 ((m ++ [last]).headD last) - 1) :: replicate (j + 1 - m.length) 3 ++ T ∧
      (h1 = 2 ∨ h1 = 3) ∧ (∀ a ∈ T, a = 3 ∨ a = 4) ∧ T.headD 0 = 4 ∧ m.length + 1 ≤ T.length ∧
      kerAr (m.flatMap blkMid ++ (blkLast last ++ hubTail (j + 1))) =
        ((m ++ [last]).tail).map ar6 ++ [j + 3]
  | [], _ => by
    refine ⟨2, if last then [4, 3] else [4], ?_, Or.inl rfl, ?_, ?_, ?_, ?_⟩
    · rw [flatMap_nil, nil_append, ringAr_base]; simp
    · cases last <;> simp
    · cases last <;> rfl
    · cases last <;> simp
    · rw [flatMap_nil, nil_append, kerAr_base]; simp
  | b :: m, hl => by
    obtain ⟨h1, T, hr, hh1, hT, hT0, hTl, hk⟩ := state j last m (by simp at hl; omega)
    have hk1 : j + 1 - m.length = (j + 1 - (b :: m).length) + 1 := by simp at hl ⊢; omega
    rw [hk1, replicate_succ, cons_append] at hr
    rw [flatMap_cons, append_assoc]
    cases b with
    | true =>
      refine ⟨2, T ++ [h1 + 1, 4], ?_, Or.inl rfl, ?_, ?_, ?_, ?_⟩
      · rw [ringAr_six _ _ _ _ _ hr]; simp [ar6]
      · intro a ha; simp only [mem_append, mem_cons, not_mem_nil, or_false] at ha
        rcases ha with ha | rfl | rfl
        · exact hT a ha
        · omega
        · exact Or.inr rfl
      · cases T with
        | nil => simp at hTl
        | cons t T => simpa using hT0
      · simp at hTl ⊢; omega
      · rw [kerAr_blk true _ _ _ _ hr, hk]
        cases m <;> simp only [ar6] <;> split_ifs <;> simp_all [ar6]
    | false =>
      refine ⟨3, T ++ [h1 + 1], ?_, Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · rw [ringAr_five _ _ _ _ _ hr]; simp [ar6]
      · intro a ha; simp only [mem_append, mem_cons, not_mem_nil, or_false] at ha
        rcases ha with ha | rfl
        · exact hT a ha
        · omega
      · cases T with
        | nil => simp at hTl
        | cons t T => simpa using hT0
      · simp at hTl ⊢; omega
      · rw [kerAr_blk false _ _ _ _ hr, hk]
        cases m <;> simp only [ar6] <;> split_ifs <;> simp_all [ar6]

theorem mwProg_eq (mid : List Bool) (last : Bool) :
    mwProg mid last = .H :: .R 1 :: .H :: (mid.flatMap blkMid ++ (blkLast last ++ hubTail mid.length)) := by
  simp [mwProg]

/-- **Ring arities of the mixed wheel: 3 to 6.** -/
theorem ringAr_mw (mid : List Bool) (last : Bool) (hm : mid ≠ []) :
    ∀ a ∈ ringAr (mwProg mid last), 3 ≤ a ∧ a ≤ 6 := by
  obtain ⟨j, hj⟩ : ∃ j, mid.length = j + 1 := ⟨mid.length - 1, by have := length_pos_of_ne_nil hm; omega⟩
  obtain ⟨h1, T, hr, hh1, hT, hT0, hTl, -⟩ := state j last mid (by omega)
  rw [mwProg_eq, hj]
  rw [hj, show j + 1 - (j + 1) = 0 by omega, replicate_zero] at hr
  simp only [nil_append, cons_append] at hr
  obtain ⟨t1, t2, T', rfl⟩ : ∃ t1 t2 T', T = t1 :: t2 :: T' := by
    rcases T with _ | ⟨t1, _ | ⟨t2, T'⟩⟩
    · simp at hTl
    · rw [hj] at hTl; simp at hTl
    · exact ⟨_, _, _, rfl⟩
  simp only [ringAr, hr, ringArStep, rot1]
  have ht2 := hT t2 (by simp)
  intro a ha
  simp only [cons_append, mem_cons, mem_append, not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | ha | rfl
  · omega
  · omega
  · omega
  · have := hT a (by simp [ha]); omega
  · omega

/-- **Kernel arities of the mixed wheel.** -/
theorem kerAr_mw (mid : List Bool) (last : Bool) (hm : mid ≠ []) :
    kerAr (mwProg mid last) = (true :: mid ++ [last]).map ar6 ++ [mid.length + 2] := by
  obtain ⟨j, hj⟩ : ∃ j, mid.length = j + 1 := ⟨mid.length - 1, by have := length_pos_of_ne_nil hm; omega⟩
  obtain ⟨h1, T, hr, hh1, hT, hT0, hTl, hk⟩ := state j last mid (by omega)
  rw [mwProg_eq, hj]
  rw [hj, show j + 1 - (j + 1) = 0 by omega, replicate_zero] at hr
  simp only [nil_append, cons_append] at hr
  obtain ⟨t1, T', rfl⟩ : ∃ t1 T', T = t1 :: T' := by
    match T, hTl with
    | t1 :: T', _ => exact ⟨t1, T', rfl⟩
  simp only [headD_cons] at hT0
  subst hT0
  simp only [kerAr, ringAr, hr, ringArStep, rot1, hk]
  obtain ⟨b, m, rfl⟩ := exists_cons_of_ne_nil hm
  cases T' with
  | nil => simp at hTl
  | cons t2 T'' =>
    cases b <;> simp [ar6]

end MW
end FourColor
