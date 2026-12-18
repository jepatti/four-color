import FourColorGeometry.PG.PGProg
import FourColorGeometry.MW.MWArity

/-! # Pentagon wheel with one gap: ring and kernel arities from the program

`ringAr_pg`: every ring face has 3 to 6 sides.  `kerAr_pg`: the `j + 2` wheel faces are
pentagons and the hub has `j + 3` sides. -/

namespace FourColor
namespace PG

open _root_.List MW

theorem ringAr_tail (J : ℕ) :
    ringAr ([.R 1, .Y] ++ hubTail (J + 1)) = 2 :: 4 :: replicate (J + 1) 3 ++ [4] := by
  simp only [cons_append, nil_append, ringAr]
  rw [ringAr_hub]
  simp only [replicate_succ, ringArStep, rot1]
  simp

theorem kerAr_tail (J : ℕ) : kerAr ([.R 1, .Y] ++ hubTail (J + 1)) = [J + 3] := by
  simp only [cons_append, nil_append, kerAr]; exact kerAr_hub J

/-- **The state after `c` pentagon blocks.** -/
theorem stateP (J : ℕ) : ∀ c, c ≤ J →
    ∃ h1 T, ringAr ((replicate c false).flatMap blkMid ++ ([.R 1, .Y] ++ hubTail (J + 1))) =
      h1 :: 4 :: replicate (J + 1 - c) 3 ++ T ∧ (h1 = 2 ∨ h1 = 3) ∧ (∀ a ∈ T, a = 3 ∨ a = 4) ∧ T ≠ [] ∧
      kerAr ((replicate c false).flatMap blkMid ++ ([.R 1, .Y] ++ hubTail (J + 1))) =
        replicate c 5 ++ [J + 3]
  | 0, _ => ⟨2, [4], by rw [replicate_zero, flatMap_nil, nil_append, ringAr_tail]; simp, Or.inl rfl,
      by simp, by simp, by rw [replicate_zero, flatMap_nil, nil_append, kerAr_tail]; rfl⟩
  | c + 1, hc => by
    obtain ⟨h1, T, hr, hh1, hT, hT0, hk⟩ := stateP J c (by omega)
    have e : J + 1 - c = (J + 1 - (c + 1)) + 1 := by omega
    replace hr : ringAr ((replicate c false).flatMap blkMid ++ ([.R 1, .Y] ++ hubTail (J + 1))) =
        h1 :: 4 :: 3 :: (replicate (J + 1 - (c + 1)) 3 ++ T) := by rw [hr, e, replicate_succ]; rfl
    rw [replicate_succ, flatMap_cons, append_assoc]
    refine ⟨3, T ++ [h1 + 1], ?_, Or.inr rfl, ?_, by simp, ?_⟩
    · rw [ringAr_five _ _ _ _ _ hr]
    · intro a ha; simp only [mem_append, mem_cons, not_mem_nil, or_false] at ha
      rcases ha with ha | rfl
      · exact hT a ha
      · omega
    · rw [kerAr_blk false _ _ _ _ hr, hk]; simp [replicate_succ]

theorem pgProg_eq (j : ℕ) :
    pgProg j = .H :: .R 1 :: .H :: ((replicate j false).flatMap blkMid ++ ([.R 1, .Y] ++ hubTail (j + 1))) := by
  simp [pgProg]

/-- **Ring arities of the gap configuration: 3 to 6.** -/
theorem ringAr_pg (j : ℕ) : ∀ a ∈ ringAr (pgProg j), 3 ≤ a ∧ a ≤ 6 := by
  obtain ⟨h1, T, hr, hh1, hT, hT0, -⟩ := stateP j j le_rfl
  rw [show j + 1 - j = 1 by omega, replicate_one] at hr
  obtain ⟨t1, T', rfl⟩ := exists_cons_of_ne_nil hT0
  rw [pgProg_eq]
  have hr' : ringAr ((replicate j false).flatMap blkMid ++ ([.R 1, .Y] ++ hubTail (j + 1))) =
      h1 :: 4 :: 3 :: t1 :: T' := by rw [hr]; rfl
  simp only [ringAr, hr', ringArStep, rot1]
  have ht1 := hT t1 (by simp)
  intro a ha
  simp only [cons_append, mem_cons, mem_append, not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | ha | rfl
  · omega
  · omega
  · omega
  · have := hT a (by simp [ha]); omega
  · omega

/-- **Kernel arities of the gap configuration**: `j + 2` pentagons, then the hub. -/
theorem kerAr_pg (j : ℕ) : kerAr (pgProg j) = replicate (j + 2) 5 ++ [j + 3] := by
  obtain ⟨h1, T, hr, hh1, hT, hT0, hk⟩ := stateP j j le_rfl
  rw [show j + 1 - j = 1 by omega, replicate_one] at hr
  obtain ⟨t1, T', rfl⟩ := exists_cons_of_ne_nil hT0
  rw [pgProg_eq]
  have hr' : ringAr ((replicate j false).flatMap blkMid ++ ([.R 1, .Y] ++ hubTail (j + 1))) =
      h1 :: 4 :: 3 :: t1 :: T' := by rw [hr]; rfl
  simp only [kerAr, ringAr, hr', ringArStep, rot1, hk]
  simp [replicate_succ]

end PG
end FourColor
