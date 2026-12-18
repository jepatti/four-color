import FourColorGeometry.Franklin.FrEdges
import FourColorGeometry.Fan.FanRingAr
import FourColorGeometry.Fan.KerArity
import FourColorGeometry.Fan.RingArity
import FourColorGeometry.Fan.FanAllN

/-! # Franklin's wheel: sizes, configuration program, ring and kernel arities, every `n = m + 5` -/

namespace FourColor

open _root_.List

theorem frBlocks_mem (m : ℕ) : ∀ i j, ∀ s ∈ frBlocks m j i, s = .R 3 ∨ s = .H ∨ s = .Y ∨ ∃ n, s = .R n
  | 0, _ => by simp [frBlocks]
  | i + 1, j => by
    intro s hs
    simp only [frBlocks, frBlk, mem_append, mem_cons, not_mem_nil, or_false] at hs
    rcases hs with (rfl | rfl | rfl | rfl) | hs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact frBlocks_mem m i (j + 1) s hs

theorem RYH_frN (m : ℕ) : RYH (frN m) := by
  intro s hs
  simp only [frN, frTail, mem_append, mem_cons, not_mem_nil, or_false, mem_replicate] at hs
  rcases hs with ((rfl | rfl | rfl | rfl | rfl) | hs) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩
  all_goals first | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inl rfl) | exact Or.inl ⟨_, rfl⟩ | skip
  rcases frBlocks_mem m _ _ s hs with rfl | rfl | rfl | ⟨n, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨_, rfl⟩

theorem frN_isConfig (m : ℕ) : ConfigProg (frN m) := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rcases RYH_frN m s hs with ⟨n, rfl⟩ | rfl | rfl <;> trivial
  · rw [frN, frTail, getLast?_append, getLast?_append, getLast?_replicate]
    simp

theorem cprsize_blocks_fr (m : ℕ) (X : CProg) : ∀ i j, cprsize (frBlocks m j i ++ X) = i + cprsize X
  | 0, _ => by simp [frBlocks]
  | i + 1, j => by
    simp only [frBlocks, frBlk, cons_append, nil_append, append_assoc]
    show cprsize (frBlocks m (j + 1) i ++ X) + 1 = _
    rw [cprsize_blocks_fr m X i (j + 1)]; omega

theorem cpksize_blocks_fr (m : ℕ) (X : CProg) : ∀ i j, cpksize (frBlocks m j i ++ X) = i + cpksize X
  | 0, _ => by simp [frBlocks]
  | i + 1, j => by
    simp only [frBlocks, frBlk, cons_append, nil_append, append_assoc]
    show cpksize (frBlocks m (j + 1) i ++ X) + 1 = _
    rw [cpksize_blocks_fr m X i (j + 1)]; omega

theorem cprsize_frN (m : ℕ) : cprsize (frN m) = 2 * m + 8 := by
  rw [frN, append_assoc]
  show cprsize (frBlocks m 0 (m + 1) ++ frTail m) + 1 = _
  rw [cprsize_blocks_fr, frTail]
  show m + 1 + (cprsize (replicate (m + 3) CpStep.Y) + 1) + 1 = _
  rw [cprsize_Ys]; omega

theorem cpksize_frN (m : ℕ) : cpksize (frN m) = m + 6 := by
  rw [frN, append_assoc]
  show cpksize (frBlocks m 0 (m + 1) ++ frTail m) + 1 + 1 = _
  rw [cpksize_blocks_fr, frTail]
  show m + 1 + (cpksize (replicate (m + 3) CpStep.Y) + 1 + 1 + 1) + 1 + 1 = _
  rw [cpksize_Ys]

theorem ctrmsize_Ys : ∀ k, ctrmsize (replicate (k + 1) CpStep.Y) = k
  | 0 => rfl
  | k + 1 => by
    rw [replicate_succ, replicate_succ]
    show ctrmsize (CpStep.Y :: replicate k CpStep.Y) + 1 = _
    rw [← replicate_succ, ctrmsize_Ys k]

theorem ctrmsize_blocks_fr (m : ℕ) (s : CpStep) (X : CProg) : ∀ i j,
    ctrmsize (frBlocks m j i ++ s :: X) = 4 * i + ctrmsize (s :: X)
  | 0, _ => by simp [frBlocks]
  | i + 1, j => by
    simp only [frBlocks, frBlk, cons_append, nil_append, append_assoc]
    have hne : ∃ s' Y, frBlocks m (j + 1) i ++ s :: X = s' :: Y := by
      cases i with
      | zero => exact ⟨s, X, rfl⟩
      | succ i => exact ⟨.R 3, _, rfl⟩
    obtain ⟨s', Y, hY⟩ := hne
    rw [hY]
    show ctrmsize (s' :: Y) + 1 + 3 = _
    rw [← hY, ctrmsize_blocks_fr m s X i (j + 1)]; omega

theorem ctrmsize_frN (m : ℕ) : ctrmsize (frN m) = 5 * m + 23 := by
  rw [frN, append_assoc, frTail]
  show ctrmsize (frBlocks m 0 (m + 1) ++ CpStep.R 2 :: _) + 1 + 3 + 3 = _
  rw [ctrmsize_blocks_fr]
  show 4 * (m + 1) + (ctrmsize (replicate (m + 2 + 1) CpStep.Y) + 1 + 3 + 3 + 3) + 1 + 3 + 3 = _
  rw [ctrmsize_Ys]; omega

theorem length_frC (m : ℕ) : (frC m).length = 5 * m + 23 := by
  have hb : ∀ i j, (frBlocksC m j i).length = 4 * i := by
    intro i; induction i with
    | zero => intro j; rfl
    | succ i ih => intro j; simp [frBlocksC, frBlkC, ih]; omega
  have hy : ∀ j, (frYchC m (j + 1)).length = j := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => simp [frYchC, ih]
  simp [frC, frHeadC, frTailC, hb, hy]; omega

/-! ### Ring arities -/

/-- ring arities after the tail -/
def frS0 (m : ℕ) : List ℕ := 4 :: (replicate (m + 1) 3 ++ [4, 3, 4, 3])

/-- ring arities after `i + 1` blocks -/
def frSb (m i : ℕ) : List ℕ := 4 :: (replicate (m - i) 3 ++ [4, 3, 4] ++ (replicate i [4, 3]).flatten ++ [4, 3, 3])

theorem ringAr_frTail (m : ℕ) : ringAr (frTail m) = frS0 m := by
  rw [frTail, ringAr_append, show m + 3 = (m + 2) + 1 by omega, ringAr_replicate_Y]
  simp only [foldr_cons, foldr_nil]
  have s1 : ringArStep (.R (m + 4)) ((m + 2 + 2) :: 2 :: (replicate (m + 2) 3 ++ [2])) =
      2 :: (m + 4) :: 2 :: replicate (m + 2) 3 := by
    show (_ : List ℕ).rotate _ = _
    rw [show (m + 2 + 2) :: 2 :: (replicate (m + 2) 3 ++ [2]) = ((m + 4) :: 2 :: replicate (m + 2) 3) ++ [2] by simp,
      rotR (by simp)]; rfl
  have s2 : ringArStep .H (2 :: (m + 4) :: 2 :: replicate (m + 2) 3) = 3 :: 3 :: 3 :: replicate (m + 2) 3 := rfl
  have s3 : ringArStep .Y (3 :: 3 :: 3 :: replicate (m + 2) 3) = 4 :: 2 :: 4 :: 3 :: replicate (m + 2) 3 := rfl
  have s4 : ringArStep (.R 1) (4 :: 2 :: 4 :: 3 :: replicate (m + 2) 3) = 2 :: 4 :: 3 :: (replicate (m + 2) 3 ++ [4]) := by
    simp only [ringArStep]
    rw [show (4 :: 2 :: 4 :: 3 :: replicate (m + 2) 3 : List ℕ) = [4] ++ (2 :: 4 :: 3 :: replicate (m + 2) 3) from rfl,
      rotR (by simp)]; simp
  have s5 : ringArStep .H (2 :: 4 :: 3 :: (replicate (m + 2) 3 ++ [4])) = 3 :: 3 :: 4 :: (replicate (m + 2) 3 ++ [4]) := rfl
  have s6 : ringArStep (.R 1) (3 :: 3 :: 4 :: (replicate (m + 2) 3 ++ [4])) =
      3 :: 4 :: 3 :: (replicate (m + 1) 3 ++ [4, 3]) := by
    simp only [ringArStep]
    rw [show (3 :: 3 :: 4 :: (replicate (m + 2) 3 ++ [4]) : List ℕ) = [3] ++ (3 :: 4 :: (replicate (m + 2) 3 ++ [4])) from rfl,
      rotR (by simp), replicate_succ]; simp
  have s7 : ringArStep .H (3 :: 4 :: 3 :: (replicate (m + 1) 3 ++ [4, 3])) = 4 :: 3 :: 4 :: (replicate (m + 1) 3 ++ [4, 3]) := rfl
  have s8 : ringArStep (.R 2) (4 :: 3 :: 4 :: (replicate (m + 1) 3 ++ [4, 3])) = frS0 m := by
    simp only [ringArStep]
    rw [show (4 :: 3 :: 4 :: (replicate (m + 1) 3 ++ [4, 3]) : List ℕ) = [4, 3] ++ (4 :: (replicate (m + 1) 3 ++ [4, 3])) from rfl,
      rotR (by simp)]; simp [frS0]
  rw [s1, s2, s3, s4, s5, s6, s7, s8]

/-- One block on a ring-arity list `4 :: 3 :: M ++ [3]`. -/
theorem ringAr_blk_gen (n : ℕ) (X : CProg) (M : List ℕ) (hX : ringAr X = 4 :: 3 :: (M ++ [3]))
    (hn : n = M.length + 3) :
    ringAr ([.R 3, .H, .R n, .Y] ++ X) = 4 :: (M ++ [4, 3, 3]) ∧
      (ringAr (.R n :: .Y :: X)).getD 1 0 = 5 := by
  have hY : ringAr (.Y :: X) = (5 :: 2 :: 4 :: M) ++ [3] := by
    show ringArStep .Y (ringAr X) = _; rw [hX]; rfl
  have hR : ringAr (.R n :: .Y :: X) = 3 :: 5 :: 2 :: 4 :: M := by
    show (ringAr (.Y :: X)).rotate n = _
    rw [hY, rotR (by simp; omega)]; rfl
  refine ⟨?_, by rw [hR]; rfl⟩
  show ringArStep (.R 3) (ringArStep .H (ringAr (.R n :: .Y :: X))) = _
  rw [hR]
  show (([4, 3, 3] ++ (4 :: M))).rotate 3 = _
  rw [rotR (by simp)]; simp

def frF (i : ℕ) : List ℕ := (replicate i [4, 3]).flatten

/-- ring arities after `i + 1` blocks, `c` blocks still to come -/
def frSbc (c i : ℕ) : List ℕ := 4 :: (replicate c 3 ++ [4, 3, 4] ++ frF i ++ [4, 3, 3])

theorem kerAr_blk4 (n : ℕ) (X : CProg) :
    kerAr ([.R 3, .H, .R n, .Y] ++ X) = ((ringAr (.R n :: .Y :: X)).getD 1 0 + 1) :: kerAr X := rfl

theorem ringAr_frBlocks (m : ℕ) : ∀ k j, j + (k + 1) = m + 1 →
    ringAr (frBlocks m j (k + 1) ++ frTail m) = frSbc j k ∧
      kerAr (frBlocks m j (k + 1) ++ frTail m) = replicate (k + 1) 6 ++ kerAr (frTail m) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    obtain rfl : m = j := by omega
    have h := ringAr_blk_gen (2 * m + 6 - m) (frTail m) (replicate m 3 ++ [4, 3, 4])
      (by rw [ringAr_frTail]; simp [frS0, replicate_succ]) (by simp; omega)
    simp only [frBlocks, frBlk, append_nil, append_assoc] at h ⊢
    refine ⟨?_, ?_⟩
    · rw [h.1]; simp [frSbc, frF]
    · rw [kerAr_blk4, h.2]; rfl
  | succ k ih =>
    intro j hj
    obtain ⟨h1, h2⟩ := ih (j + 1) (by omega)
    have h := ringAr_blk_gen (2 * m + 6 - j) (frBlocks m (j + 1) (k + 1) ++ frTail m)
      (replicate j 3 ++ [4, 3, 4] ++ frF k ++ [4, 3])
      (by rw [h1]; simp [frSbc, replicate_succ])
      (by simp [frF]; omega)
    have e : frBlocks m j (k + 1 + 1) ++ frTail m =
        [.R 3, .H, .R (2 * m + 6 - j), .Y] ++ (frBlocks m (j + 1) (k + 1) ++ frTail m) := by
      simp [frBlocks, frBlk]
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [h.1]; simp [frSbc, frF, replicate_succ']
    · rw [kerAr_blk4, h.2, h2]; simp [replicate_succ]

theorem ringAr_frN (m : ℕ) : ringAr (frN m) = 4 :: 3 :: 4 :: 4 :: (frF m ++ [4, 3, 4, 3]) ∧
    kerAr (frN m) = 6 :: 6 :: (replicate (m + 1) 6 ++ kerAr (frTail m)) := by
  obtain ⟨h1, h2⟩ := ringAr_frBlocks m m 0 (by omega)
  have e : frN m = [.H, .R 2, .H, .R (2 * m + 7), .Y] ++ (frBlocks m 0 (m + 1) ++ frTail m) := by
    simp [frN]
  rw [e]
  simp only [cons_append, nil_append]
  have hY : ringAr (.Y :: (frBlocks m 0 (m + 1) ++ frTail m)) =
      (5 :: 2 :: 5 :: 3 :: 4 :: (frF m ++ [4, 3])) ++ [3] := by
    show ringArStep .Y (ringAr _) = _; rw [h1]; simp [frSbc]; rfl
  have hR : ringAr (.R (2 * m + 7) :: .Y :: (frBlocks m 0 (m + 1) ++ frTail m)) =
      3 :: 5 :: 2 :: 5 :: 3 :: 4 :: (frF m ++ [4, 3]) := by
    show (ringAr (.Y :: _)).rotate _ = _
    rw [hY, rotR (by simp [frF]; omega)]; rfl
  have hR2 : ringAr (.R 2 :: .H :: .R (2 * m + 7) :: .Y :: (frBlocks m 0 (m + 1) ++ frTail m)) =
      3 :: 5 :: 3 :: 4 :: (frF m ++ [4, 3, 4, 3]) := by
    show (ringArStep .H (ringAr (.R (2 * m + 7) :: _))).rotate 2 = _
    rw [hR]
    show ([4, 3] ++ (3 :: 5 :: 3 :: 4 :: (frF m ++ [4, 3]))).rotate 2 = _
    rw [rotR (by simp)]; simp
  refine ⟨?_, ?_⟩
  · show ringArStep .H (ringAr (.R 2 :: _)) = _
    rw [hR2]; rfl
  · show ((ringAr (.R 2 :: _)).getD 1 0 + 1) :: ((ringAr (.R (2 * m + 7) :: _)).getD 1 0 + 1) ::
      kerAr (frBlocks m 0 (m + 1) ++ frTail m) = _
    rw [hR2, hR, h2]; rfl

theorem fr_ringAr (m : ℕ) : ∀ a ∈ ringAr (frN m), 3 ≤ a ∧ a ≤ 6 := by
  rw [(ringAr_frN m).1]
  have hF : ∀ i, ∀ a ∈ frF i, a = 3 ∨ a = 4 := by
    intro i; induction i with
    | zero => simp [frF]
    | succ i ih =>
      intro a ha
      simp only [frF, replicate_succ, flatten_cons, mem_append, mem_cons, not_mem_nil, or_false] at ha
      rcases ha with (rfl | rfl) | ha
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact ih a ha
  intro a ha
  simp only [mem_cons, mem_append, not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | ha | rfl | rfl | rfl | rfl
  all_goals first | omega | skip
  rcases hF m a ha with rfl | rfl <;> omega

end FourColor
