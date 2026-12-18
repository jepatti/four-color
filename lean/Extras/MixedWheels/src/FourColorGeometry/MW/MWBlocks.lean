import FourColorGeometry.MW.MWCompat

/-! # Mixed pentagon/hexagon wheels: every block word with a `6` and a `55`

A block word `bs` (`true` = block `6`, `false` = block `55`) is read cyclically.  Any cyclic word
with at least one `6` and one `55` can be rotated to start with a `6` and end with a `55`; that is
the word `true :: bs ++ [false]` below, whose wheel faces are `faces (true :: bs ++ [false])`.
This covers Franklin's remark (odd `n`, at least one `55`) and the even words with both kinds. -/

namespace FourColor
namespace MW

open _root_.List Hypermap

theorem faces_cons (b : Bool) (bs : List Bool) :
    faces (b :: bs) = (if b then [true] else [false, false]) ++ faces bs := by
  simp [faces]

theorem sum_faces_even : ∀ bs : List Bool, ((faces bs).map pk).sum % 2 = 0
  | [] => by simp [faces]
  | b :: bs => by
    have ih := sum_faces_even bs
    rw [faces_cons]; cases b <;> simp [pk] <;> omega

/-- in `faces bs ++ [5, 5]`, every hexagon starts at an even prefix sum -/
theorem blk_even : ∀ (bs : List Bool) (j : ℕ), j < (faces bs ++ [false, false]).length →
    (faces bs ++ [false, false]).getD j true = true →
    (((faces bs ++ [false, false]).take j).map pk).sum % 2 = 0
  | [], j, h1, h2 => by
    simp [faces] at h1
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [faces] at h2
  | true :: bs, j, h1, h2 => by
    rw [faces_cons] at h1 h2 ⊢
    simp only [ite_true, cons_append, nil_append] at h1 h2 ⊢
    rcases j with _ | j
    · simp
    · simp only [getD_cons_succ, length_cons] at h1 h2
      have := blk_even bs j (by omega) h2
      simp only [take_succ_cons, map_cons, sum_cons, pk, ite_true]; omega
  | false :: bs, j, h1, h2 => by
    rw [faces_cons] at h1 h2 ⊢
    simp only [Bool.false_eq_true, ite_false, cons_append, nil_append] at h1 h2 ⊢
    rcases j with _ | _ | j
    · simp at h2
    · simp at h2
    · simp only [getD_cons_succ, length_cons] at h1 h2
      have := blk_even bs j (by omega) h2
      simp only [take_succ_cons, map_cons, sum_cons, pk, Bool.false_eq_true, ite_false]; omega

/-- **block words satisfy the parity condition `BW`** -/
theorem bw_blocks (bs : List Bool) : BW (faces bs ++ [false]) false := by
  have hs := sum_faces_even bs
  refine ⟨?_, ?_⟩
  · simp only [rq, map_append, sum_append, map_cons, map_nil, sum_cons, sum_nil, pk,
      Bool.false_eq_true, ite_false]
    omega
  · intro i hi1 hi2 hsp
    have hsucc := Sp_succ (mid := faces bs ++ [false]) (last := false) (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    have hL : faces bs ++ [false] ++ [false] = faces bs ++ [false, false] := by simp
    rw [hL] at hsucc
    have htrue : (faces bs ++ [false, false]).getD (i - 1) true = true := by
      by_contra hc
      rw [Bool.not_eq_true] at hc
      rw [hc] at hsucc; simp [pk] at hsucc; omega
    have := blk_even bs (i - 1) (by simp at hi2 ⊢; omega) htrue
    simp only [Sp, hL]; exact this

/-- the wheel faces of `cfMW` for a block word, read from `w_0` -/
theorem mw_faces (bs : List Bool) :
    true :: (faces bs ++ [false]) ++ [false] = faces (true :: bs ++ [false]) := by
  simp [faces]

/-- the kernel face sizes: the block word's sixes and fives, then the hub of degree `n` -/
theorem kerAr_blocks (bs : List Bool) :
    kerAr (mwProg (faces bs ++ [false]) false) =
      (faces (true :: bs ++ [false])).map ar6 ++ [(faces (true :: bs ++ [false])).length] := by
  rw [kerAr_mw _ _ (by simp), mw_faces]
  congr 2
  simp [faces]

/-- **Mixed pentagon/hexagon wheels are reducible.**  A hub whose neighbors read, cyclically, as
a word in the blocks `6` and `55` with at least one of each (rotated to `6 … 55`, i.e. the block
word `true :: bs ++ [false]`) does not embed in a minimal counterexample, for every such word. -/
theorem not_embed_mixed (bs : List Bool)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm}
    {h : (cfmap (cfMW (faces bs ++ [false]) false)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfMW (faces bs ++ [false]) false)).map Gm h
      {z | (cfmap (cfMW (faces bs ++ [false]) false)).map.Kernel
        (cfring (cfMW (faces bs ++ [false]) false)) z}) : False :=
  not_embed_mw (by simp) (bw_blocks bs) rfl hmin hpre

/-! ### Controls -/

/-- a word that is not a block word (`6 5 6 5 5`) fails the parity condition -/
theorem not_bw_65655 : ¬ BW [false, true, false] false := by
  intro h
  have := h.2 2 (by omega) (by simp) (by decide)
  revert this; decide

end MW
end FourColor
