import FourColorGeometry.MW.MWBlocks

/-! # The even hexagon wheel `6^n` (Birkhoff): a hub of even degree surrounded by hexagons

Same spider contract as the mixed wheels (every second hexagon is a leg); the wheel is an even
cycle with 2-element lists, so no Kempe change is needed.  Hub degree `2m + 4`; `m = 1` is the
hexagon surrounded by six hexagons, the case Winn's lemma needs. -/

namespace FourColor
namespace MW

open _root_.List Hypermap

theorem getD_six (k i : ℕ) : (replicate k true ++ [true]).getD i true = true := by
  rw [getD_eq_getElem?_getD]
  rcases h : (replicate k true ++ [true])[i]? with _ | b
  · rfl
  · have := mem_of_getElem? h
    simp only [mem_append, mem_replicate, mem_cons, not_mem_nil, or_false] at this
    rcases this with ⟨-, rfl⟩ | rfl <;> rfl

theorem Sp_six (k : ℕ) : ∀ i, i ≤ k + 1 → Sp (replicate k true) true i = 2 * i
  | 0, _ => Sp_zero
  | i + 1, h => by
    rw [Sp_succ i (by simp; omega), getD_six, Sp_six k i (by omega)]; simp [pk]; omega

theorem legB_six (k : ℕ) : ∀ i, i ≤ k + 1 → legB (replicate k true) true i = decide (i % 2 = 0)
  | 0, _ => rfl
  | i + 1, h => by
    simp only [legB, Sp_six k i (by omega), legB_six k i (by omega)]
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [e] <;> omega

theorem bw_six (k : ℕ) : BW (replicate k true) true := by
  refine ⟨?_, ?_⟩
  · simp [rq, pk]; omega
  · intro i h1 h2 _
    simp only [length_replicate] at h2
    rw [Sp_six k (i - 1) (by omega)]; omega

/-- the kernel face sizes: `2m + 4` hexagons, then the hub -/
theorem kerAr_six (m : ℕ) :
    kerAr (mwProg (replicate (2 * m + 2) true) true) = replicate (2 * m + 4) 6 ++ [2 * m + 4] := by
  rw [kerAr_mw _ _ (by simp)]
  simp only [length_replicate]
  congr 1
  rw [show (true :: replicate (2 * m + 2) true ++ [true]) = replicate (2 * m + 4) true from
    eq_replicate_iff.mpr ⟨by simp, by
      intro b hb
      simp only [cons_append, mem_cons, mem_append, mem_replicate, not_mem_nil, or_false] at hb
      rcases hb with rfl | ⟨-, rfl⟩ | rfl <;> rfl⟩]
  simp [ar6]

/-- **The even hexagon wheel is reducible, every even hub degree `2m + 4`** (Birkhoff 1913): a
hub of degree `2m + 4` all of whose neighbors are hexagons does not embed in a minimal
counterexample.  No Kempe change. -/
theorem not_embed_six (m : ℕ)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm}
    {h : (cfmap (cfMW (replicate (2 * m + 2) true) true)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfMW (replicate (2 * m + 2) true) true)).map Gm h
      {z | (cfmap (cfMW (replicate (2 * m + 2) true) true)).map.Kernel
        (cfring (cfMW (replicate (2 * m + 2) true) true)) z}) : False :=
  not_embed_mw' (by simp) (bw_six _)
    (by rw [length_replicate, legB_six _ _ (by omega)]; simp; omega)
    (Or.inr (by simp)) hmin hpre

end MW
end FourColor
