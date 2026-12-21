import FourColor.Genred.Fan.FanRadius2
import FourColor.Genred.Fan.FanRingAr
import FourColor.Genred.Fan.FanEmbed

/-! # The fan configuration is embeddable for every hub arity `n ≥ 6`

Assembled from the ring arities (`ringAr_fanProg`) and the radius-two check
(`adj_hub`, `adj_adj_hub`), both proved symbolically in `m = n - 6`. -/

namespace FourColor

open _root_.List

theorem cpksize_blocks (m j : ℕ) (X : CProg) : cpksize (fanBlocks m j ++ X) = j + cpksize X := by
  induction j with
  | zero => simp [fanBlocks]
  | succ j ih => rw [fanBlocks_succ]; simp [cpksize, ih]; omega

theorem cprsize_blocks (m j : ℕ) (X : CProg) : cprsize (fanBlocks m j ++ X) = cprsize X := by
  induction j with
  | zero => simp [fanBlocks]
  | succ j ih => rw [fanBlocks_succ]; simp [cprsize, ih]

theorem cprsize_Ys (k : ℕ) : cprsize (replicate k CpStep.Y) = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [replicate_succ, cprsize, ih]

theorem cpksize_Ys (k : ℕ) : cpksize (replicate k CpStep.Y) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [replicate_succ, cpksize, ih]

theorem cpksize_fan (m : ℕ) : cpksize (fanProg (m + 6)) = m + 5 := by
  rw [fanProg_eq]
  simp only [cpksize, cpksize_blocks, fanRest, cpksize_Ys]

theorem cprsize_fan (m : ℕ) : cprsize (fanProg (m + 6)) = m + 7 := by
  rw [fanProg_eq]
  simp only [cprsize, cprsize_blocks, fanRest, cprsize_Ys]

theorem cfmask1_fan (m : ℕ) :
    cfmask1 (fanProg (m + 6)) 1 =
      ⟨replicate (m + 7) false, false :: true :: replicate (m + 3) false⟩ := by
  rw [cfmask1, cprsize_fan, cpksize_fan, range_succ_eq_map, map_cons, map_map,
    range_succ_eq_map, map_cons, map_map]
  congr 2
  congr 1
  apply eq_replicate_iff.mpr
  simp

theorem cpradius2_of_index (cp : CProg) (i : ℕ)
    (h : (cpadj ⟨(cfmask1 cp i).ring, (cpadj (cfmask1 cp i) cp).kernel⟩ cp).kernel.all id = true) :
    ∀ k, i < k → cpradius2 cp k = true := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · simp [cpradius2, ih hk]
    · simp [cpradius2, h]

/-- **Radius two of the fan kernel, for every hub arity.** -/
theorem fan_radius2 (m : ℕ) :
    cpradius2 (fanProg (m + 6)) (cpksize (fanProg (m + 6))) = true := by
  apply cpradius2_of_index _ 1 _ _ (by rw [cpksize_fan]; omega)
  rw [cfmask1_fan]
  dsimp only
  rw [adj_hub, adj_adj_hub]
  simp

theorem fan_ringAr (m : ℕ) : ∀ a ∈ ringAr (fanProg (m + 6)), 3 ≤ a ∧ a ≤ 6 := by
  rw [ringAr_fanProg]
  intro a ha
  simp at ha
  rcases ha with h | h | h | h <;> omega

/-- **The fan configuration is embeddable for every hub arity `n ≥ 6`.** -/
theorem embeddable_fan {cf : Config} {n : ℕ} (hn : 6 ≤ n) (hp : cf.prog = fanProg n) :
    (cfmap cf).map.Embeddable (cfring cf) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  exact embeddable_fan_cf hn hp (fan_ringAr m) (fan_radius2 m)

end FourColor

#print axioms FourColor.embeddable_fan
