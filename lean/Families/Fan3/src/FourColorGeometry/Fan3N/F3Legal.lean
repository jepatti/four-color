import FourColorGeometry.Fan3N.F3NoLift
import FourColorGeometry.Fan.FanAllN
import Lean632.LemmaB5

/-! # The n − 3 fan is embeddable and its contract is a legal reducer, every hub degree `m + 6` -/

namespace FourColor

open _root_.List Hypermap

/-- **Ring arities of the n − 3 fan**: the steps after the first `[H, R 1]` of the n − 2 fan. -/
theorem ringAr_fan3 (m : ℕ) :
    ringAr (fan3N (m + 6)) = 4 :: 3 :: 4 :: 3 :: 4 :: (replicate m 4 ++ [4, 3]) := by
  have e : fan3N (m + 6) =
      [.H, .R 2, .H, .R (m + 6), .Y, .R (m + 4), .H, .R 1, .Y, .R (m + 4)] ++
      ((replicate (m + 1) [CpStep.H, .R (m + 4)]).flatten ++
      ([.Y, .R (m + 2)] ++ replicate (m + 2) CpStep.Y)) := by
    simp [fan3N, show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega,
      show m + 6 - 5 = m + 1 by omega]
  rw [e, ringAr_append, ringAr_append, ringAr_append, ringAr_replicate_Y, foldr_blocks]
  have h2 : [CpStep.Y, .R (m + 2)].foldr ringArStep ((m + 1 + 2) :: 2 :: (replicate (m + 1) 3 ++ [2]))
      = [4, 2, 3, m + 3, 2] ++ replicate m 3 := by
    rw [replicate_succ']
    simp only [foldr_cons, foldr_nil]
    rw [show (m + 1 + 2) :: 2 :: (replicate m 3 ++ [3] ++ [2]) =
        ((m + 3) :: 2 :: replicate m 3) ++ [3, 2] by simp, ringArStep,
      rotR (by simp)]
    try rfl
  rw [h2, blocks_all]
  simp only [foldr_cons, foldr_nil]
  have s1 : ringArStep (.R (m + 4)) ([3, 3] ++ replicate m 4 ++ [3, 3, m + 3]) =
      (m + 3) :: ([3, 3] ++ replicate m 4 ++ [3, 3]) := by
    show (_ : List ℕ).rotate _ = _
    rw [show [3, 3] ++ replicate m 4 ++ [3, 3, m + 3] = ([3, 3] ++ replicate m 4 ++ [3, 3]) ++
      [m + 3] by simp, rotR (by simp <;> omega)]
    rfl
  have s2 : ringArStep .Y ((m + 3) :: ([3, 3] ++ replicate m 4 ++ [3, 3])) =
      (m + 4) :: 2 :: 4 :: 3 :: (replicate m 4 ++ [3, 3]) := by
    simp [ringArStep]
  have s3 : ringArStep (.R 1) ((m + 4) :: 2 :: 4 :: 3 :: (replicate m 4 ++ [3, 3])) =
      2 :: 4 :: 3 :: (replicate m 4 ++ [3, 3, m + 4]) := by
    simp only [ringArStep]
    simp [rotate_cons_succ]
  have s4 : ringArStep .H (2 :: 4 :: 3 :: (replicate m 4 ++ [3, 3, m + 4])) =
      ([3, 3, 4] ++ replicate m 4 ++ [3]) ++ [3, m + 4] := by
    simp [ringArStep]
  have s5 : ringArStep (.R (m + 4)) (([3, 3, 4] ++ replicate m 4 ++ [3]) ++ [3, m + 4]) =
      3 :: (m + 4) :: ([3, 3, 4] ++ replicate m 4 ++ [3]) := by
    show (_ : List ℕ).rotate _ = _
    rw [rotR (by simp <;> omega)]
    rfl
  have s6 : ringArStep .Y (3 :: (m + 4) :: ([3, 3, 4] ++ replicate m 4 ++ [3])) =
      ([4, 2, m + 5, 3, 3, 4] ++ replicate m 4) ++ [3] := by
    simp [ringArStep]
  have s7 : ringArStep (.R (m + 6)) (([4, 2, m + 5, 3, 3, 4] ++ replicate m 4) ++ [3]) =
      3 :: 4 :: 2 :: (m + 5) :: 3 :: 3 :: 4 :: replicate m 4 := by
    show (_ : List ℕ).rotate _ = _
    rw [rotR (by simp <;> omega)]
    rfl
  have s8 : ringArStep .H (3 :: 4 :: 2 :: (m + 5) :: 3 :: 3 :: 4 :: replicate m 4) =
      4 :: 3 :: 3 :: (m + 5) :: 3 :: 3 :: 4 :: replicate m 4 := by
    simp [ringArStep]
  have s9 : ringArStep (.R 2) (4 :: 3 :: 3 :: (m + 5) :: 3 :: 3 :: 4 :: replicate m 4) =
      3 :: (m + 5) :: 3 :: 3 :: 4 :: (replicate m 4 ++ [4, 3]) := by
    simp only [ringArStep]
    simp [rotate_cons_succ]
  have s10 : ringArStep .H (3 :: (m + 5) :: 3 :: 3 :: 4 :: (replicate m 4 ++ [4, 3])) =
      4 :: 3 :: 4 :: 3 :: 4 :: (replicate m 4 ++ [4, 3]) := by
    simp [ringArStep]
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

theorem fan3_ringAr (m : ℕ) : ∀ a ∈ ringAr (fan3N (m + 6)), 3 ≤ a ∧ a ≤ 6 := by
  rw [ringAr_fan3]
  intro a ha
  simp only [mem_cons, mem_append, mem_replicate, not_mem_nil, or_false] at ha
  omega

theorem cfmask1_fan3 (m : ℕ) : cfmask1 (fan3N (m + 6)) 0 =
    ⟨(range (m + 7)).map (fun p => p == m + 7),
      (range' (m + 7) (m + 4)).map (fun p => p == m + 7)⟩ := by
  rw [cfmask1, cprsize_fan3, cpksize_fan3]
  congr 1
  · symm; apply eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [mem_map, mem_range] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    simp; omega
  · rw [range'_eq_map_range, map_map]
    apply map_congr_left
    intro x _
    simp only [Function.comp]
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega

/-- Every kernel face has a kernel neighbour that touches the hub. -/
theorem kernel_radius2_3 (m x : ℕ) (h1 : m + 7 ≤ x) (h2 : x < 2 * m + 11) :
    ∃ y, m + 7 ≤ y ∧ Adj3 m x y ∧ Adj3 m y (m + 7) := by
  rcases (by omega : x = m + 7 ∨ x = m + 8 ∨ (m + 9 ≤ x ∧ x ≤ 2 * m + 9) ∨ x = 2 * m + 10)
    with rfl | rfl | h | rfl
  · exact ⟨m + 8, by omega, adj3_of (by unfold FEP3; omega), adj3_of' (by unfold FEP3; omega)⟩
  · exact ⟨2 * m + 10, by omega, adj3_of' (by unfold FEP3; omega), adj3_of (by unfold FEP3; omega)⟩
  · exact ⟨x + 1, by omega, adj3_of (by unfold FEP3; omega), adj3_of (by unfold FEP3; omega)⟩
  · exact ⟨m + 8, by omega, adj3_of (by unfold FEP3; omega), adj3_of' (by unfold FEP3; omega)⟩

/-- **Radius two of the n − 3 fan kernel, every n.** -/
theorem fan3_radius2 (m : ℕ) : cpradius2 (fan3N (m + 6)) (cpksize (fan3N (m + 6))) = true := by
  apply cpradius2_of_index _ 0 _ _ (by rw [cpksize_fan3]; omega)
  have hnd : (range (m + 7) ++ range' (m + 7) (m + 4)).Nodup := by
    rw [← fan3_range]; exact nodup_range
  have hR := cprsize_fan3 m
  have hK := cpksize_fan3 m
  rw [cfmask1_fan3]
  dsimp only
  rw [cpadj_eq_nbr _ _ _ _ (RYH_fan3 _) hnd (by simp [hR]) (by simp [hK]), adjE_fan3]
  dsimp only
  set S1 := nbr (fan3E m) (fun p => p == m + 7) with hS1
  set S2 : ℕ → Bool := fun x => decide (m + 7 ≤ x) && S1 x with hS2
  have e1 : (range (m + 7)).map (fun p => p == m + 7) = (range (m + 7)).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range] at hx
    have a : (x == m + 7) = false := by simp; omega
    have b : decide (m + 7 ≤ x) = false := by simp; omega
    simp only [hS2, a, b, Bool.false_and]
  have e2 : (range' (m + 7) (m + 4)).map S1 = (range' (m + 7) (m + 4)).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range'_1] at hx
    have b : decide (m + 7 ≤ x) = true := by simp; omega
    simp only [hS2, b, Bool.true_and]
  rw [e1, e2, cpadj_eq_nbr _ _ _ _ (RYH_fan3 _) hnd (by simp [hR]) (by simp [hK]), adjE_fan3]
  dsimp only
  rw [all_eq_true]
  intro b hb
  simp only [mem_map, mem_range'_1] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  obtain ⟨y, y1, hxy, hyh⟩ := kernel_radius2_3 m x hx.1 (by omega)
  show nbr (fan3E m) S2 x = true
  have hxy' : nbr (fan3E m) (fun p => p == y) x = true := hxy
  simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hxy' ⊢
  obtain ⟨e, he, h⟩ := hxy'
  have hy2 : S2 y = true := by
    simp only [hS2, hS1, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨y1, hyh⟩
  refine ⟨e, he, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by rw [h2]; exact hy2⟩
  · exact Or.inr ⟨h1, by rw [h2]; exact hy2⟩

/-- **The n − 3 fan is embeddable for every hub degree `m + 6`.** -/
theorem embeddable_fan3 (m : ℕ) : (cfmap (cfFan3N m)).map.Embeddable (cfring (cfFan3N m)) :=
  embeddable_of_ringAr (fan3N_isConfig (m + 6) (by omega)) (fan3_ringAr m) (fan3_radius2 m)

theorem mask_fan3_seven (m : ℕ) : (cfcontractMask (cfFan3N m)).getD 7 false = true := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  refine ⟨?_, mem_fan3CC.mpr (by unfold CC3; omega)⟩
  rw [cfFan3N_prog, ctrmsize_fan3]; omega

/-- **The n − 3 fan contract is a legal reducer (Lemma B, Near5 form), every hub degree
`m + 6`**, given the ring-coloring (coclosure) condition. -/
theorem creducibleLiftB5_fan3 (m : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfFan3N m)).map.CcRingTrace (cfcontract (cfFan3N m)) (cfring (cfFan3N m)).reverse et →
      KempeCoclosure ((cfmap (cfFan3N m)).map.RingTrace (cfring (cfFan3N m)).reverse) et) :
    (cfmap (cfFan3N m)).map.CReducibleLiftB₅ (cfring (cfFan3N m)) (cfcontract (cfFan3N m)) := by
  classical
  have hcfg : ConfigProg (cfFan3N m).prog := fan3N_isConfig _ (by omega)
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx, fan3_sparse m, ?_,
    fan3_noLongLiftB5 m, hco⟩
  rw [length_cfcontract]
  have h1 := mask_fan3_seven m
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask (cfFan3N m))[7]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

/-- **The n − 3 fan with hub degree `m + 6` does not embed in a minimal counter-example**,
given the coclosure condition for its contract. -/
theorem not_embed_fan3_of_coclosure (m : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfFan3N m)).map.CcRingTrace (cfcontract (cfFan3N m)) (cfring (cfFan3N m)).reverse et →
      KempeCoclosure ((cfmap (cfFan3N m)).map.RingTrace (cfring (cfFan3N m)).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfFan3N m)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfFan3N m)).map Gm h
      {z | (cfmap (cfFan3N m)).map.Kernel (cfring (cfFan3N m)) z}) : False :=
  not_embed_reducible_liftB₅ (embeddable_fan3 m) hmin hpre (creducibleLiftB5_fan3 m hco)

end FourColor

