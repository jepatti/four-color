import FourColorGeometry.F7.F7NoLift
import FourColorGeometry.Fan.FanAllN

/-! # F7(n), odd n: embeddable, and reducible once the coclosure condition is supplied

`embeddable_f7`: every `f7Prog j` configuration is embeddable (ring arities, radius two).
`not_embed_f7_of_coclosure`: with the ring-coloring (coclosure) condition for reducer C,
F7 with hub degree `2U + 9` does not embed in a minimal counter-example.  Safety is the
Near5 condition `NoLongLiftB₅`. -/

namespace FourColor

open _root_.List Hypermap

theorem cfmask1_f7 (j : ℕ) : cfmask1 (f7Prog j) 2 =
    ⟨(range (j + 11)).map (fun p => p == j + 13), (range' (j + 11) (j + 8)).map (fun p => p == j + 13)⟩ := by
  rw [cfmask1, cprsize_f7, cpksize_f7]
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

/-- **Radius two of the F7 kernel, every n.** -/
theorem f7_radius2 (j : ℕ) : cpradius2 (f7Prog j) (cpksize (f7Prog j)) = true := by
  apply cpradius2_of_index _ 2 _ _ (by rw [cpksize_f7]; omega)
  have hnd : (range (j + 11) ++ range' (j + 11) (j + 8)).Nodup := by
    rw [← f7_range]; exact nodup_range
  rw [cfmask1_f7]
  dsimp only
  rw [cpadj_eq_nbr _ _ _ _ (RYH_f7Prog _) hnd (by simp [cprsize_f7]) (by simp [cpksize_f7]), adjE_f7]
  dsimp only
  set S1 := nbr (f7E j) (fun p => p == j + 13) with hS1
  set S2 : ℕ → Bool := fun x => decide (j + 11 ≤ x) && S1 x with hS2
  have e1 : (range (j + 11)).map (fun p => p == j + 13) = (range (j + 11)).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range] at hx
    have a : (x == j + 13) = false := by simp; omega
    have b : decide (j + 11 ≤ x) = false := by simp; omega
    simp only [hS2, a, b, Bool.false_and]
  have e2 : (range' (j + 11) (j + 8)).map S1 = (range' (j + 11) (j + 8)).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range'_1] at hx
    have b : decide (j + 11 ≤ x) = true := by simp; omega
    simp only [hS2, b, Bool.true_and]
  rw [e1, e2, cpadj_eq_nbr _ _ _ _ (RYH_f7Prog _) hnd (by simp [cprsize_f7]) (by simp [cpksize_f7]),
    adjE_f7]
  dsimp only
  rw [all_eq_true]
  intro b hb
  simp only [mem_map, mem_range'_1] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  obtain ⟨y, y1, y2, hxy, hyh⟩ := kernel_radius2 j x hx.1 (by omega)
  show nbr (f7E j) S2 x = true
  have hxy' : nbr (f7E j) (fun p => p == y) x = true := hxy
  simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hxy' ⊢
  obtain ⟨e, he, h⟩ := hxy'
  have hy2 : S2 y = true := by
    simp only [hS2, hS1, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨y1, hyh⟩
  refine ⟨e, he, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by rw [h2]; exact hy2⟩
  · exact Or.inr ⟨h1, by rw [h2]; exact hy2⟩

/-- **F7 is embeddable for every hub degree `j + 8`.** -/
theorem embeddable_f7 {cf : Config} {j : ℕ} (hp : cf.prog = f7Prog j) :
    (cfmap cf).map.Embeddable (cfring cf) := by
  have := embeddable_of_ringAr (f7Prog_isConfig j) (f7_ringAr j) (f7_radius2 j)
  obtain ⟨s, c, p⟩ := cf
  dsimp only at hp
  subst hp
  exact this

theorem mask_f7_zero (U : ℕ) : (cfcontractMask (cfF7 U)).getD 0 false = true := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  refine ⟨?_, by simp [cfF7, f7CC]⟩
  rw [cfF7_prog, ctrmsize_f7]; omega

/-- **Reducer C is a legal reducer for F7, every odd hub degree `2U + 9`**, given the
ring-coloring (coclosure) condition. -/
theorem creducibleLiftB5_f7 (U : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfF7 U)).map.CcRingTrace (cfcontract (cfF7 U)) (cfring (cfF7 U)).reverse et →
      KempeCoclosure ((cfmap (cfF7 U)).map.RingTrace (cfring (cfF7 U)).reverse) et) :
    (cfmap (cfF7 U)).map.CReducibleLiftB₅ (cfring (cfF7 U)) (cfcontract (cfF7 U)) := by
  classical
  have hcfg : ConfigProg (cfF7 U).prog := f7Prog_isConfig _
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx, f7_sparse U, ?_,
    f7_noLongLiftB5 U, hco⟩
  rw [length_cfcontract]
  have h1 := mask_f7_zero U
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask (cfF7 U))[0]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

/-- **F7 with hub degree `2U + 9` does not embed in a minimal counter-example**, given the
coclosure condition for reducer C. -/
theorem not_embed_f7_of_coclosure (U : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfF7 U)).map.CcRingTrace (cfcontract (cfF7 U)) (cfring (cfF7 U)).reverse et →
      KempeCoclosure ((cfmap (cfF7 U)).map.RingTrace (cfring (cfF7 U)).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfF7 U)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfF7 U)).map Gm h
      {z | (cfmap (cfF7 U)).map.Kernel (cfring (cfF7 U)) z}) : False :=
  not_embed_reducible_liftB₅ (embeddable_f7 (j := 2 * U + 1) rfl) hmin hpre
    (creducibleLiftB5_f7 U hco)

end FourColor

