import FourColorGeometry.H6.H6NoLift
import FourColorGeometry.Fan.KerArity
import FourColorGeometry.Fan.FanAllN

/-! # H6(n) is embeddable and its contract is a legal reducer, every hub degree `j + 9`

One statement for both parities: the arity-aware Lemma B with the hexagon `q3` (kernel
position `2j + 19`) exempt as an apex.  For an even hub the exemption is not needed (the apex
lemma `sp_no_apex6` only uses it for even `j`), but the uniform form keeps one theorem. -/

namespace FourColor

open _root_.List Hypermap

theorem kerAr_append (X : CProg) : ∀ L : CProg, RYH L → ∃ A, kerAr (L ++ X) = A ++ kerAr X := by
  intro L
  induction L with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons s L ih =>
    intro h
    obtain ⟨A, hA⟩ := ih h.tail
    rcases h s (mem_cons_self) with ⟨n, rfl⟩ | rfl | rfl
    · exact ⟨A, by rw [cons_append, kerAr, hA]⟩
    · exact ⟨A, by rw [cons_append, kerAr, hA]⟩
    · exact ⟨_ :: A, by rw [cons_append, kerAr, hA, cons_append]⟩

/-- The last kernel face `q3` is a hexagon. -/
theorem kerAr_h6_q3 (j : ℕ) : (kerAr (h6Prog (j + 2))).getD (j + 8) 5 = 6 := by
  obtain ⟨L, hL⟩ := h6P_eq (j + 2) (j + 2)
  have hR : RYH L := fun s hs => RYH_h6Prog (j + 2) s (by rw [h6Prog, hL]; exact mem_append_left _ hs)
  obtain ⟨A, hA⟩ := kerAr_append h6Tail L hR
  have hlen : (kerAr (h6Prog (j + 2))).length = j + 9 := by
    rw [← kerAr_sound _ (Or.inr (h6Prog_isConfig _)), length_map, size_cpker (h6Prog_isConfig _),
      cpksize_h6]
  rw [h6Prog, hL, hA] at hlen ⊢
  have hT : kerAr h6Tail = [6, 5, 5, 6] := rfl
  rw [hT] at hlen ⊢
  simp only [length_append, length_cons, length_nil] at hlen
  rw [getD_eq_getElem?_getD, getElem?_append_right (by omega),
    show j + 8 - A.length = 3 by omega]
  rfl

theorem h6_exempt (j : ℕ) : ∀ a, exemptAt (h6Prog (j + 2)) [2 * j + 19] a →
    (cpmap (h6Prog (j + 2))).map.Kernel (cpmap (h6Prog (j + 2))).cpring.reverse a ∧
      (cpmap (h6Prog (j + 2))).map.arity a ≠ 5 := by
  apply exemptAt_ok (h6Prog_isConfig _)
  intro s hs
  simp only [mem_cons, not_mem_nil, or_false] at hs
  subst hs
  rw [cprsize_h6, show 2 * j + 19 - (j + 2 + 9) = j + 8 by omega, kerAr_h6_q3]
  omega

theorem maskRows_true {ex : List ℕ} {N : ℕ} {rows : List (List Bool)} {t p : ℕ}
    (h : ((maskRows ex N rows).getD t []).getD p false = true) :
    (rows.getD t []).getD p false = true ∧ p ∉ ex := by
  unfold maskRows at h
  rw [getD_map_range] at h
  split_ifs at h with ht
  · rw [getD_map_range] at h
    split_ifs at h with hp
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      refine ⟨h.1, fun hm => ?_⟩
      have := h.2
      rw [contains_iff_mem.mpr hm] at this
      exact absurd this (by simp)
  · simp at h

/-- **The Near5 lift check with `q3` exempt passes for H6, every hub degree `j + 9`.** -/
theorem h6_liftCheckB5X (j : ℕ) :
    liftCheckB5X (cfH6 j) (adjRows (cfH6 j).prog)
      (nearMatrix5 (cprsize (cfH6 j).prog) (cprsize (cfH6 j).prog + cpksize (cfH6 j).prog)
        (adjRows (cfH6 j).prog)) [2 * j + 19] = true := by
  unfold liftCheckB5X
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  rw [cfH6_prog, cprsize_h6, cpksize_h6, show j + 2 + 9 = j + 11 by omega,
    show j + 11 + (j + 2 + 7) = 2 * j + 20 by omega]
  constructor
  · apply liftOK5L_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
    have e1 := h6_lk_eq l1; have e2 := h6_lk_eq l2; have e3 := h6_lk_eq l3; have e4 := h6_lk_eq l4
    have s1 := h6_dart h1; have s2 := h6_dart h2; have s3 := h6_dart h3; have s4 := h6_dart h4
    have s5 := h6_dart h5
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
    exact sp_no_path5_6 s1 s2 s3 s4 s5 hn
  · apply apexOK_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
    apply apexFree_of
    intro c1 hc1 c2 hc2 c4 hc4 k12 k14
    have e1 := h6_lk_eq l1; have e2 := h6_lk_eq l2; have e3 := h6_lk_eq l3
    have f12 := h6_lk_eq k12; have f14 := h6_lk_eq k14
    subst f12 f14
    have s1 := h6_dart h1; have s2 := h6_dart h2; have s3 := h6_dart h3; have s4 := h6_dart h4
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have m1 := maskRows_true (mem_commonNbrs hc1).1
    have m3 := maskRows_true (mem_commonNbrs hc2).2
    have m5 := maskRows_true (mem_commonNbrs hc4).2
    have a1 := rows_adj6 m1.1
    have a3 := rows_adj6 m3.1
    have a5 := rows_adj6 m5.1
    rw [e2] at a3
    have hc : j % 2 = 0 → c1 ≠ 2 * j + 19 := fun _ h => m1.2 (by simp [h])
    exact sp_no_apex6 hc s1 s2 s3 s4 hn a1 a3 a5

/-- **No long lifted path (q3 exempt), every H6.** -/
theorem h6_noLongLiftB5X (j : ℕ) :
    (cfmap (cfH6 j)).map.NoLongLiftB₅X (cfring (cfH6 j)) (cfcontract (cfH6 j))
      (exemptAt (cfH6 j).prog [2 * j + 19]) :=
  noLongLiftB5X_of_check (h6Prog_isConfig _) (h6_liftCheckB5X j)

/-- **The H6 contract is sparse, every n.** -/
theorem h6_sparse (j : ℕ) :
    (cfmap (cfH6 j)).map.Sparse ((cfmap (cfH6 j)).map.insertE (cfcontract (cfH6 j))) := by
  refine sparse_of_check (h6Prog_isConfig _) rfl ?_
  intro d₁ h1 d₂ h2 he
  have s1 := h6_dart h1; have s2 := h6_dart h2
  rw [he] at s1
  by_contra hb
  rw [Bool.not_eq_false] at hb
  exact sp_no_tri6 s1 s2 (rows_adj6 hb)

theorem cfmask1_h6 (j : ℕ) : cfmask1 (h6Prog (j + 2)) (j + 3) =
    ⟨(range (j + 11)).map (fun p => p == 2 * j + 14),
      (range' (j + 11) (j + 9)).map (fun p => p == 2 * j + 14)⟩ := by
  rw [cfmask1, cprsize_h6, cpksize_h6]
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

/-- **Radius two of the H6 kernel, every n.** -/
theorem h6_radius2 (j : ℕ) : cpradius2 (h6Prog (j + 2)) (cpksize (h6Prog (j + 2))) = true := by
  apply cpradius2_of_index _ (j + 3) _ _ (by rw [cpksize_h6]; omega)
  have hnd : (range (j + 11) ++ range' (j + 11) (j + 9)).Nodup := by
    rw [← h6_range]; exact nodup_range
  have hR : cprsize (h6Prog (j + 2)) = j + 11 := cprsize_h6 (j + 2)
  have hK : cpksize (h6Prog (j + 2)) = j + 9 := cpksize_h6 (j + 2)
  rw [cfmask1_h6]
  dsimp only
  rw [cpadj_eq_nbr _ _ _ _ (RYH_h6Prog _) hnd (by simp [hR]) (by simp [hK]), adjE_h6]
  dsimp only
  set S1 := nbr (h6E j) (fun p => p == 2 * j + 14) with hS1
  set S2 : ℕ → Bool := fun x => decide (j + 11 ≤ x) && S1 x with hS2
  have e1 : (range (j + 11)).map (fun p => p == 2 * j + 14) = (range (j + 11)).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range] at hx
    have a : (x == 2 * j + 14) = false := by simp; omega
    have b : decide (j + 11 ≤ x) = false := by simp; omega
    simp only [hS2, a, b, Bool.false_and]
  have e2 : (range' (j + 11) (j + 9)).map S1 = (range' (j + 11) (j + 9)).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range'_1] at hx
    have b : decide (j + 11 ≤ x) = true := by simp; omega
    simp only [hS2, b, Bool.true_and]
  rw [e1, e2, cpadj_eq_nbr _ _ _ _ (RYH_h6Prog _) hnd (by simp [hR]) (by simp [hK]), adjE_h6]
  dsimp only
  rw [all_eq_true]
  intro b hb
  simp only [mem_map, mem_range'_1] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  obtain ⟨y, y1, y2, hxy, hyh⟩ := kernel_radius2_6 j x hx.1 (by omega)
  show nbr (h6E j) S2 x = true
  have hxy' : nbr (h6E j) (fun p => p == y) x = true := hxy
  simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hxy' ⊢
  obtain ⟨e, he, h⟩ := hxy'
  have hy2 : S2 y = true := by
    simp only [hS2, hS1, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨y1, hyh⟩
  refine ⟨e, he, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by rw [h2]; exact hy2⟩
  · exact Or.inr ⟨h1, by rw [h2]; exact hy2⟩

/-- **H6 is embeddable for every hub degree `j + 9`.** -/
theorem embeddable_h6 (j : ℕ) : (cfmap (cfH6 j)).map.Embeddable (cfring (cfH6 j)) :=
  embeddable_of_ringAr (h6Prog_isConfig (j + 2)) (h6_ringAr (j + 2)) (h6_radius2 j)

theorem mask_h6_zero (j : ℕ) : (cfcontractMask (cfH6 j)).getD 0 false = true := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  refine ⟨?_, (mem_h6CC j 0).mpr (Or.inl ⟨0, ⟨by omega, rfl⟩, rfl⟩)⟩
  rw [cfH6_prog, ctrmsize_h6]; omega

/-- **The H6 contract is a legal reducer (arity-aware Lemma B form), every hub degree
`j + 9`**, given the ring-coloring (coclosure) condition. -/
theorem creducibleLiftB5X_h6 (j : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfH6 j)).map.CcRingTrace (cfcontract (cfH6 j)) (cfring (cfH6 j)).reverse et →
      KempeCoclosure ((cfmap (cfH6 j)).map.RingTrace (cfring (cfH6 j)).reverse) et) :
    (cfmap (cfH6 j)).map.CReducibleLiftB₅X (cfring (cfH6 j)) (cfcontract (cfH6 j))
      (exemptAt (cfH6 j).prog [2 * j + 19]) := by
  classical
  have hcfg : ConfigProg (cfH6 j).prog := h6Prog_isConfig _
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx, h6_sparse j, ?_,
    h6_noLongLiftB5X j, hco⟩
  rw [length_cfcontract]
  have h1 := mask_h6_zero j
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask (cfH6 j))[0]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

/-- **H6 with hub degree `j + 9` does not embed in a minimal counter-example**, given the
coclosure condition for its contract (O1 for odd hub, E2 for even hub). -/
theorem not_embed_h6_of_coclosure (j : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfH6 j)).map.CcRingTrace (cfcontract (cfH6 j)) (cfring (cfH6 j)).reverse et →
      KempeCoclosure ((cfmap (cfH6 j)).map.RingTrace (cfring (cfH6 j)).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfH6 j)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfH6 j)).map Gm h
      {z | (cfmap (cfH6 j)).map.Kernel (cfring (cfH6 j)) z}) : False :=
  not_embed_reducible_liftB₅X (embeddable_h6 j) hmin hpre (h6_exempt j)
    (creducibleLiftB5X_h6 j hco)

end FourColor

