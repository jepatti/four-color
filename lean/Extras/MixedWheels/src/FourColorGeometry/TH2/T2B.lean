import FourColorGeometry.TH2.T2A

/-! # Spider + chain: legality and what a contracted coloring says about the ring -/

namespace FourColor
namespace TH2

open _root_.List Hypermap MW

variable {mid : List Bool} {last : Bool} {L F : ℕ → Bool} {a : ℕ → ℕ}


/-- conditions on legs, feet and chain -/
structure Good (mid : List Bool) (last : Bool) (L F : ℕ → Bool) (a : ℕ → ℕ) : Prop where
  hm : mid ≠ []
  hLL : ∀ i j, i < mid.length + 2 → j < mid.length + 2 → L i = true → L j = true →
    Str mid last (rq mid last + 1) (mid.length + 2) (rq mid last + 1 + i) (rq mid last + 1 + j) → False
  hF1 : ∀ x i j, x < rq mid last + 1 → F x = true → i < mid.length + 2 → j < mid.length + 2 →
    L i = true → L j = true → WAdj mid last (rq mid last + 1) i x → WAdj mid last (rq mid last + 1) j x → i = j
  hFF : ∀ x y, x < rq mid last + 1 → y < rq mid last + 1 → F x = true → F y = true →
    Str mid last (rq mid last + 1) (mid.length + 2) x y → False
  hAp : ∀ c x y, c ∉ mwEx mid last → x < rq mid last + 1 → y < rq mid last + 1 → F x = true → F y = true →
    x ≠ y → Str mid last (rq mid last + 1) (mid.length + 2) c x →
    Str mid last (rq mid last + 1) (mid.length + 2) c y →
    Str mid last (rq mid last + 1) (mid.length + 2) c (rq mid last + 1 + (mid.length + 2)) → False
  hai : ∀ i j, i < 5 → j < 5 → a i = a j → i = j
  hCsp : ∀ i, i < 5 → ¬ SpF mid last L F (a i)
  hCt : ∀ i, i < 3 → ¬ Str mid last (rq mid last + 1) (mid.length + 2) (a i) (a (i + 2))
  hCa : ∀ c, c ∉ mwEx mid last → Str mid last (rq mid last + 1) (mid.length + 2) c (a 0) →
    Str mid last (rq mid last + 1) (mid.length + 2) c (a 2) →
    Str mid last (rq mid last + 1) (mid.length + 2) c (a 4) → False
  hL0 : L 0 = true
  hF0 : F 0 = true

theorem ch_idx {x y : ℕ} (h : ChS a x y) :
    ∃ i j, i < 5 ∧ j < 5 ∧ x = a i ∧ y = a j ∧ (j = i + 1 ∨ i = j + 1) := by
  obtain ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨k, k + 1, by omega, by omega, rfl, rfl, Or.inl rfl⟩
  · exact ⟨k + 1, k, by omega, by omega, rfl, rfl, Or.inr rfl⟩

section
variable (G : Good mid last L F a)
include G

theorem t_fwd_sp {x y z : ℕ} (h1 : SpS mid last L F x y) (h2 : TS mid last L F a y z) :
    SpS mid last L F y z := by
  rcases h2 with h | h
  · exact h
  · obtain ⟨i, j, hi, -, rfl, -, -⟩ := ch_idx h
    exact absurd (sp_faces h1).2 (G.hCsp i hi)

theorem t_fwd_ch {x y z : ℕ} (h1 : ChS a x y) (h2 : TS mid last L F a y z) : ChS a y z := by
  rcases h2 with h | h
  · obtain ⟨i, j, -, hj, -, rfl, -⟩ := ch_idx h1
    exact absurd (sp_faces h).1 (G.hCsp j hj)
  · exact h

/-- consecutive chain edges: indices -/
theorem ch_two {x y z : ℕ} (h1 : ChS a x y) (h2 : ChS a y z) :
    ∃ i j k, i < 5 ∧ j < 5 ∧ k < 5 ∧ x = a i ∧ y = a j ∧ z = a k ∧ (j = i + 1 ∨ i = j + 1) ∧
      (k = j + 1 ∨ j = k + 1) := by
  obtain ⟨i, j, hi, hj, rfl, rfl, e1⟩ := ch_idx h1
  obtain ⟨j', k, hj', hk, e, rfl, e2⟩ := ch_idx h2
  have := G.hai j j' hj hj' e
  subst this
  exact ⟨i, j, k, hi, hj, hk, rfl, rfl, rfl, e1, e2⟩

theorem ch_no_path5 {f1 f2 f3 f4 f5 f6 : ℕ} (h1 : ChS a f1 f2) (h2 : ChS a f2 f3) (h3 : ChS a f3 f4)
    (h4 : ChS a f4 f5) (h5 : ChS a f5 f6) (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  obtain ⟨i1, i2, i3, b1, b2, b3, rfl, rfl, rfl, -, -⟩ := ch_two G h1 h2
  obtain ⟨j3, i4, i5, c3, b4, b5, e3, rfl, rfl, -, -⟩ := ch_two G h3 h4
  obtain ⟨j5, i6, d5, b6, e5, rfl, -⟩ := ch_idx h5
  have := G.hai _ _ b3 c3 e3; subst this
  have := G.hai _ _ b5 d5 e5; subst this
  have hl : [i1, i2, i3, i4, i5, i6].Nodup :=
    List.Nodup.of_map a (by simpa only [List.map_cons, List.map_nil] using hnd)
  have hs : [i1, i2, i3, i4, i5, i6] ⊆ List.range 5 := by
    intro x hx; simp only [mem_cons, not_mem_nil, or_false] at hx
    rw [List.mem_range]; rcases hx with h | h | h | h | h | h <;> subst h <;> assumption
  have := (hl.subperm hs).length_le
  simp at this

theorem ch_no_apex {f1 f2 f3 f4 f5 c : ℕ} (hc : c ∉ mwEx mid last)
    (h1 : ChS a f1 f2) (h2 : ChS a f2 f3) (h3 : ChS a f3 f4) (h4 : ChS a f4 f5)
    (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : Str mid last (rq mid last + 1) (mid.length + 2) c f1) (a3 : Str mid last (rq mid last + 1) (mid.length + 2) c f3) (a5 : Str mid last (rq mid last + 1) (mid.length + 2) c f5) : False := by
  obtain ⟨i1, i2, i3, b1, b2, b3, rfl, rfl, rfl, s1, s2⟩ := ch_two G h1 h2
  obtain ⟨j3, i4, i5, c3, b4, b5, e3, rfl, rfl, s3, s4⟩ := ch_two G h3 h4
  have := G.hai _ _ b3 c3 e3; subst this
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have n : ∀ p q, a p ≠ a q → p ≠ q := fun p q h e => h (congrArg a e)
  have d13 := n i1 i3 hnd.1.2.1; have d15 := n i1 i5 hnd.1.2.2.2
  have d24 := n i2 i4 hnd.2.1.2.1; have d35 := n i3 i5 hnd.2.2.1.2
  have key : (i1 = 0 ∧ i3 = 2 ∧ i5 = 4) ∨ (i1 = 4 ∧ i3 = 2 ∧ i5 = 0) := by
    clear hnd n a1 a3 a5 h1 h2 h3 h4
    rcases s1 with h1 | h1 <;> rcases s2 with h2 | h2 <;> rcases s3 with h3 | h3 <;>
      rcases s4 with h4 | h4 <;> omega
  rcases key with ⟨r1, r3, r5⟩ | ⟨r1, r3, r5⟩
  · subst r1 r3 r5; exact G.hCa c hc a1 a3 a5
  · subst r1 r3 r5; exact G.hCa c hc a5 a3 a1

theorem ch_no_tri {x y z : ℕ} (h1 : ChS a x y) (h2 : ChS a y z) (h3 : Str mid last (rq mid last + 1) (mid.length + 2) z x) : False := by
  obtain ⟨i, j, k, bi, bj, bk, rfl, rfl, rfl, s1, s2⟩ := ch_two G h1 h2
  by_cases e : i = k
  · subst e; exact str_irrefl h3
  · rcases (show k = i + 2 ∨ i = k + 2 by omega) with r | r
    · subst r; exact G.hCt i (by omega) (str_symm h3)
    · subst r; exact G.hCt k (by omega) h3

theorem t_no_path5 {f1 f2 f3 f4 f5 f6 : ℕ} (h1 : TS mid last L F a f1 f2) (h2 : TS mid last L F a f2 f3)
    (h3 : TS mid last L F a f3 f4) (h4 : TS mid last L F a f4 f5) (h5 : TS mid last L F a f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  rcases h1 with s1 | z1
  · have s2 := t_fwd_sp G s1 h2; have s3 := t_fwd_sp G s2 h3
    have s4 := t_fwd_sp G s3 h4; have s5 := t_fwd_sp G s4 h5
    exact sp_no_path5 G.hF1 s1 s2 s3 s4 s5 hnd
  · have z2 := t_fwd_ch G z1 h2; have z3 := t_fwd_ch G z2 h3
    have z4 := t_fwd_ch G z3 h4; have z5 := t_fwd_ch G z4 h5
    exact ch_no_path5 G z1 z2 z3 z4 z5 hnd

theorem t_no_apex {f1 f2 f3 f4 f5 c : ℕ} (hc : c ∉ mwEx mid last)
    (h1 : TS mid last L F a f1 f2) (h2 : TS mid last L F a f2 f3) (h3 : TS mid last L F a f3 f4)
    (h4 : TS mid last L F a f4 f5) (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : Str mid last (rq mid last + 1) (mid.length + 2) c f1) (a3 : Str mid last (rq mid last + 1) (mid.length + 2) c f3) (a5 : Str mid last (rq mid last + 1) (mid.length + 2) c f5) : False := by
  rcases h1 with s1 | z1
  · have s2 := t_fwd_sp G s1 h2; have s3 := t_fwd_sp G s2 h3; have s4 := t_fwd_sp G s3 h4
    exact sp_no_apex G.hF1 G.hAp hc s1 s2 s3 s4 hnd a1 a3 a5
  · have z2 := t_fwd_ch G z1 h2; have z3 := t_fwd_ch G z2 h3; have z4 := t_fwd_ch G z3 h4
    exact ch_no_apex G hc z1 z2 z3 z4 hnd a1 a3 a5

theorem t_no_tri {x y z : ℕ} (h1 : TS mid last L F a x y) (h2 : TS mid last L F a y z)
    (h3 : Str mid last (rq mid last + 1) (mid.length + 2) z x) : False := by
  rcases h1 with s1 | z1
  · exact sp_no_tri G.hLL G.hF1 G.hFF s1 (t_fwd_sp G s1 h2) h3
  · exact ch_no_tri G z1 (t_fwd_ch G z1 h2) h3

/-! ### Legality -/

theorem t2_liftCheckB5X :
    liftCheckB5X (cfT2 mid last L F a) (adjRows (cfT2 mid last L F a).prog)
      (nearMatrix5 (cprsize (cfT2 mid last L F a).prog)
        (cprsize (cfT2 mid last L F a).prog + cpksize (cfT2 mid last L F a).prog)
        (adjRows (cfT2 mid last L F a).prog)) (mwEx mid last) = true := by
  have hm := G.hm
  unfold liftCheckB5X
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  rw [show (cfT2 mid last L F a).prog = mwProg mid last from rfl, cprsize_mw, cpksize_mw]
  constructor
  · apply liftOK5L_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
    have e1 := mw_lk_eq hm l1; have e2 := mw_lk_eq hm l2; have e3 := mw_lk_eq hm l3
    have e4 := mw_lk_eq hm l4
    have s1 := t2_dart hm h1; have s2 := t2_dart hm h2; have s3 := t2_dart hm h3
    have s4 := t2_dart hm h4; have s5 := t2_dart hm h5
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
    exact t_no_path5 G s1 s2 s3 s4 s5 hn
  · apply apexOK_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
    apply apexFree_of
    intro c1 hc1 c2 hc2 c4 hc4 k12 k14
    have e1 := mw_lk_eq hm l1; have e2 := mw_lk_eq hm l2; have e3 := mw_lk_eq hm l3
    have f12 := mw_lk_eq hm k12; have f14 := mw_lk_eq hm k14
    subst f12 f14
    have s1 := t2_dart hm h1; have s2 := t2_dart hm h2; have s3 := t2_dart hm h3
    have s4 := t2_dart hm h4
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have m1 := maskRows_trueF (mem_commonNbrs hc1).1
    have m3 := maskRows_trueF (mem_commonNbrs hc2).2
    have m5 := maskRows_trueF (mem_commonNbrs hc4).2
    have a1 := rows_str hm m1.1
    have a3 := rows_str hm m3.1
    have a5 := rows_str hm m5.1
    rw [e2] at a3
    exact t_no_apex G m1.2 s1 s2 s3 s4 hn a1 a3 a5

theorem t2_sparse :
    (cfmap (cfT2 mid last L F a)).map.Sparse ((cfmap (cfT2 mid last L F a)).map.insertE (cfcontract (cfT2 mid last L F a))) := by
  have hm := G.hm
  refine sparse_of_check (mw_isConfig mid last hm) rfl ?_
  intro d₁ h1 d₂ h2 he
  have s1 := t2_dart hm h1; have s2 := t2_dart hm h2
  rw [he] at s1
  by_contra hb
  rw [Bool.not_eq_false] at hb
  exact t_no_tri G s1 s2 (rows_str hm hb)

theorem mask_t2_one : (cfcontractMask (cfT2 mid last L F a)).getD 1 false = true := by
  have hm := G.hm
  rw [mask_t2 hm, mem_t2CC]
  have hR := rq_ge mid last
  refine ⟨by simp [mwC], ?_⟩
  simp only [mwC, cons_append, getD_cons_succ, getD_cons_zero]
  left; left
  refine ⟨le_refl _, by omega, by simpa using G.hL0, Or.inr ⟨by omega, G.hF0, ?_⟩⟩
  simp only [Nat.sub_self]; exact ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩

theorem creducibleLiftB5X_t2
    (hco : ∀ et : List Color,
      (cfmap (cfT2 mid last L F a)).map.CcRingTrace (cfcontract (cfT2 mid last L F a)) (cfring (cfT2 mid last L F a)).reverse et →
      KempeCoclosure ((cfmap (cfT2 mid last L F a)).map.RingTrace (cfring (cfT2 mid last L F a)).reverse) et) :
    (cfmap (cfT2 mid last L F a)).map.CReducibleLiftB₅X (cfring (cfT2 mid last L F a))
      (cfcontract (cfT2 mid last L F a)) (exemptAt (cfT2 mid last L F a).prog (mwEx mid last)) := by
  classical
  have hm := G.hm
  have hcfg : ConfigProg (cfT2 mid last L F a).prog := mw_isConfig mid last hm
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx, t2_sparse G, ?_,
    noLongLiftB5X_of_check (mw_isConfig mid last hm) (t2_liftCheckB5X G), hco⟩
  rw [length_cfcontract]
  have h1 := mask_t2_one G
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask (cfT2 mid last L F a))[1]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

theorem not_embed_t2_of_coclosure
    (hco : ∀ et : List Color,
      (cfmap (cfT2 mid last L F a)).map.CcRingTrace (cfcontract (cfT2 mid last L F a)) (cfring (cfT2 mid last L F a)).reverse et →
      KempeCoclosure ((cfmap (cfT2 mid last L F a)).map.RingTrace (cfring (cfT2 mid last L F a)).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfT2 mid last L F a)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfT2 mid last L F a)).map Gm h
      {z | (cfmap (cfT2 mid last L F a)).map.Kernel (cfring (cfT2 mid last L F a)) z}) : False :=
  not_embed_reducible_liftB₅X (embeddable_mw G.hm) hmin hpre (mw_exempt G.hm) (creducibleLiftB5X_t2 G hco)

end

end TH2
end FourColor
