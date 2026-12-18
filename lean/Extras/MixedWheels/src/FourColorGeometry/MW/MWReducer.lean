import FourColorGeometry.MW.MWLegal
import FourColorGeometry.MW.MWRows

/-! # Mixed wheels: the spider contract is a legal reducer (sixes exempt), every block word

Assembles the port's lift check, sparseness check and exemption check from the structural
lemmas of `MWLegal`, `MWDarts` and `MWRows`. -/

namespace FourColor
namespace MW

open _root_.List Hypermap

variable {mid : List Bool} {last : Bool}

theorem cfMW_prog : (cfMW mid last).prog = mwProg mid last := rfl

section
variable (hm : mid ≠ []) (hbw : (rq mid last + 1) % 2 = 0) (hlw : legB mid last (mid.length + 1) = false)
include hm hbw hlw

/-- **The Near5 lift check with the sixes exempt passes for every block word.** -/
theorem mw_liftCheckB5X :
    liftCheckB5X (cfMW mid last) (adjRows (cfMW mid last).prog)
      (nearMatrix5 (cprsize (cfMW mid last).prog)
        (cprsize (cfMW mid last).prog + cpksize (cfMW mid last).prog)
        (adjRows (cfMW mid last).prog)) (mwEx mid last) = true := by
  unfold liftCheckB5X
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  rw [cfMW_prog, cprsize_mw, cpksize_mw]
  constructor
  · apply liftOK5L_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
    have e1 := mw_lk_eq hm l1; have e2 := mw_lk_eq hm l2; have e3 := mw_lk_eq hm l3
    have e4 := mw_lk_eq hm l4
    have s1 := mw_dart hm h1; have s2 := mw_dart hm h2; have s3 := mw_dart hm h3
    have s4 := mw_dart hm h4; have s5 := mw_dart hm h5
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
    exact sp_no_path5 hm hbw hlw s1 s2 s3 s4 s5 hn
  · apply apexOK_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
    apply apexFree_of
    intro c1 hc1 c2 hc2 c4 hc4 k12 k14
    have e1 := mw_lk_eq hm l1; have e2 := mw_lk_eq hm l2; have e3 := mw_lk_eq hm l3
    have f12 := mw_lk_eq hm k12; have f14 := mw_lk_eq hm k14
    subst f12 f14
    have s1 := mw_dart hm h1; have s2 := mw_dart hm h2; have s3 := mw_dart hm h3
    have s4 := mw_dart hm h4
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have m1 := maskRows_trueF (mem_commonNbrs hc1).1
    have m3 := maskRows_trueF (mem_commonNbrs hc2).2
    have m5 := maskRows_trueF (mem_commonNbrs hc4).2
    have a1 := rows_str hm m1.1
    have a3 := rows_str hm m3.1
    have a5 := rows_str hm m5.1
    rw [e2] at a3
    exact sp_no_apex hm hbw hlw m1.2 s1 s2 s3 s4 hn a1 a3 a5

/-- **No long lifted path (sixes exempt), every block word.** -/
theorem mw_noLongLiftB5X :
    (cfmap (cfMW mid last)).map.NoLongLiftB₅X (cfring (cfMW mid last)) (cfcontract (cfMW mid last))
      (exemptAt (cfMW mid last).prog (mwEx mid last)) :=
  noLongLiftB5X_of_check (mw_isConfig mid last hm) (mw_liftCheckB5X hm hbw hlw)

/-- **The spider contract is sparse, every block word.** -/
theorem mw_sparse :
    (cfmap (cfMW mid last)).map.Sparse ((cfmap (cfMW mid last)).map.insertE (cfcontract (cfMW mid last))) := by
  refine sparse_of_check (mw_isConfig mid last hm) rfl ?_
  intro d₁ h1 d₂ h2 he
  have s1 := mw_dart hm h1; have s2 := mw_dart hm h2
  rw [he] at s1
  by_contra hb
  rw [Bool.not_eq_false] at hb
  exact sp_no_tri hm hbw hlw s1 s2 (rows_str hm hb)

end

theorem mw_exempt (hm : mid ≠ []) : ∀ a, exemptAt (mwProg mid last) (mwEx mid last) a →
    (cpmap (mwProg mid last)).map.Kernel (cpmap (mwProg mid last)).cpring.reverse a ∧
      (cpmap (mwProg mid last)).map.arity a ≠ 5 := by
  apply exemptAt_ok (mw_isConfig mid last hm)
  intro s hs
  simp only [mwEx, mem_map, mem_filter, mem_range] at hs
  obtain ⟨i, ⟨hi, hsix⟩, rfl⟩ := hs
  rw [cprsize_mw, kerAr_mw mid last hm, Nat.add_sub_cancel_left]
  refine ⟨by omega, ?_⟩
  have hlen : i < ((true :: mid ++ [last]).map ar6).length := by simp; omega
  rw [getD_eq_getElem?_getD, getElem?_append_left hlen, getElem?_map]
  rw [getD_eq_getElem?_getD] at hsix
  rcases h : (true :: mid ++ [last])[i]? with _ | b
  · rw [h] at hsix; simp at hsix
  · rw [h] at hsix; simp at hsix; subst hsix; simp [ar6]

theorem mask_mw_one (hm : mid ≠ []) : (cfcontractMask (cfMW mid last)).getD 1 false = true := by
  rw [mask_mw hm, mem_mwCC]
  have hR := rq_ge mid last
  refine ⟨by simp [mwC], ?_⟩
  simp only [mwC, cons_append, getD_cons_succ, getD_cons_zero]
  left
  refine ⟨le_refl _, by omega, ?_, Or.inr ⟨by omega, rfl, ?_⟩⟩
  · simp [legB]
  · simp only [Nat.sub_self]; exact ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩

/-- **The spider contract is a legal reducer (arity-aware Lemma B form), every block word**,
given the coclosure condition. -/
theorem creducibleLiftB5X_mw (hm : mid ≠ []) (hbw : (rq mid last + 1) % 2 = 0) (hlw : legB mid last (mid.length + 1) = false)
    (hco : ∀ et : List Color,
      (cfmap (cfMW mid last)).map.CcRingTrace (cfcontract (cfMW mid last)) (cfring (cfMW mid last)).reverse et →
      KempeCoclosure ((cfmap (cfMW mid last)).map.RingTrace (cfring (cfMW mid last)).reverse) et) :
    (cfmap (cfMW mid last)).map.CReducibleLiftB₅X (cfring (cfMW mid last)) (cfcontract (cfMW mid last))
      (exemptAt (cfMW mid last).prog (mwEx mid last)) := by
  classical
  have hcfg : ConfigProg (cfMW mid last).prog := mw_isConfig mid last hm
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx, mw_sparse hm hbw hlw, ?_,
    mw_noLongLiftB5X hm hbw hlw, hco⟩
  rw [length_cfcontract]
  have h1 := mask_mw_one (last := last) hm
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask (cfMW mid last))[1]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

theorem not_embed_mw_of_coclosure (hm : mid ≠ []) (hbw : (rq mid last + 1) % 2 = 0) (hlw : legB mid last (mid.length + 1) = false)
    (hco : ∀ et : List Color,
      (cfmap (cfMW mid last)).map.CcRingTrace (cfcontract (cfMW mid last)) (cfring (cfMW mid last)).reverse et →
      KempeCoclosure ((cfmap (cfMW mid last)).map.RingTrace (cfring (cfMW mid last)).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfMW mid last)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfMW mid last)).map Gm h
      {z | (cfmap (cfMW mid last)).map.Kernel (cfring (cfMW mid last)) z}) : False :=
  not_embed_reducible_liftB₅X (embeddable_mw hm) hmin hpre (mw_exempt hm)
    (creducibleLiftB5X_mw hm hbw hlw hco)

end MW
end FourColor
