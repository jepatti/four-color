import FourColorGeometry.PG.PGLegal
import FourColorGeometry.MW.MWReducer

/-! # Pentagon wheel with one gap: the spider contract is a legal reducer (no exemptions) -/

namespace FourColor
namespace PG

open _root_.List Hypermap StromquistPort MW

theorem cfPG_prog (j : ℕ) : (cfPG j).prog = pgProg j := rfl

theorem pg_liftCheckB5X (j : ℕ) :
    liftCheckB5X (cfPG j) (adjRows (cfPG j).prog)
      (nearMatrix5 (cprsize (cfPG j).prog) (cprsize (cfPG j).prog + cpksize (cfPG j).prog)
        (adjRows (cfPG j).prog)) [] = true := by
  unfold liftCheckB5X
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  rw [cfPG_prog, cprsize_pg, cpksize_pg]
  constructor
  · apply liftOK5L_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
    have e1 := pg_lk_eq j l1; have e2 := pg_lk_eq j l2; have e3 := pg_lk_eq j l3
    have e4 := pg_lk_eq j l4
    have s1 := pg_dart j h1; have s2 := pg_dart j h2; have s3 := pg_dart j h3
    have s4 := pg_dart j h4; have s5 := pg_dart j h5
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
    exact sp_no_path5 s1 s2 s3 s4 s5 hn
  · apply apexOK_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
    apply apexFree_of
    intro c1 hc1 c2 hc2 c4 hc4 k12 k14
    have e1 := pg_lk_eq j l1; have e2 := pg_lk_eq j l2; have e3 := pg_lk_eq j l3
    have f12 := pg_lk_eq j k12; have f14 := pg_lk_eq j k14
    subst f12 f14
    have s1 := pg_dart j h1; have s2 := pg_dart j h2; have s3 := pg_dart j h3
    have s4 := pg_dart j h4
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have m1 := maskRows_trueF (mem_commonNbrs hc1).1
    have m3 := maskRows_trueF (mem_commonNbrs hc2).2
    have m5 := maskRows_trueF (mem_commonNbrs hc4).2
    have a1 := rows_s j m1.1
    have a3 := rows_s j m3.1
    have a5 := rows_s j m5.1
    rw [e2] at a3
    exact sp_no_apex s1 s2 s3 s4 hn a1 a3 a5

theorem pg_noLongLiftB5X (j : ℕ) :
    (cfmap (cfPG j)).map.NoLongLiftB₅X (cfring (cfPG j)) (cfcontract (cfPG j))
      (exemptAt (cfPG j).prog []) :=
  noLongLiftB5X_of_check (pg_isConfig j) (pg_liftCheckB5X j)

theorem pg_sparse (j : ℕ) :
    (cfmap (cfPG j)).map.Sparse ((cfmap (cfPG j)).map.insertE (cfcontract (cfPG j))) := by
  refine sparse_of_check (pg_isConfig j) rfl ?_
  intro d₁ h1 d₂ h2 he
  have s1 := pg_dart j h1; have s2 := pg_dart j h2
  rw [he] at s1
  by_contra hb
  rw [Bool.not_eq_false] at hb
  exact sp_no_tri s1 s2 (rows_s j hb)

theorem pg_exempt (j : ℕ) : ∀ a, exemptAt (pgProg j) [] a →
    (cpmap (pgProg j)).map.Kernel (cpmap (pgProg j)).cpring.reverse a ∧
      (cpmap (pgProg j)).map.arity a ≠ 5 :=
  exemptAt_ok (pg_isConfig j) (by simp)

theorem mask_pg_zero (j : ℕ) : (cfcontractMask (cfPG j)).getD 0 false = true := by
  rw [mask_pg, mem_pgCC]
  refine ⟨by simp [pgC], ?_⟩
  simp only [pgC, cons_append, getD_cons_zero]
  left
  refine ⟨le_refl _, by omega, by simp, Or.inr ⟨by omega, by simp [ft]⟩⟩

/-- **The spider contract is a legal reducer (arity-aware Lemma B form)**, given coclosure. -/
theorem creducibleLiftB5X_pg (j : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfPG j)).map.CcRingTrace (cfcontract (cfPG j)) (cfring (cfPG j)).reverse et →
      KempeCoclosure ((cfmap (cfPG j)).map.RingTrace (cfring (cfPG j)).reverse) et) :
    (cfmap (cfPG j)).map.CReducibleLiftB₅X (cfring (cfPG j)) (cfcontract (cfPG j))
      (exemptAt (cfPG j).prog []) := by
  classical
  have hcfg : ConfigProg (cfPG j).prog := pg_isConfig j
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx, pg_sparse j, ?_,
    pg_noLongLiftB5X j, hco⟩
  rw [length_cfcontract]
  have h1 := mask_pg_zero j
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask (cfPG j))[0]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

theorem not_embed_pg_of_coclosure (j : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfPG j)).map.CcRingTrace (cfcontract (cfPG j)) (cfring (cfPG j)).reverse et →
      KempeCoclosure ((cfmap (cfPG j)).map.RingTrace (cfring (cfPG j)).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfPG j)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfPG j)).map Gm h
      {z | (cfmap (cfPG j)).map.Kernel (cfring (cfPG j)) z}) : False :=
  not_embed_reducible_liftB₅X (embeddable_pg j) hmin hpre (pg_exempt j) (creducibleLiftB5X_pg j hco)

end PG
end FourColor
