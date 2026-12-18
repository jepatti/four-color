import FourColorGeometry.Franklin.FrDarts
import FourColorGeometry.Fan.KerArity
import FourColorGeometry.Fan.FanAllN
import Lean632.LemmaB5X
import Lean632.LiftCheckB5X
import Lean632.SparseCheck

/-! # Franklin's contract is a legal reducer (arity-aware Lemma B, the sixes exempt), every `n = m + 5`

The contract is a spider at the hub, so a lifted path has at most four darts, and the apex of
a four-dart path `foot – leg – hub – leg – foot` must touch the hub and two feet: only the six
between two legs does that, and the sixes (kernel names `2m+8 .. 3m+10`) are exempt. -/

namespace FourColor

open _root_.List Hypermap

/-- Split every disjunction in hypothesis `h` into separate goals. -/
macro "split_hypF2" h:ident : tactic =>
  `(tactic| (revert $h:ident; simp only [or_imp, and_imp, forall_and]; and_intros <;> intros))

theorem sp_ring_uniqueF {m x y z : ℕ} (hx : x < 2 * m + 8) (hy : SpSF m x y) (hz : SpSF m x z) : y = z := by
  unfold SpSF SpF at hy hz
  omega

theorem sp_kkF {m x y : ℕ} (hx : 2 * m + 8 ≤ x) (hy : 2 * m + 8 ≤ y) (h : SpSF m x y) :
    (x = 3 * m + 13 ∧ y ≤ 3 * m + 11) ∨ (y = 3 * m + 13 ∧ x ≤ 3 * m + 11) := by
  unfold SpSF SpF at h
  omega

theorem sp_ring_ne3 {m x y : ℕ} (hx : x < 2 * m + 8) (h : SpSF m x y) : x ≠ 3 := by
  unfold SpSF SpF at h
  omega

/-- The contract forest has no path of five edges. -/
theorem sp_no_path5F {m f1 f2 f3 f4 f5 f6 : ℕ} (h1 : SpSF m f1 f2) (h2 : SpSF m f2 f3)
    (h3 : SpSF m f3 f4) (h4 : SpSF m f4 f5) (h5 : SpSF m f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : 2 * m + 8 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (sp_ring_uniqueF (by omega) h1.symm h2)
  have k3 : 2 * m + 8 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (sp_ring_uniqueF (by omega) h2.symm h3)
  have k4 : 2 * m + 8 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2.1 (sp_ring_uniqueF (by omega) h3.symm h4)
  have k5 : 2 * m + 8 ≤ f5 := by
    by_contra h; exact hnd.2.2.2.1.2 (sp_ring_uniqueF (by omega) h4.symm h5)
  have a := sp_kkF k2 k3 h2
  have b := sp_kkF k3 k4 h3
  have c := sp_kkF k4 k5 h4
  omega

theorem kfive_ring {m c p : ℕ} (hp : p < 2 * m + 8) (h : AdjF m c p) :
    (c = 3 * m + 11 → p = 3 ∨ p = 4) ∧ (c = 3 * m + 12 → p = 2 ∨ p = 3) := by
  fl_unfold at h
  omega

/-- No face outside the sixes touches both ends and the middle of a four-edge contract path. -/
theorem sp_no_apexF {m f1 f2 f3 f4 f5 c : ℕ} (hc : ¬ (2 * m + 8 ≤ c ∧ c < 3 * m + 11))
    (h1 : SpSF m f1 f2) (h2 : SpSF m f2 f3) (h3 : SpSF m f3 f4) (h4 : SpSF m f4 f5)
    (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : AdjF m c f1) (a3 : AdjF m c f3) (a5 : AdjF m c f5) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  have k2 : 2 * m + 8 ≤ f2 := by
    by_contra h; exact hnd.1.2.1 (sp_ring_uniqueF (by omega) h1.symm h2)
  have k3 : 2 * m + 8 ≤ f3 := by
    by_contra h; exact hnd.2.1.2.1 (sp_ring_uniqueF (by omega) h2.symm h3)
  have k4 : 2 * m + 8 ≤ f4 := by
    by_contra h; exact hnd.2.2.1.2 (sp_ring_uniqueF (by omega) h3.symm h4)
  have a := sp_kkF k2 k3 h2
  have b := sp_kkF k3 k4 h3
  have hf3 : f3 = 3 * m + 13 := by omega
  have r1 : f1 < 2 * m + 8 := by
    by_contra h; have := sp_kkF (by omega) k2 h1; omega
  have r5 : f5 < 2 * m + 8 := by
    by_contra h; have := sp_kkF k4 (by omega) h4; omega
  subst hf3
  rw [show 3 * m + 13 = kn m (m + 5) by simp only [kn]; omega] at a3
  have hh := hub_nbrF a3
  simp only [kn] at hh
  have g1 := kfive_ring r1 a1
  have g5 := kfive_ring r5 a5
  have n1 := sp_ring_ne3 r1 h1
  have n5 := sp_ring_ne3 r5 h4.symm
  have hne := hnd.1.2.2.2
  omega

set_option maxHeartbeats 8000000 in
/-- Two consecutive contract edges never close a triangle (and no face touches itself). -/
theorem sp_no_triF {m a b c : ℕ} (h1 : SpSF m a b) (h2 : SpSF m b c) (h3 : AdjF m c a) : False := by
  unfold SpSF SpF at h1 h2
  fl_unfold at h3
  split_hypF2 h1
  all_goals split_hypF2 h2
  all_goals omega

/-- The exempt faces: the sixes, kernel names `2m+8 .. 3m+10`. -/
def frEx (m : ℕ) : List ℕ := range' (2 * m + 8) (m + 3)

theorem kerAr_fr_six (m i : ℕ) (hi : i < m + 3) : (kerAr (frN m)).getD i 5 = 6 := by
  rw [(ringAr_frN m).2]
  rcases i with _ | _ | i
  · rfl
  · rfl
  · simp only [getD_cons_succ]
    rw [getD_eq_getElem?_getD, getElem?_append_left (by simp; omega)]
    simp [getElem?_replicate]
    rw [if_pos (by omega)]; rfl

theorem fr_exempt (m : ℕ) : ∀ a, exemptAt (frN m) (frEx m) a →
    (cpmap (frN m)).map.Kernel (cpmap (frN m)).cpring.reverse a ∧ (cpmap (frN m)).map.arity a ≠ 5 := by
  apply exemptAt_ok (frN_isConfig m)
  intro s hs
  rw [frEx, mem_range'_1] at hs
  rw [cprsize_frN]
  refine ⟨by omega, ?_⟩
  rw [kerAr_fr_six m _ (by omega)]
  omega

theorem maskRows_trueF {ex : List ℕ} {N : ℕ} {rows : List (List Bool)} {t p : ℕ}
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

/-- **The Near5 lift check with the sixes exempt passes for Franklin's wheel, every n.** -/
theorem fr_liftCheckB5X (m : ℕ) :
    liftCheckB5X (cfFr m) (adjRows (cfFr m).prog)
      (nearMatrix5 (cprsize (cfFr m).prog) (cprsize (cfFr m).prog + cpksize (cfFr m).prog)
        (adjRows (cfFr m).prog)) (frEx m) = true := by
  unfold liftCheckB5X
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  rw [cfFr_prog, cprsize_frN, cpksize_frN, show 2 * m + 8 + (m + 6) = 3 * m + 14 by omega]
  constructor
  · apply liftOK5L_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
    have e1 := fr_lk_eq l1; have e2 := fr_lk_eq l2; have e3 := fr_lk_eq l3; have e4 := fr_lk_eq l4
    have s1 := fr_dart h1; have s2 := fr_dart h2; have s3 := fr_dart h3; have s4 := fr_dart h4
    have s5 := fr_dart h5
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
    exact sp_no_path5F s1 s2 s3 s4 s5 hn
  · apply apexOK_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
    apply apexFree_of
    intro c1 hc1 c2 hc2 c4 hc4 k12 k14
    have e1 := fr_lk_eq l1; have e2 := fr_lk_eq l2; have e3 := fr_lk_eq l3
    have f12 := fr_lk_eq k12; have f14 := fr_lk_eq k14
    subst f12 f14
    have s1 := fr_dart h1; have s2 := fr_dart h2; have s3 := fr_dart h3; have s4 := fr_dart h4
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have m1 := maskRows_trueF (mem_commonNbrs hc1).1
    have m3 := maskRows_trueF (mem_commonNbrs hc2).2
    have m5 := maskRows_trueF (mem_commonNbrs hc4).2
    have a1 := rows_adjF m1.1
    have a3 := rows_adjF m3.1
    have a5 := rows_adjF m5.1
    rw [e2] at a3
    have hc : ¬ (2 * m + 8 ≤ c1 ∧ c1 < 3 * m + 11) := fun h => m1.2 (by
      rw [frEx, mem_range'_1]; omega)
    exact sp_no_apexF hc s1 s2 s3 s4 hn a1 a3 a5

/-- **No long lifted path (sixes exempt), Franklin's wheel, every n.** -/
theorem fr_noLongLiftB5X (m : ℕ) :
    (cfmap (cfFr m)).map.NoLongLiftB₅X (cfring (cfFr m)) (cfcontract (cfFr m))
      (exemptAt (cfFr m).prog (frEx m)) :=
  noLongLiftB5X_of_check (frN_isConfig m) (fr_liftCheckB5X m)

/-- **Franklin's contract is sparse, every n.** -/
theorem fr_sparse (m : ℕ) :
    (cfmap (cfFr m)).map.Sparse ((cfmap (cfFr m)).map.insertE (cfcontract (cfFr m))) := by
  refine sparse_of_check (frN_isConfig m) rfl ?_
  intro d₁ h1 d₂ h2 he
  have s1 := fr_dart h1; have s2 := fr_dart h2
  rw [he] at s1
  by_contra hb
  rw [Bool.not_eq_false] at hb
  exact sp_no_triF s1 s2 (rows_adjF hb)

theorem embeddable_fr (m : ℕ) : (cfmap (cfFr m)).map.Embeddable (cfring (cfFr m)) :=
  embeddable_frN m

theorem mask_fr_one (m : ℕ) : (cfcontractMask (cfFr m)).getD 1 false = true := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  refine ⟨?_, mem_frCC.mpr (Or.inl rfl)⟩
  rw [cfFr_prog, ctrmsize_frN]; omega

/-- **Franklin's contract is a legal reducer (arity-aware Lemma B form), every hub degree `m + 5`**,
given the ring-coloring (coclosure) condition. -/
theorem creducibleLiftB5X_fr (m : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfFr m)).map.CcRingTrace (cfcontract (cfFr m)) (cfring (cfFr m)).reverse et →
      KempeCoclosure ((cfmap (cfFr m)).map.RingTrace (cfring (cfFr m)).reverse) et) :
    (cfmap (cfFr m)).map.CReducibleLiftB₅X (cfring (cfFr m)) (cfcontract (cfFr m))
      (exemptAt (cfFr m).prog (frEx m)) := by
  classical
  have hcfg : ConfigProg (cfFr m).prog := frN_isConfig m
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx, fr_sparse m, ?_,
    fr_noLongLiftB5X m, hco⟩
  rw [length_cfcontract]
  have h1 := mask_fr_one m
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask (cfFr m))[1]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

/-- **Franklin's wheel with hub degree `m + 5` does not embed in a minimal counterexample**, given
the coclosure condition for its contract. -/
theorem not_embed_fr_of_coclosure (m : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfFr m)).map.CcRingTrace (cfcontract (cfFr m)) (cfring (cfFr m)).reverse et →
      KempeCoclosure ((cfmap (cfFr m)).map.RingTrace (cfring (cfFr m)).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfFr m)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfFr m)).map Gm h
      {z | (cfmap (cfFr m)).map.Kernel (cfring (cfFr m)) z}) : False :=
  not_embed_reducible_liftB₅X (embeddable_fr m) hmin hpre (fr_exempt m)
    (creducibleLiftB5X_fr m hco)

end FourColor
