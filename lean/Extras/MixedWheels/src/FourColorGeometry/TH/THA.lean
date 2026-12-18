import FourColorGeometry.MW.MWCompat

/-! # Spider plus satellite: a two-part contract on any mixed wheel

On the mixed wheel `mwProg mid last` (ring `R = rq mid last + 1`, hub degree `n = mid.length + 2`)
the contract is (1) the greedy spider of `MW` (hub – legs – even ring names) and (2) a
*satellite*: one wheel face `s` that is not a leg, joined to its odd ring neighbors.  The parts
share no face (spider faces: hub, legs, even names; satellite faces: `R + s`, odd names), and the
satellite is a star, so every chain of contract edges stays in one part and a chain in the
satellite has at most two edges.  Legality therefore reduces to the spider's (`MWLegal`), which
only needs an even ring. -/

namespace FourColor
namespace TH

open _root_.List Hypermap MW

/-- the satellite: wheel face `s` and its odd ring neighbors -/
def SatS (mid : List Bool) (last : Bool) (s x y : ℕ) : Prop :=
  (x = rq mid last + 1 + s ∧ y < rq mid last + 1 ∧ y % 2 = 1 ∧ WAdj mid last (rq mid last + 1) s y) ∨
  (y = rq mid last + 1 + s ∧ x < rq mid last + 1 ∧ x % 2 = 1 ∧ WAdj mid last (rq mid last + 1) s x)

instance (mid : List Bool) (last : Bool) (s x y : ℕ) : Decidable (SatS mid last s x y) := by
  unfold SatS; infer_instance

/-- the two-part contract relation -/
def TS (mid : List Bool) (last : Bool) (s x y : ℕ) : Prop :=
  MW.SpS mid last (rq mid last + 1) (mid.length + 2) x y ∨ SatS mid last s x y

instance (mid : List Bool) (last : Bool) (s x y : ℕ) : Decidable (TS mid last s x y) := by
  unfold TS; infer_instance

def thCC (mid : List Bool) (last : Bool) (s : ℕ) : List ℕ :=
  (range (mwC mid last).length).filter fun t =>
    decide (TS mid last s ((mwC mid last).getD t (0, 0)).1 ((mwC mid last).getD t (0, 0)).2)

/-- **A mixed wheel with the spider + satellite contract.** -/
def cfTH (mid : List Bool) (last : Bool) (s : ℕ) : Config := ⟨false, thCC mid last s, mwProg mid last⟩

variable {mid : List Bool} {last : Bool} {s : ℕ}

theorem ts_symm {a b : ℕ} (h : TS mid last s a b) : TS mid last s b a := by
  rcases h with h | h
  · exact Or.inl (Or.symm h)
  · right; unfold SatS at h ⊢; tauto

theorem mask_th (hm : mid ≠ []) (i : ℕ) :
    (cfcontractMask (cfTH mid last s)).getD i false = true ↔ i ∈ thCC mid last s := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    show i < ctrmsize (mwProg mid last)
    rw [ctrmsize_mw hm]
    simp only [thCC, mem_filter, mem_range] at h; exact h.1

theorem mem_thCC {i : ℕ} : i ∈ thCC mid last s ↔ i < (mwC mid last).length ∧
    TS mid last s ((mwC mid last).getD i (0, 0)).1 ((mwC mid last).getD i (0, 0)).2 := by
  simp [thCC]

/-- **Every lifted dart of the contract runs along a contract edge.** -/
theorem th_dart (hm : mid ≠ []) {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfTH mid last s)) :
    TS mid last s d.2.1 d.2.2 := by
  obtain ⟨i, hi, hmk, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  have hL : ctrmsize (cfTH mid last s).prog = (mwC mid last).length := ctrmsize_mw hm
  have hiC := (mask_th hm i).mp hmk
  have hcp : (cfTH mid last s).prog = mwProg mid last := rfl
  have hb := ctrband_eq_band (mwProg mid last) (range (rq mid last + 1))
    (range' (rq mid last + 1) (mid.length + 3))
    (singleMask (ctrmsize (cfTH mid last s).prog) i) (RYH_mw mid last) (mw_isConfig mid last hm).2
    (by rw [← bandL_mw.range_add_eq]; exact nodup_range) (by simp [cprsize_mw])
    (by simp [cpksize_mw]) (by rw [length_singleMask, hcp])
  rw [ctrE_mw mid last hm, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, ← bandL_mw.range_add_eq, length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  have hsp := (mem_thCC.mp hiC).2
  rcases hbt with h | h <;> rcases hbh with h' | h'
  · exact absurd (h.symm.trans h') hne
  · rw [← h, ← h']; exact hsp
  · rw [← h, ← h']; exact ts_symm hsp
  · exact absurd (h.symm.trans h') hne

/-! ### The two parts are apart -/

local notation "RR" => rq mid last + 1
local notation "NN" => mid.length + 2

/-- satellite faces -/
def SatF (mid : List Bool) (last : Bool) (s v : ℕ) : Prop :=
  v = rq mid last + 1 + s ∨ (v < rq mid last + 1 ∧ v % 2 = 1)

theorem sat_faces {x y : ℕ} (h : SatS mid last s x y) : SatF mid last s x ∧ SatF mid last s y := by
  unfold SatS at h; unfold SatF; omega

theorem sp_not_satf (hs : s < NN) (hls : legB mid last s = false) {x y : ℕ}
    (h : MW.SpS mid last RR NN x y) : ¬ SatF mid last s x ∧ ¬ SatF mid last s y := by
  have key : ∀ v, IsLeg mid last v → ¬ SatF mid last s v := by
    intro v ⟨h1, h2, h3⟩ hv
    unfold SatF at hv
    rcases hv with rfl | hv
    · rw [show rq mid last + 1 + s - (rq mid last + 1) = s by omega, hls] at h3; exact absurd h3 (by simp)
    · omega
  rcases sp_struct h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · refine ⟨key x hx, ?_⟩
    unfold SatF; rcases hy with hy | ⟨a, b, -⟩ <;> omega
  · refine ⟨?_, key y hy⟩
    unfold SatF; rcases hx with hx | ⟨a, b, -⟩ <;> omega

/-- the middle of a two-edge satellite path is the centre -/
theorem sat_mid {a b c : ℕ} (h1 : SatS mid last s a b) (h2 : SatS mid last s b c) (hac : a ≠ c) :
    b = RR + s := by
  unfold SatS at h1 h2; omega

theorem sat_no_path3 {a b c d : ℕ} (h1 : SatS mid last s a b) (h2 : SatS mid last s b c)
    (h3 : SatS mid last s c d) (hac : a ≠ c) (hbd : b ≠ d) (hbc : b ≠ c) : False :=
  hbc ((sat_mid h1 h2 hac).trans (sat_mid h2 h3 hbd).symm)

section
variable (hm : mid ≠ []) (hbw : (rq mid last + 1) % 2 = 0) (hlw : legB mid last (mid.length + 1) = false)
  (hs : s < mid.length + 2) (hls : legB mid last s = false)
include hs hls

theorem t_fwd_sp {a b c : ℕ} (h1 : MW.SpS mid last RR NN a b) (h2 : TS mid last s b c) :
    MW.SpS mid last RR NN b c := by
  rcases h2 with h | h
  · exact h
  · exact absurd (sat_faces h).1 (sp_not_satf hs hls h1).2

theorem t_fwd_sat {a b c : ℕ} (h1 : SatS mid last s a b) (h2 : TS mid last s b c) : SatS mid last s b c := by
  rcases h2 with h | h
  · exact absurd (sat_faces h1).2 (sp_not_satf hs hls h).1
  · exact h

include hm hbw hlw

theorem t_no_path5 {f1 f2 f3 f4 f5 f6 : ℕ} (h1 : TS mid last s f1 f2) (h2 : TS mid last s f2 f3)
    (h3 : TS mid last s f3 f4) (h4 : TS mid last s f4 f5) (h5 : TS mid last s f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  rcases h1 with s1 | z1
  · have s2 := t_fwd_sp hs hls s1 h2; have s3 := t_fwd_sp hs hls s2 h3
    have s4 := t_fwd_sp hs hls s3 h4; have s5 := t_fwd_sp hs hls s4 h5
    exact MW.sp_no_path5 hm hbw hlw s1 s2 s3 s4 s5 hnd
  · have z2 := t_fwd_sat hs hls z1 h2; have z3 := t_fwd_sat hs hls z2 h3
    simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
    exact sat_no_path3 z1 z2 z3 hnd.1.2.1 hnd.2.1.2.1 hnd.2.1.1

theorem t_no_apex {f1 f2 f3 f4 f5 c : ℕ} (hc : c ∉ mwEx mid last)
    (h1 : TS mid last s f1 f2) (h2 : TS mid last s f2 f3) (h3 : TS mid last s f3 f4) (h4 : TS mid last s f4 f5)
    (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : Str mid last RR NN c f1) (a3 : Str mid last RR NN c f3) (a5 : Str mid last RR NN c f5) : False := by
  rcases h1 with s1 | z1
  · have s2 := t_fwd_sp hs hls s1 h2; have s3 := t_fwd_sp hs hls s2 h3; have s4 := t_fwd_sp hs hls s3 h4
    exact MW.sp_no_apex hm hbw hlw hc s1 s2 s3 s4 hnd a1 a3 a5
  · have z2 := t_fwd_sat hs hls z1 h2; have z3 := t_fwd_sat hs hls z2 h3
    simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
    exact sat_no_path3 z1 z2 z3 hnd.1.2.1 hnd.2.1.2.1 hnd.2.1.1

theorem t_no_tri {a b c : ℕ} (h1 : TS mid last s a b) (h2 : TS mid last s b c)
    (h3 : Str mid last RR NN c a) : False := by
  rcases h1 with s1 | z1
  · exact MW.sp_no_tri hm hbw hlw s1 (t_fwd_sp hs hls s1 h2) h3
  · have z2 := t_fwd_sat hs hls z1 h2
    by_cases hac : a = c
    · subst hac; exact str_irrefl h3
    · have hb := sat_mid z1 z2 hac
      have ha : a < RR ∧ a % 2 = 1 := by unfold SatS at z1; omega
      have hc : c < RR ∧ c % 2 = 1 := by unfold SatS at z2; omega
      have := str_ring_ring hc.1 ha.1 h3
      omega

end

/-! ### Legality -/

theorem cfTH_prog : (cfTH mid last s).prog = mwProg mid last := rfl

section
variable (hm : mid ≠ []) (hbw : (rq mid last + 1) % 2 = 0) (hlw : legB mid last (mid.length + 1) = false)
  (hs : s < mid.length + 2) (hls : legB mid last s = false)
include hm hbw hlw hs hls

theorem th_liftCheckB5X :
    liftCheckB5X (cfTH mid last s) (adjRows (cfTH mid last s).prog)
      (nearMatrix5 (cprsize (cfTH mid last s).prog)
        (cprsize (cfTH mid last s).prog + cpksize (cfTH mid last s).prog)
        (adjRows (cfTH mid last s).prog)) (mwEx mid last) = true := by
  unfold liftCheckB5X
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  rw [cfTH_prog, cprsize_mw, cpksize_mw]
  constructor
  · apply liftOK5L_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
    have e1 := mw_lk_eq hm l1; have e2 := mw_lk_eq hm l2; have e3 := mw_lk_eq hm l3
    have e4 := mw_lk_eq hm l4
    have s1 := th_dart hm h1; have s2 := th_dart hm h2; have s3 := th_dart hm h3
    have s4 := th_dart hm h4; have s5 := th_dart hm h5
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
    exact t_no_path5 hm hbw hlw hs hls s1 s2 s3 s4 s5 hn
  · apply apexOK_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
    apply apexFree_of
    intro c1 hc1 c2 hc2 c4 hc4 k12 k14
    have e1 := mw_lk_eq hm l1; have e2 := mw_lk_eq hm l2; have e3 := mw_lk_eq hm l3
    have f12 := mw_lk_eq hm k12; have f14 := mw_lk_eq hm k14
    subst f12 f14
    have s1 := th_dart hm h1; have s2 := th_dart hm h2; have s3 := th_dart hm h3
    have s4 := th_dart hm h4
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have m1 := maskRows_trueF (mem_commonNbrs hc1).1
    have m3 := maskRows_trueF (mem_commonNbrs hc2).2
    have m5 := maskRows_trueF (mem_commonNbrs hc4).2
    have a1 := rows_str hm m1.1
    have a3 := rows_str hm m3.1
    have a5 := rows_str hm m5.1
    rw [e2] at a3
    exact t_no_apex hm hbw hlw hs hls m1.2 s1 s2 s3 s4 hn a1 a3 a5

theorem th_noLongLiftB5X :
    (cfmap (cfTH mid last s)).map.NoLongLiftB₅X (cfring (cfTH mid last s)) (cfcontract (cfTH mid last s))
      (exemptAt (cfTH mid last s).prog (mwEx mid last)) :=
  noLongLiftB5X_of_check (mw_isConfig mid last hm) (th_liftCheckB5X hm hbw hlw hs hls)

theorem th_sparse :
    (cfmap (cfTH mid last s)).map.Sparse ((cfmap (cfTH mid last s)).map.insertE (cfcontract (cfTH mid last s))) := by
  refine sparse_of_check (mw_isConfig mid last hm) rfl ?_
  intro d₁ h1 d₂ h2 he
  have s1 := th_dart hm h1; have s2 := th_dart hm h2
  rw [he] at s1
  by_contra hb
  rw [Bool.not_eq_false] at hb
  exact t_no_tri hm hbw hlw hs hls s1 s2 (rows_str hm hb)

end

theorem mask_th_one (hm : mid ≠ []) : (cfcontractMask (cfTH mid last s)).getD 1 false = true := by
  rw [mask_th hm, mem_thCC]
  have hR := rq_ge mid last
  refine ⟨by simp [mwC], ?_⟩
  simp only [mwC, cons_append, getD_cons_succ, getD_cons_zero]
  left; left
  refine ⟨le_refl _, by omega, ?_, Or.inr ⟨by omega, rfl, ?_⟩⟩
  · simp [legB]
  · simp only [Nat.sub_self]; exact ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩

/-- **The spider + satellite contract is a legal reducer (arity-aware Lemma B form)**, given the
coclosure condition. -/
theorem creducibleLiftB5X_th (hm : mid ≠ []) (hbw : (rq mid last + 1) % 2 = 0)
    (hlw : legB mid last (mid.length + 1) = false) (hs : s < mid.length + 2) (hls : legB mid last s = false)
    (hco : ∀ et : List Color,
      (cfmap (cfTH mid last s)).map.CcRingTrace (cfcontract (cfTH mid last s)) (cfring (cfTH mid last s)).reverse et →
      KempeCoclosure ((cfmap (cfTH mid last s)).map.RingTrace (cfring (cfTH mid last s)).reverse) et) :
    (cfmap (cfTH mid last s)).map.CReducibleLiftB₅X (cfring (cfTH mid last s)) (cfcontract (cfTH mid last s))
      (exemptAt (cfTH mid last s).prog (mwEx mid last)) := by
  classical
  have hcfg : ConfigProg (cfTH mid last s).prog := mw_isConfig mid last hm
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx, th_sparse hm hbw hlw hs hls, ?_,
    th_noLongLiftB5X hm hbw hlw hs hls, hco⟩
  rw [length_cfcontract]
  have h1 := mask_th_one (last := last) (s := s) hm
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask (cfTH mid last s))[1]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

theorem not_embed_th_of_coclosure (hm : mid ≠ []) (hbw : (rq mid last + 1) % 2 = 0)
    (hlw : legB mid last (mid.length + 1) = false) (hs : s < mid.length + 2) (hls : legB mid last s = false)
    (hco : ∀ et : List Color,
      (cfmap (cfTH mid last s)).map.CcRingTrace (cfcontract (cfTH mid last s)) (cfring (cfTH mid last s)).reverse et →
      KempeCoclosure ((cfmap (cfTH mid last s)).map.RingTrace (cfring (cfTH mid last s)).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfTH mid last s)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfTH mid last s)).map Gm h
      {z | (cfmap (cfTH mid last s)).map.Kernel (cfring (cfTH mid last s)) z}) : False :=
  not_embed_reducible_liftB₅X (embeddable_mw hm) hmin hpre (mw_exempt hm)
    (creducibleLiftB5X_th hm hbw hlw hs hls hco)

end TH
end FourColor
