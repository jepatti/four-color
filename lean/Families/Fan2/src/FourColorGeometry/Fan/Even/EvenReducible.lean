import FourColorGeometry.Fan.Even.EvenNoLift
import Lean632.LemmaB4

/-! # Config-side facts for the sparse sub-contracts of Franklin's even merge, every even n

For `cfFanP b d l W` with `notSparse l d b = false` (in particular `cfFanA/B/C W`):
off-ring, sparse, nonempty, `NoLongLiftB₄` (`fanP_config_facts`), and the port's
`CReducibleLiftB₄` given only the coloring coclosure (`creducibleLiftB4_fanP`). -/

namespace FourColor

open Hypermap

theorem mask_fanP_zero (b d l : Bool) (W : ℕ) : (cfcontractMask (cfFanP b d l W)).getD 0 false = true := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  refine ⟨?_, ?_⟩
  · show 0 < ctrmsize (fanProg (2 * W + 6)); rw [ctrmsize_fanG]; omega
  · show 0 ∈ fccP b d l W; rw [mem_fccP]; simp

theorem fanP_config_facts {b d l : Bool} (hs : notSparse l d b = false) (W : ℕ) :
    (∀ x ∈ (cfmap (cfFanP b d l W)).map.insertE (cfcontract (cfFanP b d l W)), x ∉ cfring (cfFanP b d l W)) ∧
    (cfmap (cfFanP b d l W)).map.Sparse ((cfmap (cfFanP b d l W)).map.insertE (cfcontract (cfFanP b d l W))) ∧
    1 ≤ (cfcontract (cfFanP b d l W)).length ∧
    (cfmap (cfFanP b d l W)).map.NoLongLiftB₄ (cfring (cfFanP b d l W)) (cfcontract (cfFanP b d l W)) := by
  classical
  obtain ⟨cpc, hcpc⟩ := cfctr_fanP hs W
  have hcfg : ConfigProg (cfFanP b d l W).prog := fanProg_isConfig _ (by omega)
  set cf := cfFanP b d l W
  have hmr0 : (List.replicate (cprsize cf.prog) false).length = cprsize cf.prog := by simp
  have hcm : (cfcontractMask cf).length = ctrmsize cf.prog := by
    rw [cfcontractMask, length_ctrmask]
  have hnilmask : listMask (List.replicate (cprsize cf.prog) false) (cpmap cf.prog).cpring
      = [] := listMask_eq_nil _ _ fun b hb => List.eq_of_mem_replicate hb
  have hctr : ctrList cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf)
      = (cfmap cf).map.insertE (cfcontract cf) := by
    rw [ctrList, hnilmask, List.map_nil, List.nil_append]
    rfl
  have hsp := sparse_cfctr hmr0 hcm hcpc
  rw [hctr] at hsp
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx,
    (Hypermap.sparse_cons.mp hsp).2, ?_, fanP_noLongLiftB4 hs W⟩
  rw [length_cfcontract]
  have h1 := mask_fanP_zero b d l W
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask cf)[0]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

/-- **`CReducibleLiftB₄` from the coloring coclosure alone**, every sparse sub-contract, every even n. -/
theorem creducibleLiftB4_fanP {b d l : Bool} (hs : notSparse l d b = false) (W : ℕ)
    (hco : ∀ et : List Color, (cfmap (cfFanP b d l W)).map.CcRingTrace (cfcontract (cfFanP b d l W))
      (cfring (cfFanP b d l W)).reverse et →
      KempeCoclosure ((cfmap (cfFanP b d l W)).map.RingTrace (cfring (cfFanP b d l W)).reverse) et) :
    (cfmap (cfFanP b d l W)).map.CReducibleLiftB₄ (cfring (cfFanP b d l W)) (cfcontract (cfFanP b d l W)) :=
  let h := fanP_config_facts hs W
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hco⟩

end FourColor

