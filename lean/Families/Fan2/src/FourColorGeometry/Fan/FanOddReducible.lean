import FourColorGeometry.Fan.FanColor
import Lean632.LemmaB4

/-! # The odd n − 2 fan is reducible, for every odd hub degree n = 2U + 7

LEAN-PROVEN with the port's C-reducibility rule (contract cc*, safety `NoLongLiftB₄`):
`creducibleLiftB4_fanOdd U` and `not_embed_fanOdd U` (no minimal counter-example contains it). -/

namespace FourColor

open Hypermap

theorem creducibleLiftB4_fanOdd (U : ℕ) :
    (cfmap (cfFanOdd U)).map.CReducibleLiftB₄ (cfring (cfFanOdd U)) (cfcontract (cfFanOdd U)) := by
  classical
  obtain ⟨cpc, hcpc⟩ := cfctr_fanOdd U
  have hcfg : ConfigProg (cfFanOdd U).prog := fanProg_isConfig _ (by omega)
  set cf := cfFanOdd U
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
    (Hypermap.sparse_cons.mp hsp).2, ?_, fanOdd_noLongLiftB4 U, fanOdd_coclosure U⟩
  rw [length_cfcontract]
  have h1 : (cfcontractMask cf).getD 1 false = true := mask_fanOdd (by simp [fanCC])
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask cf)[1]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

/-- **The odd n − 2 fan (hub degree 2U + 7, 2U + 5 consecutive fives) does not embed in a
minimal counter-example**, for every U. -/
theorem not_embed_fanOdd (U : ℕ) {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm}
    {h : (cfmap (cfFanOdd U)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfFanOdd U)).map Gm h
      {z | (cfmap (cfFanOdd U)).map.Kernel (cfring (cfFanOdd U)) z}) : False :=
  not_embed_reducible_liftB₄ (embeddable_fan (n := 2 * U + 7) (by omega) rfl) hmin hpre
    (creducibleLiftB4_fanOdd U)

end FourColor
