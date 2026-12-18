import FourColorGeometry.F7.F7NoLiftJ
import FourColorGeometry.F7.F7Reducible

/-! # F7(n), EVERY hub degree: reducible once the coclosure condition is supplied -/

namespace FourColor

open _root_.List Hypermap

theorem mask_f7J_zero (j : ℕ) : (cfcontractMask (cfF7J j)).getD 0 false = true := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  refine ⟨?_, by simp [cfF7J, f7CJ]⟩
  rw [cfF7J_prog, ctrmsize_f7]; omega

/-- **The uniform reducer (C for odd, JE for even hub degree) is a legal reducer for F7, every hub degree `j + 8`**, given the
ring-coloring (coclosure) condition. -/
theorem creducibleLiftB5_f7J (j : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfF7J j)).map.CcRingTrace (cfcontract (cfF7J j)) (cfring (cfF7J j)).reverse et →
      KempeCoclosure ((cfmap (cfF7J j)).map.RingTrace (cfring (cfF7J j)).reverse) et) :
    (cfmap (cfF7J j)).map.CReducibleLiftB₅ (cfring (cfF7J j)) (cfcontract (cfF7J j)) := by
  classical
  have hcfg : ConfigProg (cfF7J j).prog := f7Prog_isConfig _
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx, f7J_sparse j, ?_,
    f7J_noLongLiftB5 j, hco⟩
  rw [length_cfcontract]
  have h1 := mask_f7J_zero j
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask (cfF7J j))[0]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

/-- **F7 with hub degree `j + 8` does not embed in a minimal counter-example**, given the
coclosure condition for the reducer. -/
theorem not_embed_f7J_of_coclosure (j : ℕ)
    (hco : ∀ et : List Color,
      (cfmap (cfF7J j)).map.CcRingTrace (cfcontract (cfF7J j)) (cfring (cfF7J j)).reverse et →
      KempeCoclosure ((cfmap (cfF7J j)).map.RingTrace (cfring (cfF7J j)).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfF7J j)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfF7J j)).map Gm h
      {z | (cfmap (cfF7J j)).map.Kernel (cfring (cfF7J j)) z}) : False :=
  not_embed_reducible_liftB₅ (embeddable_f7 (j := j) rfl) hmin hpre
    (creducibleLiftB5_f7J j hco)

end FourColor

