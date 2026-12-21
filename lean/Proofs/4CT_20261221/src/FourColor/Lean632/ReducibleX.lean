import FourColor.Lean632.CertX
import FourColor.Lean632.LiftCheck

/-!
# X is reducible

`creducibleLift_cfX` is X's C-reducibility with its six-edge contract, and
`not_embed_cfX` is the form the rest of the proof consumes: X's kernel cannot
be embedded in a minimal counter-example (the statement the port's
`not_embed_reducible` gives for each of the 633).
-/

namespace FourColor

/-- The contract program of X exists (so X's program is a configuration
program and its contract is sparse). -/
theorem cfctr_cfX : ∃ cpc,
    cfctr cfX.prog (List.replicate (cprsize cfX.prog) false) (cfcontractMask cfX) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfX : ConfigProg cfX.prog :=
  ConfigProg.of_cfctr cfctr_cfX.choose_spec

theorem liftCheck_cfX : liftCheck cfX = true := by decide +kernel

theorem length_cfcontract_cfX : (cfcontract cfX).length = 6 := by
  rw [length_cfcontract]; decide

/-- **X is C-reducible**, with its six-edge contract. -/
theorem creducibleLift_cfX :
    (cfmap cfX).map.CReducibleLift (cfring cfX) (cfcontract cfX) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfX cfctr_cfX.choose_spec
  exact ⟨hoff, hsp, by rw [length_cfcontract_cfX]; omega,
    noLongLift_of_check configProg_cfX liftCheck_cfX,
    Bulk.CfgX.coclosure configProg_cfX⟩

namespace Hypermap

/-- **X does not embed in a minimal counter-example.** -/
theorem not_embed_cfX {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfX).Dart → Dm}
    (hemb : (cfmap cfX).map.Embeddable (cfring cfX)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfX).map Gm h {z | (cfmap cfX).map.Kernel (cfring cfX) z}) :
    False :=
  not_embed_reducible_lift hemb hmin hpre creducibleLift_cfX

end Hypermap

end FourColor

#print axioms FourColor.Hypermap.not_embed_cfX
