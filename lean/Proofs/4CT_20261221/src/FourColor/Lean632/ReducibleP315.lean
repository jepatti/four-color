import FourColor.LiteralDef
import FourColor.Lean632.CertP315
import FourColor.Lean632.LiftCheckA

/-!
# P315 is reducible

`creducibleLiftA_cfP315` is P315's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftA` (Lemma A: ring faces near each other inside the
configuration stay apart in a minimal counter-example), decided by `liftCheckA`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfP315 : ∃ cpc,
    cfctr cfP315.prog (List.replicate (cprsize cfP315.prog) false) (cfcontractMask cfP315) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfP315 : ConfigProg cfP315.prog :=
  ConfigProg.of_cfctr cfctr_cfP315.choose_spec

-- Adjacency rows of P315's faces (ring faces first).
literal_def rowsP315 : List (List Bool) := adjRows cfP315.prog

-- Near matrix of P315's faces.
literal_def nearP315 : List (List Bool) :=
  nearMatrix (cprsize cfP315.prog) (cprsize cfP315.prog + cpksize cfP315.prog) (adjRows cfP315.prog)

theorem liftCheckA_cfP315 : liftCheckA cfP315 rowsP315 nearP315 = true := by
  unfold rowsP315 nearP315
  decide +kernel

theorem length_cfcontract_cfP315 : 1 ≤ (cfcontract cfP315).length := by
  rw [length_cfcontract]; decide

/-- **P315 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA_cfP315 :
    (cfmap cfP315).map.CReducibleLiftA (cfring cfP315) (cfcontract cfP315) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfP315 cfctr_cfP315.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfP315,
    noLongLiftA_of_check configProg_cfP315 liftCheckA_cfP315,
    Bulk.CfgP315.coclosure configProg_cfP315⟩

namespace Hypermap

/-- **P315 does not embed in a minimal counter-example.** -/
theorem not_embed_cfP315 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfP315).Dart → Dm}
    (hemb : (cfmap cfP315).map.Embeddable (cfring cfP315)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfP315).map Gm h {z | (cfmap cfP315).map.Kernel (cfring cfP315) z}) :
    False :=
  not_embed_reducible_liftA hemb hmin hpre creducibleLiftA_cfP315

end Hypermap

end FourColor
