import FourColor.LiteralDef
import FourColor.Lean632.CertP243
import FourColor.Lean632.LiftCheckA

/-!
# P243 is reducible

`creducibleLiftA_cfP243` is P243's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftA` (Lemma A: ring faces near each other inside the
configuration stay apart in a minimal counter-example), decided by `liftCheckA`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfP243 : ∃ cpc,
    cfctr cfP243.prog (List.replicate (cprsize cfP243.prog) false) (cfcontractMask cfP243) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfP243 : ConfigProg cfP243.prog :=
  ConfigProg.of_cfctr cfctr_cfP243.choose_spec

-- Adjacency rows of P243's faces (ring faces first).
literal_def rowsP243 : List (List Bool) := adjRows cfP243.prog

-- Near matrix of P243's faces.
literal_def nearP243 : List (List Bool) :=
  nearMatrix (cprsize cfP243.prog) (cprsize cfP243.prog + cpksize cfP243.prog) (adjRows cfP243.prog)

theorem liftCheckA_cfP243 : liftCheckA cfP243 rowsP243 nearP243 = true := by
  unfold rowsP243 nearP243
  decide +kernel

theorem length_cfcontract_cfP243 : 1 ≤ (cfcontract cfP243).length := by
  rw [length_cfcontract]; decide

/-- **P243 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA_cfP243 :
    (cfmap cfP243).map.CReducibleLiftA (cfring cfP243) (cfcontract cfP243) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfP243 cfctr_cfP243.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfP243,
    noLongLiftA_of_check configProg_cfP243 liftCheckA_cfP243,
    Bulk.CfgP243.coclosure configProg_cfP243⟩

namespace Hypermap

/-- **P243 does not embed in a minimal counter-example.** -/
theorem not_embed_cfP243 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfP243).Dart → Dm}
    (hemb : (cfmap cfP243).map.Embeddable (cfring cfP243)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfP243).map Gm h {z | (cfmap cfP243).map.Kernel (cfring cfP243) z}) :
    False :=
  not_embed_reducible_liftA hemb hmin hpre creducibleLiftA_cfP243

end Hypermap

end FourColor
