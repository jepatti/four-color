import FourColor.LiteralDef
import FourColor.Lean632.P475Hyb
import FourColor.Lean632.LiftCheckA

/-!
# P475 is reducible

`creducibleLiftA_cfP475` is P475's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftA` (Lemma A: ring faces near each other inside the
configuration stay apart in a minimal counter-example), decided by `liftCheckA`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfP475 : ∃ cpc,
    cfctr cfP475.prog (List.replicate (cprsize cfP475.prog) false) (cfcontractMask cfP475) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfP475 : ConfigProg cfP475.prog :=
  ConfigProg.of_cfctr cfctr_cfP475.choose_spec

-- Adjacency rows of P475's faces (ring faces first).
literal_def rowsP475 : List (List Bool) := adjRows cfP475.prog

-- Near matrix of P475's faces.
literal_def nearP475 : List (List Bool) :=
  nearMatrix (cprsize cfP475.prog) (cprsize cfP475.prog + cpksize cfP475.prog) (adjRows cfP475.prog)

theorem liftCheckA_cfP475 : liftCheckA cfP475 rowsP475 nearP475 = true := by
  unfold rowsP475 nearP475
  decide +kernel

theorem length_cfcontract_cfP475 : 1 ≤ (cfcontract cfP475).length := by
  rw [length_cfcontract]; decide

/-- **P475 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA_cfP475 :
    (cfmap cfP475).map.CReducibleLiftA (cfring cfP475) (cfcontract cfP475) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfP475 cfctr_cfP475.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfP475,
    noLongLiftA_of_check configProg_cfP475 liftCheckA_cfP475,
    Bulk.P475Hyb.coclosure configProg_cfP475⟩

namespace Hypermap

/-- **P475 does not embed in a minimal counter-example.** -/
theorem not_embed_cfP475 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfP475).Dart → Dm}
    (hemb : (cfmap cfP475).map.Embeddable (cfring cfP475)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfP475).map Gm h {z | (cfmap cfP475).map.Kernel (cfring cfP475) z}) :
    False :=
  not_embed_reducible_liftA hemb hmin hpre creducibleLiftA_cfP475

end Hypermap

end FourColor
