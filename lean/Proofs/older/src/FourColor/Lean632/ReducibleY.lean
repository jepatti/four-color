import FourColor.LiteralDef
import FourColor.Lean632.YHyb
import FourColor.Lean632.LiftCheckA

/-!
# Y is reducible

`creducibleLiftA_cfY` is Y's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftA` (Lemma A: ring faces near each other inside the
configuration stay apart in a minimal counter-example), decided by `liftCheckA`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfY : ∃ cpc,
    cfctr cfY.prog (List.replicate (cprsize cfY.prog) false) (cfcontractMask cfY) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfY : ConfigProg cfY.prog :=
  ConfigProg.of_cfctr cfctr_cfY.choose_spec

-- Adjacency rows of Y's faces (ring faces first).
literal_def rowsY : List (List Bool) := adjRows cfY.prog

-- Near matrix of Y's faces.
literal_def nearY : List (List Bool) :=
  nearMatrix (cprsize cfY.prog) (cprsize cfY.prog + cpksize cfY.prog) (adjRows cfY.prog)

theorem liftCheckA_cfY : liftCheckA cfY rowsY nearY = true := by
  unfold rowsY nearY
  decide +kernel

theorem length_cfcontract_cfY : 1 ≤ (cfcontract cfY).length := by
  rw [length_cfcontract]; decide

/-- **Y is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA_cfY :
    (cfmap cfY).map.CReducibleLiftA (cfring cfY) (cfcontract cfY) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfY cfctr_cfY.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfY,
    noLongLiftA_of_check configProg_cfY liftCheckA_cfY,
    Bulk.YHyb.coclosure configProg_cfY⟩

namespace Hypermap

/-- **Y does not embed in a minimal counter-example.** -/
theorem not_embed_cfY {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfY).Dart → Dm}
    (hemb : (cfmap cfY).map.Embeddable (cfring cfY)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfY).map Gm h {z | (cfmap cfY).map.Kernel (cfring cfY) z}) :
    False :=
  not_embed_reducible_liftA hemb hmin hpre creducibleLiftA_cfY

end Hypermap

end FourColor
