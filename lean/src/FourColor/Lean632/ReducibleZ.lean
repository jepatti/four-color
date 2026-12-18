import FourColor.LiteralDef
import FourColor.Lean632.ZHyb
import FourColor.Lean632.LiftCheckA

/-!
# Z is reducible

`creducibleLiftA_cfZ` is Z's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftA` (Lemma A: ring faces near each other inside the
configuration stay apart in a minimal counter-example), decided by `liftCheckA`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfZ : ∃ cpc,
    cfctr cfZ.prog (List.replicate (cprsize cfZ.prog) false) (cfcontractMask cfZ) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfZ : ConfigProg cfZ.prog :=
  ConfigProg.of_cfctr cfctr_cfZ.choose_spec

-- Adjacency rows of Z's faces (ring faces first).
literal_def rowsZ : List (List Bool) := adjRows cfZ.prog

-- Near matrix of Z's faces.
literal_def nearZ : List (List Bool) :=
  nearMatrix (cprsize cfZ.prog) (cprsize cfZ.prog + cpksize cfZ.prog) (adjRows cfZ.prog)

theorem liftCheckA_cfZ : liftCheckA cfZ rowsZ nearZ = true := by
  unfold rowsZ nearZ
  decide +kernel

theorem length_cfcontract_cfZ : 1 ≤ (cfcontract cfZ).length := by
  rw [length_cfcontract]; decide

/-- **Z is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA_cfZ :
    (cfmap cfZ).map.CReducibleLiftA (cfring cfZ) (cfcontract cfZ) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfZ cfctr_cfZ.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfZ,
    noLongLiftA_of_check configProg_cfZ liftCheckA_cfZ,
    Bulk.ZHyb.coclosure configProg_cfZ⟩

namespace Hypermap

/-- **Z does not embed in a minimal counter-example.** -/
theorem not_embed_cfZ {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfZ).Dart → Dm}
    (hemb : (cfmap cfZ).map.Embeddable (cfring cfZ)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfZ).map Gm h {z | (cfmap cfZ).map.Kernel (cfring cfZ) z}) :
    False :=
  not_embed_reducible_liftA hemb hmin hpre creducibleLiftA_cfZ

end Hypermap

end FourColor
