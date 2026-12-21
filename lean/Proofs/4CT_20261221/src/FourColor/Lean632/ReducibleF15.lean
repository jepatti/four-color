import FourColor.LiteralDef
import FourColor.Lean632.CertF15
import FourColor.Lean632.LiftCheckB4

/-!
# F15 is reducible

`creducibleLiftA4_cfF15` is F15's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfF15 : ∃ cpc,
    cfctr cfF15.prog (List.replicate (cprsize cfF15.prog) false) (cfcontractMask cfF15) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfF15 : ConfigProg cfF15.prog :=
  ConfigProg.of_cfctr cfctr_cfF15.choose_spec

-- Adjacency rows of F15's faces (ring faces first).
literal_def rowsF15 : List (List Bool) := adjRows cfF15.prog

-- Near matrix of F15's faces.
literal_def nearF15 : List (List Bool) :=
  nearMatrix4 (cprsize cfF15.prog) (cprsize cfF15.prog + cpksize cfF15.prog) (adjRows cfF15.prog)

theorem liftCheckB4_cfF15 : liftCheckB4 cfF15 rowsF15 nearF15 = true := by
  unfold rowsF15 nearF15
  decide +kernel

theorem length_cfcontract_cfF15 : 1 ≤ (cfcontract cfF15).length := by
  rw [length_cfcontract]; decide

/-- **F15 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfF15 :
    (cfmap cfF15).map.CReducibleLiftB₄ (cfring cfF15) (cfcontract cfF15) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfF15 cfctr_cfF15.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfF15,
    noLongLiftB4_of_check configProg_cfF15 liftCheckB4_cfF15,
    Bulk.CfgF15.coclosure configProg_cfF15⟩

namespace Hypermap

/-- **F15 does not embed in a minimal counter-example.** -/
theorem not_embed_cfF15 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfF15).Dart → Dm}
    (hemb : (cfmap cfF15).map.Embeddable (cfring cfF15)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfF15).map Gm h {z | (cfmap cfF15).map.Kernel (cfring cfF15) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfF15

end Hypermap

end FourColor
