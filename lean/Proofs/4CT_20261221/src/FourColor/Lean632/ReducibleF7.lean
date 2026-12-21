import FourColor.LiteralDef
import FourColor.Lean632.CertF7
import FourColor.Lean632.LiftCheckB4

/-!
# F7 is reducible

`creducibleLiftA4_cfF7` is F7's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfF7 : ∃ cpc,
    cfctr cfF7.prog (List.replicate (cprsize cfF7.prog) false) (cfcontractMask cfF7) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfF7 : ConfigProg cfF7.prog :=
  ConfigProg.of_cfctr cfctr_cfF7.choose_spec

-- Adjacency rows of F7's faces (ring faces first).
literal_def rowsF7 : List (List Bool) := adjRows cfF7.prog

-- Near matrix of F7's faces.
literal_def nearF7 : List (List Bool) :=
  nearMatrix4 (cprsize cfF7.prog) (cprsize cfF7.prog + cpksize cfF7.prog) (adjRows cfF7.prog)

theorem liftCheckB4_cfF7 : liftCheckB4 cfF7 rowsF7 nearF7 = true := by
  unfold rowsF7 nearF7
  decide +kernel

theorem length_cfcontract_cfF7 : 1 ≤ (cfcontract cfF7).length := by
  rw [length_cfcontract]; decide

/-- **F7 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfF7 :
    (cfmap cfF7).map.CReducibleLiftB₄ (cfring cfF7) (cfcontract cfF7) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfF7 cfctr_cfF7.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfF7,
    noLongLiftB4_of_check configProg_cfF7 liftCheckB4_cfF7,
    Bulk.CfgF7.coclosure configProg_cfF7⟩

namespace Hypermap

/-- **F7 does not embed in a minimal counter-example.** -/
theorem not_embed_cfF7 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfF7).Dart → Dm}
    (hemb : (cfmap cfF7).map.Embeddable (cfring cfF7)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfF7).map Gm h {z | (cfmap cfF7).map.Kernel (cfring cfF7) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfF7

end Hypermap

end FourColor
