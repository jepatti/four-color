import FourColor.LiteralDef
import FourColor.Lean632.CertF13
import FourColor.Lean632.LiftCheckB4

/-!
# F13 is reducible

`creducibleLiftA4_cfF13` is F13's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfF13 : ∃ cpc,
    cfctr cfF13.prog (List.replicate (cprsize cfF13.prog) false) (cfcontractMask cfF13) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfF13 : ConfigProg cfF13.prog :=
  ConfigProg.of_cfctr cfctr_cfF13.choose_spec

-- Adjacency rows of F13's faces (ring faces first).
literal_def rowsF13 : List (List Bool) := adjRows cfF13.prog

-- Near matrix of F13's faces.
literal_def nearF13 : List (List Bool) :=
  nearMatrix4 (cprsize cfF13.prog) (cprsize cfF13.prog + cpksize cfF13.prog) (adjRows cfF13.prog)

theorem liftCheckB4_cfF13 : liftCheckB4 cfF13 rowsF13 nearF13 = true := by
  unfold rowsF13 nearF13
  decide +kernel

theorem length_cfcontract_cfF13 : 1 ≤ (cfcontract cfF13).length := by
  rw [length_cfcontract]; decide

/-- **F13 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfF13 :
    (cfmap cfF13).map.CReducibleLiftB₄ (cfring cfF13) (cfcontract cfF13) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfF13 cfctr_cfF13.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfF13,
    noLongLiftB4_of_check configProg_cfF13 liftCheckB4_cfF13,
    Bulk.CfgF13.coclosure configProg_cfF13⟩

namespace Hypermap

/-- **F13 does not embed in a minimal counter-example.** -/
theorem not_embed_cfF13 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfF13).Dart → Dm}
    (hemb : (cfmap cfF13).map.Embeddable (cfring cfF13)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfF13).map Gm h {z | (cfmap cfF13).map.Kernel (cfring cfF13) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfF13

end Hypermap

end FourColor
