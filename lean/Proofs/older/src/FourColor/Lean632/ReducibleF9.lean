import FourColor.LiteralDef
import FourColor.Lean632.CertF9
import FourColor.Lean632.LiftCheckB4

/-!
# F9 is reducible

`creducibleLiftA4_cfF9` is F9's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfF9 : ∃ cpc,
    cfctr cfF9.prog (List.replicate (cprsize cfF9.prog) false) (cfcontractMask cfF9) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfF9 : ConfigProg cfF9.prog :=
  ConfigProg.of_cfctr cfctr_cfF9.choose_spec

-- Adjacency rows of F9's faces (ring faces first).
literal_def rowsF9 : List (List Bool) := adjRows cfF9.prog

-- Near matrix of F9's faces.
literal_def nearF9 : List (List Bool) :=
  nearMatrix4 (cprsize cfF9.prog) (cprsize cfF9.prog + cpksize cfF9.prog) (adjRows cfF9.prog)

theorem liftCheckB4_cfF9 : liftCheckB4 cfF9 rowsF9 nearF9 = true := by
  unfold rowsF9 nearF9
  decide +kernel

theorem length_cfcontract_cfF9 : 1 ≤ (cfcontract cfF9).length := by
  rw [length_cfcontract]; decide

/-- **F9 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfF9 :
    (cfmap cfF9).map.CReducibleLiftB₄ (cfring cfF9) (cfcontract cfF9) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfF9 cfctr_cfF9.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfF9,
    noLongLiftB4_of_check configProg_cfF9 liftCheckB4_cfF9,
    Bulk.CfgF9.coclosure configProg_cfF9⟩

namespace Hypermap

/-- **F9 does not embed in a minimal counter-example.** -/
theorem not_embed_cfF9 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfF9).Dart → Dm}
    (hemb : (cfmap cfF9).map.Embeddable (cfring cfF9)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfF9).map Gm h {z | (cfmap cfF9).map.Kernel (cfring cfF9) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfF9

end Hypermap

end FourColor
