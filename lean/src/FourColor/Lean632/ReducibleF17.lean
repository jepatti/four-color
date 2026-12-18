import FourColor.LiteralDef
import FourColor.Lean632.CertF17
import FourColor.Lean632.LiftCheckB4

/-!
# F17 is reducible

`creducibleLiftA4_cfF17` is F17's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfF17 : ∃ cpc,
    cfctr cfF17.prog (List.replicate (cprsize cfF17.prog) false) (cfcontractMask cfF17) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfF17 : ConfigProg cfF17.prog :=
  ConfigProg.of_cfctr cfctr_cfF17.choose_spec

-- Adjacency rows of F17's faces (ring faces first).
literal_def rowsF17 : List (List Bool) := adjRows cfF17.prog

-- Near matrix of F17's faces.
literal_def nearF17 : List (List Bool) :=
  nearMatrix4 (cprsize cfF17.prog) (cprsize cfF17.prog + cpksize cfF17.prog) (adjRows cfF17.prog)

theorem liftCheckB4_cfF17 : liftCheckB4 cfF17 rowsF17 nearF17 = true := by
  unfold rowsF17 nearF17
  decide +kernel

theorem length_cfcontract_cfF17 : 1 ≤ (cfcontract cfF17).length := by
  rw [length_cfcontract]; decide

/-- **F17 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfF17 :
    (cfmap cfF17).map.CReducibleLiftB₄ (cfring cfF17) (cfcontract cfF17) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfF17 cfctr_cfF17.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfF17,
    noLongLiftB4_of_check configProg_cfF17 liftCheckB4_cfF17,
    Bulk.CfgF17.coclosure configProg_cfF17⟩

namespace Hypermap

/-- **F17 does not embed in a minimal counter-example.** -/
theorem not_embed_cfF17 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfF17).Dart → Dm}
    (hemb : (cfmap cfF17).map.Embeddable (cfring cfF17)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfF17).map Gm h {z | (cfmap cfF17).map.Kernel (cfring cfF17) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfF17

end Hypermap

end FourColor
