import FourColor.LiteralDef
import FourColor.Lean632.CertF11
import FourColor.Lean632.LiftCheckB4

/-!
# F11 is reducible

`creducibleLiftA4_cfF11` is F11's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfF11 : ∃ cpc,
    cfctr cfF11.prog (List.replicate (cprsize cfF11.prog) false) (cfcontractMask cfF11) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfF11 : ConfigProg cfF11.prog :=
  ConfigProg.of_cfctr cfctr_cfF11.choose_spec

-- Adjacency rows of F11's faces (ring faces first).
literal_def rowsF11 : List (List Bool) := adjRows cfF11.prog

-- Near matrix of F11's faces.
literal_def nearF11 : List (List Bool) :=
  nearMatrix4 (cprsize cfF11.prog) (cprsize cfF11.prog + cpksize cfF11.prog) (adjRows cfF11.prog)

theorem liftCheckB4_cfF11 : liftCheckB4 cfF11 rowsF11 nearF11 = true := by
  unfold rowsF11 nearF11
  decide +kernel

theorem length_cfcontract_cfF11 : 1 ≤ (cfcontract cfF11).length := by
  rw [length_cfcontract]; decide

/-- **F11 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfF11 :
    (cfmap cfF11).map.CReducibleLiftB₄ (cfring cfF11) (cfcontract cfF11) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfF11 cfctr_cfF11.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfF11,
    noLongLiftB4_of_check configProg_cfF11 liftCheckB4_cfF11,
    Bulk.CfgF11.coclosure configProg_cfF11⟩

namespace Hypermap

/-- **F11 does not embed in a minimal counter-example.** -/
theorem not_embed_cfF11 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfF11).Dart → Dm}
    (hemb : (cfmap cfF11).map.Embeddable (cfring cfF11)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfF11).map Gm h {z | (cfmap cfF11).map.Kernel (cfring cfF11) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfF11

end Hypermap

end FourColor
