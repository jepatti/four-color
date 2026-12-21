import FourColor.LiteralDef
import FourColor.Lean632.CertE10
import FourColor.Lean632.LiftCheckB4

/-!
# E10 is reducible

`creducibleLiftA4_cfE10` is E10's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfE10 : ∃ cpc,
    cfctr cfE10.prog (List.replicate (cprsize cfE10.prog) false) (cfcontractMask cfE10) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfE10 : ConfigProg cfE10.prog :=
  ConfigProg.of_cfctr cfctr_cfE10.choose_spec

-- Adjacency rows of E10's faces (ring faces first).
literal_def rowsE10 : List (List Bool) := adjRows cfE10.prog

-- Near matrix of E10's faces.
literal_def nearE10 : List (List Bool) :=
  nearMatrix4 (cprsize cfE10.prog) (cprsize cfE10.prog + cpksize cfE10.prog) (adjRows cfE10.prog)

theorem liftCheckB4_cfE10 : liftCheckB4 cfE10 rowsE10 nearE10 = true := by
  unfold rowsE10 nearE10
  decide +kernel

theorem length_cfcontract_cfE10 : 1 ≤ (cfcontract cfE10).length := by
  rw [length_cfcontract]; decide

/-- **E10 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfE10 :
    (cfmap cfE10).map.CReducibleLiftB₄ (cfring cfE10) (cfcontract cfE10) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfE10 cfctr_cfE10.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfE10,
    noLongLiftB4_of_check configProg_cfE10 liftCheckB4_cfE10,
    Bulk.CfgE10.coclosure configProg_cfE10⟩

namespace Hypermap

/-- **E10 does not embed in a minimal counter-example.** -/
theorem not_embed_cfE10 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfE10).Dart → Dm}
    (hemb : (cfmap cfE10).map.Embeddable (cfring cfE10)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfE10).map Gm h {z | (cfmap cfE10).map.Kernel (cfring cfE10) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfE10

end Hypermap

end FourColor
