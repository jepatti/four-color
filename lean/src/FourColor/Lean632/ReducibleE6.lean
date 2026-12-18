import FourColor.LiteralDef
import FourColor.Lean632.CertE6
import FourColor.Lean632.LiftCheckB4

/-!
# E6 is reducible

`creducibleLiftA4_cfE6` is E6's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfE6 : ∃ cpc,
    cfctr cfE6.prog (List.replicate (cprsize cfE6.prog) false) (cfcontractMask cfE6) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfE6 : ConfigProg cfE6.prog :=
  ConfigProg.of_cfctr cfctr_cfE6.choose_spec

-- Adjacency rows of E6's faces (ring faces first).
literal_def rowsE6 : List (List Bool) := adjRows cfE6.prog

-- Near matrix of E6's faces.
literal_def nearE6 : List (List Bool) :=
  nearMatrix4 (cprsize cfE6.prog) (cprsize cfE6.prog + cpksize cfE6.prog) (adjRows cfE6.prog)

theorem liftCheckB4_cfE6 : liftCheckB4 cfE6 rowsE6 nearE6 = true := by
  unfold rowsE6 nearE6
  decide +kernel

theorem length_cfcontract_cfE6 : 1 ≤ (cfcontract cfE6).length := by
  rw [length_cfcontract]; decide

/-- **E6 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfE6 :
    (cfmap cfE6).map.CReducibleLiftB₄ (cfring cfE6) (cfcontract cfE6) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfE6 cfctr_cfE6.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfE6,
    noLongLiftB4_of_check configProg_cfE6 liftCheckB4_cfE6,
    Bulk.CfgE6.coclosure configProg_cfE6⟩

namespace Hypermap

/-- **E6 does not embed in a minimal counter-example.** -/
theorem not_embed_cfE6 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfE6).Dart → Dm}
    (hemb : (cfmap cfE6).map.Embeddable (cfring cfE6)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfE6).map Gm h {z | (cfmap cfE6).map.Kernel (cfring cfE6) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfE6

end Hypermap

end FourColor
