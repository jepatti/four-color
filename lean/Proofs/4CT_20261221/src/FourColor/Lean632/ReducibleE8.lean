import FourColor.LiteralDef
import FourColor.Lean632.CertE8
import FourColor.Lean632.LiftCheckB4

/-!
# E8 is reducible

`creducibleLiftA4_cfE8` is E8's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfE8 : ∃ cpc,
    cfctr cfE8.prog (List.replicate (cprsize cfE8.prog) false) (cfcontractMask cfE8) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfE8 : ConfigProg cfE8.prog :=
  ConfigProg.of_cfctr cfctr_cfE8.choose_spec

-- Adjacency rows of E8's faces (ring faces first).
literal_def rowsE8 : List (List Bool) := adjRows cfE8.prog

-- Near matrix of E8's faces.
literal_def nearE8 : List (List Bool) :=
  nearMatrix4 (cprsize cfE8.prog) (cprsize cfE8.prog + cpksize cfE8.prog) (adjRows cfE8.prog)

theorem liftCheckB4_cfE8 : liftCheckB4 cfE8 rowsE8 nearE8 = true := by
  unfold rowsE8 nearE8
  decide +kernel

theorem length_cfcontract_cfE8 : 1 ≤ (cfcontract cfE8).length := by
  rw [length_cfcontract]; decide

/-- **E8 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfE8 :
    (cfmap cfE8).map.CReducibleLiftB₄ (cfring cfE8) (cfcontract cfE8) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfE8 cfctr_cfE8.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfE8,
    noLongLiftB4_of_check configProg_cfE8 liftCheckB4_cfE8,
    Bulk.CfgE8.coclosure configProg_cfE8⟩

namespace Hypermap

/-- **E8 does not embed in a minimal counter-example.** -/
theorem not_embed_cfE8 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfE8).Dart → Dm}
    (hemb : (cfmap cfE8).map.Embeddable (cfring cfE8)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfE8).map Gm h {z | (cfmap cfE8).map.Kernel (cfring cfE8) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfE8

end Hypermap

end FourColor
