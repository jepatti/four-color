import FourColor.LiteralDef
import FourColor.Lean632.CertG12
import FourColor.Lean632.LiftCheckB4

/-!
# G12 is reducible

`creducibleLiftA4_cfG12` is G12's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfG12 : ∃ cpc,
    cfctr cfG12.prog (List.replicate (cprsize cfG12.prog) false) (cfcontractMask cfG12) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfG12 : ConfigProg cfG12.prog :=
  ConfigProg.of_cfctr cfctr_cfG12.choose_spec

-- Adjacency rows of G12's faces (ring faces first).
literal_def rowsG12 : List (List Bool) := adjRows cfG12.prog

-- Near matrix of G12's faces.
literal_def nearG12 : List (List Bool) :=
  nearMatrix4 (cprsize cfG12.prog) (cprsize cfG12.prog + cpksize cfG12.prog) (adjRows cfG12.prog)

theorem liftCheckB4_cfG12 : liftCheckB4 cfG12 rowsG12 nearG12 = true := by
  unfold rowsG12 nearG12
  decide +kernel

theorem length_cfcontract_cfG12 : 1 ≤ (cfcontract cfG12).length := by
  rw [length_cfcontract]; decide

/-- **G12 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfG12 :
    (cfmap cfG12).map.CReducibleLiftB₄ (cfring cfG12) (cfcontract cfG12) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfG12 cfctr_cfG12.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfG12,
    noLongLiftB4_of_check configProg_cfG12 liftCheckB4_cfG12,
    Bulk.CfgG12.coclosure configProg_cfG12⟩

namespace Hypermap

/-- **G12 does not embed in a minimal counter-example.** -/
theorem not_embed_cfG12 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfG12).Dart → Dm}
    (hemb : (cfmap cfG12).map.Embeddable (cfring cfG12)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfG12).map Gm h {z | (cfmap cfG12).map.Kernel (cfring cfG12) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfG12

end Hypermap

end FourColor
