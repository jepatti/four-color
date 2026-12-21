import FourColor.LiteralDef
import FourColor.Lean632.CertG10
import FourColor.Lean632.LiftCheckB4

/-!
# G10 is reducible

`creducibleLiftA4_cfG10` is G10's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfG10 : ∃ cpc,
    cfctr cfG10.prog (List.replicate (cprsize cfG10.prog) false) (cfcontractMask cfG10) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfG10 : ConfigProg cfG10.prog :=
  ConfigProg.of_cfctr cfctr_cfG10.choose_spec

-- Adjacency rows of G10's faces (ring faces first).
literal_def rowsG10 : List (List Bool) := adjRows cfG10.prog

-- Near matrix of G10's faces.
literal_def nearG10 : List (List Bool) :=
  nearMatrix4 (cprsize cfG10.prog) (cprsize cfG10.prog + cpksize cfG10.prog) (adjRows cfG10.prog)

theorem liftCheckB4_cfG10 : liftCheckB4 cfG10 rowsG10 nearG10 = true := by
  unfold rowsG10 nearG10
  decide +kernel

theorem length_cfcontract_cfG10 : 1 ≤ (cfcontract cfG10).length := by
  rw [length_cfcontract]; decide

/-- **G10 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfG10 :
    (cfmap cfG10).map.CReducibleLiftB₄ (cfring cfG10) (cfcontract cfG10) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfG10 cfctr_cfG10.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfG10,
    noLongLiftB4_of_check configProg_cfG10 liftCheckB4_cfG10,
    Bulk.CfgG10.coclosure configProg_cfG10⟩

namespace Hypermap

/-- **G10 does not embed in a minimal counter-example.** -/
theorem not_embed_cfG10 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfG10).Dart → Dm}
    (hemb : (cfmap cfG10).map.Embeddable (cfring cfG10)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfG10).map Gm h {z | (cfmap cfG10).map.Kernel (cfring cfG10) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfG10

end Hypermap

end FourColor
