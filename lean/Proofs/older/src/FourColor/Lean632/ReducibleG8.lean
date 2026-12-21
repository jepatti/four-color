import FourColor.LiteralDef
import FourColor.Lean632.CertG8
import FourColor.Lean632.LiftCheckB4

/-!
# G8 is reducible

`creducibleLiftA4_cfG8` is G8's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfG8 : ∃ cpc,
    cfctr cfG8.prog (List.replicate (cprsize cfG8.prog) false) (cfcontractMask cfG8) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfG8 : ConfigProg cfG8.prog :=
  ConfigProg.of_cfctr cfctr_cfG8.choose_spec

-- Adjacency rows of G8's faces (ring faces first).
literal_def rowsG8 : List (List Bool) := adjRows cfG8.prog

-- Near matrix of G8's faces.
literal_def nearG8 : List (List Bool) :=
  nearMatrix4 (cprsize cfG8.prog) (cprsize cfG8.prog + cpksize cfG8.prog) (adjRows cfG8.prog)

theorem liftCheckB4_cfG8 : liftCheckB4 cfG8 rowsG8 nearG8 = true := by
  unfold rowsG8 nearG8
  decide +kernel

theorem length_cfcontract_cfG8 : 1 ≤ (cfcontract cfG8).length := by
  rw [length_cfcontract]; decide

/-- **G8 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfG8 :
    (cfmap cfG8).map.CReducibleLiftB₄ (cfring cfG8) (cfcontract cfG8) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfG8 cfctr_cfG8.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfG8,
    noLongLiftB4_of_check configProg_cfG8 liftCheckB4_cfG8,
    Bulk.CfgG8.coclosure configProg_cfG8⟩

namespace Hypermap

/-- **G8 does not embed in a minimal counter-example.** -/
theorem not_embed_cfG8 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfG8).Dart → Dm}
    (hemb : (cfmap cfG8).map.Embeddable (cfring cfG8)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfG8).map Gm h {z | (cfmap cfG8).map.Kernel (cfring cfG8) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfG8

end Hypermap

end FourColor
