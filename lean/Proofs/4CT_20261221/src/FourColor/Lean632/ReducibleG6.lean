import FourColor.LiteralDef
import FourColor.Lean632.CertG6
import FourColor.Lean632.LiftCheckB4

/-!
# G6 is reducible

`creducibleLiftA4_cfG6` is G6's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfG6 : ∃ cpc,
    cfctr cfG6.prog (List.replicate (cprsize cfG6.prog) false) (cfcontractMask cfG6) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfG6 : ConfigProg cfG6.prog :=
  ConfigProg.of_cfctr cfctr_cfG6.choose_spec

-- Adjacency rows of G6's faces (ring faces first).
literal_def rowsG6 : List (List Bool) := adjRows cfG6.prog

-- Near matrix of G6's faces.
literal_def nearG6 : List (List Bool) :=
  nearMatrix4 (cprsize cfG6.prog) (cprsize cfG6.prog + cpksize cfG6.prog) (adjRows cfG6.prog)

theorem liftCheckB4_cfG6 : liftCheckB4 cfG6 rowsG6 nearG6 = true := by
  unfold rowsG6 nearG6
  decide +kernel

theorem length_cfcontract_cfG6 : 1 ≤ (cfcontract cfG6).length := by
  rw [length_cfcontract]; decide

/-- **G6 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfG6 :
    (cfmap cfG6).map.CReducibleLiftB₄ (cfring cfG6) (cfcontract cfG6) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfG6 cfctr_cfG6.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfG6,
    noLongLiftB4_of_check configProg_cfG6 liftCheckB4_cfG6,
    Bulk.CfgG6.coclosure configProg_cfG6⟩

namespace Hypermap

/-- **G6 does not embed in a minimal counter-example.** -/
theorem not_embed_cfG6 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfG6).Dart → Dm}
    (hemb : (cfmap cfG6).map.Embeddable (cfring cfG6)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfG6).map Gm h {z | (cfmap cfG6).map.Kernel (cfring cfG6) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfG6

end Hypermap

end FourColor
