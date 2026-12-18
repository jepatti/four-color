import FourColor.LiteralDef
import FourColor.Lean632.CertG14
import FourColor.Lean632.LiftCheckB4

/-!
# G14 is reducible

`creducibleLiftA4_cfG14` is G14's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB₄` (Lemma A to inner distance four, `NearFour`, and Lemma B: a five-dart
contract ring surrounds one face), decided by `liftCheckB4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfG14 : ∃ cpc,
    cfctr cfG14.prog (List.replicate (cprsize cfG14.prog) false) (cfcontractMask cfG14) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfG14 : ConfigProg cfG14.prog :=
  ConfigProg.of_cfctr cfctr_cfG14.choose_spec

-- Adjacency rows of G14's faces (ring faces first).
literal_def rowsG14 : List (List Bool) := adjRows cfG14.prog

-- Near matrix of G14's faces.
literal_def nearG14 : List (List Bool) :=
  nearMatrix4 (cprsize cfG14.prog) (cprsize cfG14.prog + cpksize cfG14.prog) (adjRows cfG14.prog)

theorem liftCheckB4_cfG14 : liftCheckB4 cfG14 rowsG14 nearG14 = true := by
  unfold rowsG14 nearG14
  decide +kernel

theorem length_cfcontract_cfG14 : 1 ≤ (cfcontract cfG14).length := by
  rw [length_cfcontract]; decide

/-- **G14 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfG14 :
    (cfmap cfG14).map.CReducibleLiftB₄ (cfring cfG14) (cfcontract cfG14) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfG14 cfctr_cfG14.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfG14,
    noLongLiftB4_of_check configProg_cfG14 liftCheckB4_cfG14,
    Bulk.CfgG14.coclosure configProg_cfG14⟩

namespace Hypermap

/-- **G14 does not embed in a minimal counter-example.** -/
theorem not_embed_cfG14 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfG14).Dart → Dm}
    (hemb : (cfmap cfG14).map.Embeddable (cfring cfG14)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfG14).map Gm h {z | (cfmap cfG14).map.Kernel (cfring cfG14) z}) :
    False :=
  not_embed_reducible_liftB₄ hemb hmin hpre creducibleLiftA4_cfG14

end Hypermap

end FourColor
