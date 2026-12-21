import FourColor.LiteralDef
import FourColor.Lean632.P164Hyb
import FourColor.Lean632.LiftCheckA4

/-!
# P164 is reducible

`creducibleLiftA4_cfP164` is P164's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftA4` (Lemma A: ring faces near each other inside the
configuration stay apart in a minimal counter-example (to inner distance four, `NearFour`)), decided by `liftCheckA4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfP164 : ∃ cpc,
    cfctr cfP164.prog (List.replicate (cprsize cfP164.prog) false) (cfcontractMask cfP164) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfP164 : ConfigProg cfP164.prog :=
  ConfigProg.of_cfctr cfctr_cfP164.choose_spec

-- Adjacency rows of P164's faces (ring faces first).
literal_def rowsP164 : List (List Bool) := adjRows cfP164.prog

-- Near matrix of P164's faces.
literal_def nearP164 : List (List Bool) :=
  nearMatrix4 (cprsize cfP164.prog) (cprsize cfP164.prog + cpksize cfP164.prog) (adjRows cfP164.prog)

theorem liftCheckA4_cfP164 : liftCheckA4 cfP164 rowsP164 nearP164 = true := by
  unfold rowsP164 nearP164
  decide +kernel

theorem length_cfcontract_cfP164 : 1 ≤ (cfcontract cfP164).length := by
  rw [length_cfcontract]; decide

/-- **P164 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfP164 :
    (cfmap cfP164).map.CReducibleLiftA4 (cfring cfP164) (cfcontract cfP164) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfP164 cfctr_cfP164.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfP164,
    noLongLiftA4_of_check configProg_cfP164 liftCheckA4_cfP164,
    Bulk.P164Hyb.coclosure configProg_cfP164⟩

namespace Hypermap

/-- **P164 does not embed in a minimal counter-example.** -/
theorem not_embed_cfP164 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfP164).Dart → Dm}
    (hemb : (cfmap cfP164).map.Embeddable (cfring cfP164)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfP164).map Gm h {z | (cfmap cfP164).map.Kernel (cfring cfP164) z}) :
    False :=
  not_embed_reducible_liftA4 hemb hmin hpre creducibleLiftA4_cfP164

end Hypermap

end FourColor
