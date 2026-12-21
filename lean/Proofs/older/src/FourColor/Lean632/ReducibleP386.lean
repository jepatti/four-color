import FourColor.LiteralDef
import FourColor.Lean632.P386Hyb
import FourColor.Lean632.LiftCheckA4

/-!
# P386 is reducible

`creducibleLiftA4_cfP386` is P386's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftA4` (Lemma A: ring faces near each other inside the
configuration stay apart in a minimal counter-example (to inner distance four, `NearFour`)), decided by `liftCheckA4`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfP386 : ∃ cpc,
    cfctr cfP386.prog (List.replicate (cprsize cfP386.prog) false) (cfcontractMask cfP386) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfP386 : ConfigProg cfP386.prog :=
  ConfigProg.of_cfctr cfctr_cfP386.choose_spec

-- Adjacency rows of P386's faces (ring faces first).
literal_def rowsP386 : List (List Bool) := adjRows cfP386.prog

-- Near matrix of P386's faces.
literal_def nearP386 : List (List Bool) :=
  nearMatrix4 (cprsize cfP386.prog) (cprsize cfP386.prog + cpksize cfP386.prog) (adjRows cfP386.prog)

theorem liftCheckA4_cfP386 : liftCheckA4 cfP386 rowsP386 nearP386 = true := by
  unfold rowsP386 nearP386
  decide +kernel

theorem length_cfcontract_cfP386 : 1 ≤ (cfcontract cfP386).length := by
  rw [length_cfcontract]; decide

/-- **P386 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA4_cfP386 :
    (cfmap cfP386).map.CReducibleLiftA4 (cfring cfP386) (cfcontract cfP386) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfP386 cfctr_cfP386.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfP386,
    noLongLiftA4_of_check configProg_cfP386 liftCheckA4_cfP386,
    Bulk.P386Hyb.coclosure configProg_cfP386⟩

namespace Hypermap

/-- **P386 does not embed in a minimal counter-example.** -/
theorem not_embed_cfP386 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfP386).Dart → Dm}
    (hemb : (cfmap cfP386).map.Embeddable (cfring cfP386)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfP386).map Gm h {z | (cfmap cfP386).map.Kernel (cfring cfP386) z}) :
    False :=
  not_embed_reducible_liftA4 hemb hmin hpre creducibleLiftA4_cfP386

end Hypermap

end FourColor
