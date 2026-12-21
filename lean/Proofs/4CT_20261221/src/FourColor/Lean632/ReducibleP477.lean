import FourColor.LiteralDef
import FourColor.Lean632.P477Hyb
import FourColor.Lean632.LiftCheckA

/-!
# P477 is reducible

`creducibleLiftA_cfP477` is P477's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftA` (Lemma A: ring faces near each other inside the
configuration stay apart in a minimal counter-example), decided by `liftCheckA`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfP477 : ∃ cpc,
    cfctr cfP477.prog (List.replicate (cprsize cfP477.prog) false) (cfcontractMask cfP477) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfP477 : ConfigProg cfP477.prog :=
  ConfigProg.of_cfctr cfctr_cfP477.choose_spec

-- Adjacency rows of P477's faces (ring faces first).
literal_def rowsP477 : List (List Bool) := adjRows cfP477.prog

-- Near matrix of P477's faces.
literal_def nearP477 : List (List Bool) :=
  nearMatrix (cprsize cfP477.prog) (cprsize cfP477.prog + cpksize cfP477.prog) (adjRows cfP477.prog)

theorem liftCheckA_cfP477 : liftCheckA cfP477 rowsP477 nearP477 = true := by
  unfold rowsP477 nearP477
  decide +kernel

theorem length_cfcontract_cfP477 : 1 ≤ (cfcontract cfP477).length := by
  rw [length_cfcontract]; decide

/-- **P477 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftA_cfP477 :
    (cfmap cfP477).map.CReducibleLiftA (cfring cfP477) (cfcontract cfP477) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfP477 cfctr_cfP477.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfP477,
    noLongLiftA_of_check configProg_cfP477 liftCheckA_cfP477,
    Bulk.P477Hyb.coclosure configProg_cfP477⟩

namespace Hypermap

/-- **P477 does not embed in a minimal counter-example.** -/
theorem not_embed_cfP477 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfP477).Dart → Dm}
    (hemb : (cfmap cfP477).map.Embeddable (cfring cfP477)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfP477).map Gm h {z | (cfmap cfP477).map.Kernel (cfring cfP477) z}) :
    False :=
  not_embed_reducible_liftA hemb hmin hpre creducibleLiftA_cfP477

end Hypermap

end FourColor
