import FourColor.LiteralDef
import FourColor.Lean632.P500Hyb
import FourColor.Lean632.LiftCheckB

/-!
# P500 is reducible

`creducibleLiftB_cfP500` is P500's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB` (Lemma A: ring faces near each other inside the
configuration stay apart in a minimal counter-example, and Lemma B: a five-dart contract ring surrounds one face), decided by `liftCheckB`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfP500 : ∃ cpc,
    cfctr cfP500.prog (List.replicate (cprsize cfP500.prog) false) (cfcontractMask cfP500) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfP500 : ConfigProg cfP500.prog :=
  ConfigProg.of_cfctr cfctr_cfP500.choose_spec

-- Adjacency rows of P500's faces (ring faces first).
literal_def rowsP500 : List (List Bool) := adjRows cfP500.prog

-- Near matrix of P500's faces.
literal_def nearP500 : List (List Bool) :=
  nearMatrix (cprsize cfP500.prog) (cprsize cfP500.prog + cpksize cfP500.prog) (adjRows cfP500.prog)

theorem liftCheckB_cfP500 : liftCheckB cfP500 rowsP500 nearP500 = true := by
  unfold rowsP500 nearP500
  decide +kernel

theorem length_cfcontract_cfP500 : 1 ≤ (cfcontract cfP500).length := by
  rw [length_cfcontract]; decide

/-- **P500 is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftB_cfP500 :
    (cfmap cfP500).map.CReducibleLiftB (cfring cfP500) (cfcontract cfP500) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfP500 cfctr_cfP500.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfP500,
    noLongLiftB_of_check configProg_cfP500 liftCheckB_cfP500,
    Bulk.P500Hyb.coclosure configProg_cfP500⟩

namespace Hypermap

/-- **P500 does not embed in a minimal counter-example.** -/
theorem not_embed_cfP500 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfP500).Dart → Dm}
    (hemb : (cfmap cfP500).map.Embeddable (cfring cfP500)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfP500).map Gm h {z | (cfmap cfP500).map.Kernel (cfring cfP500) z}) :
    False :=
  not_embed_reducible_liftB hemb hmin hpre creducibleLiftB_cfP500

end Hypermap

end FourColor
