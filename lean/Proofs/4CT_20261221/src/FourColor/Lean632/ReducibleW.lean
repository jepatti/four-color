import FourColor.LiteralDef
import FourColor.Lean632.CertW
import FourColor.Lean632.LiftCheckB

/-!
# W is reducible

`creducibleLiftB_cfW` is W's C-reducibility with its contract, whose safety is
the finer rule `NoLongLiftB` (Lemma A: ring faces near each other inside the
configuration stay apart in a minimal counter-example, and Lemma B: a five-dart contract ring surrounds one face), decided by `liftCheckB`
with the adjacency rows and near matrix below as certificates.
The two certificate literals are computed by Lean (`literal_def`) while this file elaborates.
-/

namespace FourColor

theorem cfctr_cfW : ∃ cpc,
    cfctr cfW.prog (List.replicate (cprsize cfW.prog) false) (cfcontractMask cfW) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfW : ConfigProg cfW.prog :=
  ConfigProg.of_cfctr cfctr_cfW.choose_spec

-- Adjacency rows of W's faces (ring faces first).
literal_def rowsW : List (List Bool) := adjRows cfW.prog

-- Near matrix of W's faces.
literal_def nearW : List (List Bool) :=
  nearMatrix (cprsize cfW.prog) (cprsize cfW.prog + cpksize cfW.prog) (adjRows cfW.prog)

theorem liftCheckB_cfW : liftCheckB cfW rowsW nearW = true := by
  unfold rowsW nearW
  decide +kernel

theorem length_cfcontract_cfW : 1 ≤ (cfcontract cfW).length := by
  rw [length_cfcontract]; decide

/-- **W is C-reducible**, with the finer contract-safety rule. -/
theorem creducibleLiftB_cfW :
    (cfmap cfW).map.CReducibleLiftB (cfring cfW) (cfcontract cfW) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfW cfctr_cfW.choose_spec
  exact ⟨hoff, hsp, length_cfcontract_cfW,
    noLongLiftB_of_check configProg_cfW liftCheckB_cfW,
    Bulk.CfgW.coclosure configProg_cfW⟩

namespace Hypermap

/-- **W does not embed in a minimal counter-example.** -/
theorem not_embed_cfW {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfW).Dart → Dm}
    (hemb : (cfmap cfW).map.Embeddable (cfring cfW)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfW).map Gm h {z | (cfmap cfW).map.Kernel (cfring cfW) z}) :
    False :=
  not_embed_reducible_liftB hemb hmin hpre creducibleLiftB_cfW

end Hypermap

end FourColor
