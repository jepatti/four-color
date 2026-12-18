import WinnMayer.Lift.W5Hyb
import WinnMayer.Lift.LiftCheck

/-!
# W5 is reducible

W5 = a 5 surrounded by five 6s (ring 10).  Its four-edge contract has no triad, so the port's
`ValidContract` does not apply; instead the contract has no long lift (`liftCheck`,
the lemma "no long lift": every contract ring has length at most 4, excluded by Birkhoff), and the
coloring half is the port's hybrid certificate with the four-edge cap dropped.
-/

namespace FourColor

theorem cfctr_cfW5 : ∃ cpc,
    cfctr cfW5.prog (List.replicate (cprsize cfW5.prog) false) (cfcontractMask cfW5) = some cpc :=
  ⟨_, rfl⟩

theorem configProg_cfW5 : ConfigProg cfW5.prog :=
  ConfigProg.of_cfctr cfctr_cfW5.choose_spec

theorem liftCheck_cfW5 : liftCheck cfW5 = true := by decide +kernel

theorem length_cfcontract_cfW5 : (cfcontract cfW5).length = 4 := by
  rw [length_cfcontract]; decide

theorem creducibleLift_cfW5 :
    (cfmap cfW5).map.CReducibleLift (cfring cfW5) (cfcontract cfW5) := by
  obtain ⟨hoff, hsp, -⟩ := contract_ctreeP_lift configProg_cfW5 cfctr_cfW5.choose_spec
  exact ⟨hoff, hsp, by rw [length_cfcontract_cfW5]; omega,
    noLongLift_of_check configProg_cfW5 liftCheck_cfW5,
    Bulk.W5Hyb.coclosure configProg_cfW5⟩

namespace Hypermap

/-- **W5 does not embed in a minimal counter-example.** -/
theorem not_embed_cfW5 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfW5).Dart → Dm}
    (hemb : (cfmap cfW5).map.Embeddable (cfring cfW5)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfW5).map Gm h {z | (cfmap cfW5).map.Kernel (cfring cfW5) z}) :
    False :=
  not_embed_reducible_lift hemb hmin hpre creducibleLift_cfW5

end Hypermap

end FourColor
