import FourColorGeometry.NativeFinal
import FourColorGeometry.N7.Top
import FourColorGeometry.N8.Top
import FourColorGeometry.N9.Top
import FourColorGeometry.N10.Top
import FourColorGeometry.N11.Top
import FourColor.Present5
import FourColor.Present6
import FourColor.Reduce.Kept
import FourColor.FourColorTheorem

/-!
# The 542 list with the native share rule

RSST's 32 discharging rules, then ONE native rule: every face that is still positive sends one unit along
each fit of a donor pattern (the donors `S558.slack558` written for an earlier list of 558, symmetrized). No face ends
positive, so a minimal counter-example does not exist. The reducibility of the 542 configurations comes
from the kept certificates (`kept_reducible`), so the four color theorem follows with no hypothesis.
-/

namespace FourColor.Native558

open FourColor

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem side_ok : (∀ p ∈ S558.slack558, 0 < p.size) ∧
    (∀ p ∈ symmetrizeDrules S558.slack558, 7 ≤ p.size ∧ p.size ≤ 8) ∧
    pickTargetDrules Part.conversePart 5 (symmetrizeDrules S558.slack558) = [] ∧
    pickTargetDrules Part.conversePart 6 (symmetrizeDrules S558.slack558) = [] ∧
    (∀ n ∈ [5, 6, 7, 8, 9], NativeFinal.chkAll (symmetrizeDrules S558.slack558) n = true) := by
  decide +kernel

/-- **No minimal counter-example**, with the native share rule (given reducibility of `theRedpart`). -/
theorem not_minimalCounterExample (hred : RedpartSound theRedpart) {D : Type} [Finite D] (G : Hypermap D) :
    ¬ G.MinimalCounterExample := by
  obtain ⟨hs, hsize, h5, h6, hchk⟩ := side_ok
  refine NativeFinal.not_minimalCounterExample_native S558.slack558 hs hred hsize h5 h6 ?_
    exclude5 exclude6 N7.exclude7 N8.exclude8 N9.exclude9 N10.exclude10 N11.exclude11
  intro n h5 h9
  exact hchk n (by simp; omega)

/-- **The four color theorem**, from the 542 list with the native share rule. Unconditional. -/
theorem fourColorTheorem : FourColorTheorem :=
  fourColorTheorem_of_unavoidability fun H =>
    not_minimalCounterExample (redpartSound_theRedpart (reducibility_of_kept kept_reducible)) H

end FourColor.Native558
