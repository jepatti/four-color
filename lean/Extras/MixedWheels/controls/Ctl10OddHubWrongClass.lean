import FourColorGeometry.SymT.OddCerts
import GenOdd
/-!
# Negative controls for the odd-hub game

Solver controls (`odd_expect_lose`, the build fails unless the generator LOSES): drop a landing class or the
skip step from one class at a time. Kernel controls: the label checks reject a certificate paired with the wrong
class automaton.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open GenOdd

odd_expect_lose 10 1 []
odd_expect_lose 9 2 [6]
odd_expect_lose 9 2 [7]
odd_expect_lose 7 1 [3]
odd_expect_lose 6 2 [4]
odd_expect_lose 8 0 [2]
odd_expect_lose 5 1 []

namespace FourColor.SymT.OddControls
open FourColor Color FourColor.SymT FourColor.SymT.Odd

/-- class 5's W certificate does not cover the words of class 2's automaton -/
theorem ctl_wlab : labComplb 0 (cstepR 2) (fun k => k == 1) OddC.C5.W OddC.C5.Ws OddC.C5.Wfin OddC.C5.Widx
    OddC.C5.wlab = false := by decide +kernel

/-- class 10's G certificate is not a run of class 8's G automaton (different landing class) -/
theorem ctl_glab : labOKb 0 (gstepB 8) gaccB OddC.C10.G OddC.C10.Gs OddC.C10.Gfin OddC.C10.glab = false := by decide +kernel

end FourColor.SymT.OddControls
