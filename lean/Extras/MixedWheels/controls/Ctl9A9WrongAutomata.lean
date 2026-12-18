import FourColorGeometry.SymT.A9Lab
import GenA9

/-! Control for Winn's wheels `6 5 6 X` (A9): the solver finds no Kempe certificate for an odd hub (parity 0)
or for the other two pairings, and the kernel's label checks reject automata with a wrong acceptance condition
(so the labels really tie the generated automata to `ustepB`/`uaccB` and `wstepA`/`waccA true`). -/

namespace FourColor
namespace SymT
namespace A9C

a9_expect_lose 0 0
a9_expect_lose 0 1
a9_expect_lose 0 2
a9_expect_lose 1 1
a9_expect_lose 1 2

/-- a wheel automaton with no accepting state is not the one `G` was built from -/
theorem ctl_g_acc : labOKb none ustepB (fun _ => false) G Gs 9 glab = false := by decide +kernel

/-- the contract automaton with the wrong parity is not the one `W` was built from -/
theorem ctl_w_par : labComplb WS.s0 wstepA (waccA false) W Ws 1 Widx wlab = false := by decide +kernel

end A9C
end SymT
end FourColor
