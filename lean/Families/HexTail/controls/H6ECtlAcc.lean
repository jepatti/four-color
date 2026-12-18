import FourColorGeometry.Sym.H6EAll
/-! Negative control: dropping the first class from the joined list must break the acceptance check. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace FourColor.Sym.H6EAll
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
theorem ctl_full : ckAcc ks 3 H6EK.acc3 = true := by decide +kernel
theorem ctl_drop : ckAcc ks.tail 3 H6EK.acc3 = false := by decide +kernel
end FourColor.Sym.H6EAll
