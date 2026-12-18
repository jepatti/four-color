import FourColorGeometry.Sym.H6OAll
/-! Negative control: dropping the first class from the joined list must break the acceptance check. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace FourColor.Sym.H6OAll
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
theorem ctl_full : ckAcc ks 5 H6OK.acc5 = true := by decide +kernel
theorem ctl_drop : ckAcc ks.tail 5 H6OK.acc5 = false := by decide +kernel
end FourColor.Sym.H6OAll
