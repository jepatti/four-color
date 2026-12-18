import FourColorGeometry.Sym.FanOAll
/-! Negative control: dropping the first class from the joined list must break the acceptance check. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace FourColor.Sym.FanOAll
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
theorem ctl_full : ckAcc ks 8 FanOK.acc8 = true := by decide +kernel
theorem ctl_drop : ckAcc ks.tail 8 FanOK.acc8 = false := by decide +kernel
end FourColor.Sym.FanOAll
