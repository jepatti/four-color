import FourColorGeometry.Sym.FanEAll
/-! Negative control: dropping the first class from the joined list must break the acceptance check. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace FourColor.Sym.FanEAll
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
theorem ctl_full : ckAcc ks 6 FanEK.acc6 = true := by decide +kernel
theorem ctl_drop : ckAcc ks.tail 6 FanEK.acc6 = false := by decide +kernel
end FourColor.Sym.FanEAll
