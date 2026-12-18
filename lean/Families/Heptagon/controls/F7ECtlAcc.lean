import FourColorGeometry.Sym.F7EAll
/-! Negative control (the true check is `F7EAll.hacc7`): dropping the first class from the joined list must break the acceptance check. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace FourColor.Sym.F7EAll
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
theorem ctl_drop : ckAcc ks.tail 7 F7EK.acc7 = false := by decide +kernel
end FourColor.Sym.F7EAll
