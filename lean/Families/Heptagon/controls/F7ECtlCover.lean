import FourColorGeometry.Sym.F7ECover
/-! Negative control: with only the level-0 classes accepted in K (acc1 instead of the top level) the cover table
must fail. Row 7158 already fails (one failing row makes `T.rows.all (rowF ..)` false); checking that row alone keeps the
control small (the whole table under the wrong oracle needs > 13 GB). -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace FourColor.Sym.F7ECover
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
abbrev Obad := kOrc3 G0F7.V0 1 F7EK.K F7EK.acc1 F7EK.G0T F7EK.hG0
theorem ctl_cover : ((T.rows.drop 7158).take 1).all (rowF Obad VallJ T) = false := by decide +kernel
end FourColor.Sym.F7ECover
