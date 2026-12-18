import FourColorGeometry.Sym.FanECover
/-! Negative control: with only the level-0 classes accepted in K (acc1 instead of the top level) the cover table must fail. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace FourColor.Sym.FanECover
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
abbrev Obad := kOrc3 G0Fan.V0 1 FanEK.K FanEK.acc1 FanEK.G0T FanEK.hG0
theorem ctl_cover : (stF Obad VallJ T [0] && T.rows.all (rowF Obad VallJ T)) = false := by decide +kernel
end FourColor.Sym.FanECover
