import FourColorGeometry.Sym.H6ECover
/-! Negative control: with only the level-0 classes accepted in K (acc1 instead of the top level) the cover table must fail. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace FourColor.Sym.H6ECover
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
abbrev Obad := kOrc3 G0H6.V0 1 H6EK.K H6EK.acc1 H6EK.G0T H6EK.hG0
theorem ctl_cover : (stF Obad VallJ T [0] && T.rows.all (rowF Obad VallJ T)) = false := by decide +kernel
end FourColor.Sym.H6ECover
