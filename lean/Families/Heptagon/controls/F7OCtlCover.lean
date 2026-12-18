import FourColorGeometry.Sym.F7OCover
/-! Negative control: with only the level-0 classes accepted in K (acc1 instead of the top level) the cover table must fail. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace FourColor.Sym.F7OCover
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
abbrev Obad := kOrc3 G0F7.V0 1 F7OK.K F7OK.acc1 F7OK.G0T F7OK.hG0
theorem ctl_cover : (stF Obad VallJ T [0] && T.rows.all (rowF Obad VallJ T)) = false := by decide +kernel
end FourColor.Sym.F7OCover
