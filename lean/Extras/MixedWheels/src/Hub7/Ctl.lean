import FourColorGeometry.MW.MWProg

/-! # Control configuration for the hub-7 bulk certificates

`hX`: the all-hexagon wheel 7:6^7, which is not D-reducible. The bulk writer produces its certificate files
(`build.sh` runs `WriteBulkW.lean Hub7 X`); the kernel must reject them at `contractCheck` (`RedXC`, `hctr`). -/

namespace FourColor.Hub7
open FourColor

def hX : Config := ⟨false, [0], MW.mwProg [true, true, true, true, true] true⟩

end FourColor.Hub7
