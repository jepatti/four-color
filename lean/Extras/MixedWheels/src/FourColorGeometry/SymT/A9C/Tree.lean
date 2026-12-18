import FourColorGeometry.SymT.A9Auto
import FourColorGeometry.Sym.SparseChunk
import GenA9
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.all false
namespace FourColor.SymT.A9C
open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse FourColor.SymT
a9_step_data 1
end FourColor.SymT.A9C
