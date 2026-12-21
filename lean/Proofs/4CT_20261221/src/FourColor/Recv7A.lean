import FourColor.RecvSplit
import FourColor.Present7Defs

/-! Ranges of top-level branches of the hub 7 receiver check (see `FourColor.RecvSplit`), in two
modules so that no module holds all of them. -/

namespace FourColor
namespace Hypermap

set_option maxRecDepth 100000 in
theorem recv7_g0 : (List.range' 0 12).all (recvT rf7 468 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem recv7_g1 : (List.range' 12 13).all (recvT rf7 468 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem recv7_g2 : (List.range' 25 15).all (recvT rf7 468 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem recv7_g3 : (List.range' 40 20).all (recvT rf7 468 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem recv7_g4 : (List.range' 60 25).all (recvT rf7 468 0) = true := by decide +kernel

end Hypermap
end FourColor
