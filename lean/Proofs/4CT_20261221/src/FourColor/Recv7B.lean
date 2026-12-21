import FourColor.RecvSplit
import FourColor.Present7Defs

/-! Ranges of top-level branches of the hub 7 receiver check (see `FourColor.RecvSplit`), in two
modules so that no module holds all of them. -/

namespace FourColor
namespace Hypermap

set_option maxRecDepth 100000 in
theorem recv7_g5 : (List.range' 85 35).all (recvT rf7 468 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem recv7_g6 : (List.range' 120 50).all (recvT rf7 468 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem recv7_g7 : (List.range' 170 70).all (recvT rf7 468 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem recv7_g8 : (List.range' 240 90).all (recvT rf7 468 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem recv7_g9 : (List.range' 330 138).all (recvT rf7 468 0) = true := by decide +kernel

end Hypermap
end FourColor
