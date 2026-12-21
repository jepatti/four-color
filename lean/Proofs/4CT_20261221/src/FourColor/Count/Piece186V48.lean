import FourColor.Count.Piece186Defs

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem cov144 : tblk144.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov145 : tblk145.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov146 : tblk146.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece186
end Count
end FourColor
