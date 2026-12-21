import FourColor.Count.Piece465Defs

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem cov225 : tblk225.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov226 : tblk226.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov227 : tblk227.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece465
end Count
end FourColor
