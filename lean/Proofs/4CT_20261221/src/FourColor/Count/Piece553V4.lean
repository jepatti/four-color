import FourColor.Count.Piece553Defs

namespace FourColor
namespace Count
namespace Piece553

set_option maxRecDepth 100000 in
theorem cov12 : tblk12.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov13 : tblk13.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov14 : tblk14.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece553
end Count
end FourColor
