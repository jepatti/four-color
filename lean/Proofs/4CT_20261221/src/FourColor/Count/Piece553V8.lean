import FourColor.Count.Piece553Defs

namespace FourColor
namespace Count
namespace Piece553

set_option maxRecDepth 100000 in
theorem cov24 : tblk24.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov25 : tblk25.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov26 : tblk26.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece553
end Count
end FourColor
