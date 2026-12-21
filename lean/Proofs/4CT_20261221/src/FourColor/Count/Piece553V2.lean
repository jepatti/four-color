import FourColor.Count.Piece553Defs

namespace FourColor
namespace Count
namespace Piece553

set_option maxRecDepth 100000 in
theorem cov6 : tblk6.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov7 : tblk7.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov8 : tblk8.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece553
end Count
end FourColor
