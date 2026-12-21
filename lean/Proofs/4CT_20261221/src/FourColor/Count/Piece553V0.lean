import FourColor.Count.Piece553Defs

namespace FourColor
namespace Count
namespace Piece553

set_option maxRecDepth 100000 in
theorem cov0 : tblk0.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov1 : tblk1.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov2 : tblk2.all (fun p => (tracesFrom 10 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece553
end Count
end FourColor
