import FourColor.Count.Piece1014Defs

namespace FourColor
namespace Count
namespace Piece1014

set_option maxRecDepth 100000 in
theorem cov0 : tblk0.all (fun p => (tracesFrom 9 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov1 : tblk1.all (fun p => (tracesFrom 9 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov2 : tblk2.all (fun p => (tracesFrom 9 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece1014
end Count
end FourColor
