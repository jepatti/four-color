import FourColor.Count.Piece1014Defs

namespace FourColor
namespace Count
namespace Piece1014

set_option maxRecDepth 100000 in
theorem cov3 : tblk3.all (fun p => (tracesFrom 9 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov4 : tblk4.all (fun p => (tracesFrom 9 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov5 : tblk5.all (fun p => (tracesFrom 9 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece1014
end Count
end FourColor
