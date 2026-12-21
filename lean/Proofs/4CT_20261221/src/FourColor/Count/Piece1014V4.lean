import FourColor.Count.Piece1014Defs

namespace FourColor
namespace Count
namespace Piece1014

set_option maxRecDepth 100000 in
theorem cov12 : tblk12.all (fun p => (tracesFrom 9 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov13 : tblk13.all (fun p => (tracesFrom 9 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece1014
end Count
end FourColor
