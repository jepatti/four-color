import FourColor.Count.Piece186Defs

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem cov21 : tblk21.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov22 : tblk22.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov23 : tblk23.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece186
end Count
end FourColor
