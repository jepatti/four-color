import FourColor.Count.Piece186Defs

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem cov87 : tblk87.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov88 : tblk88.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov89 : tblk89.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece186
end Count
end FourColor
