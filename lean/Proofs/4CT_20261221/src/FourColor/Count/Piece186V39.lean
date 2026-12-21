import FourColor.Count.Piece186Defs

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem cov117 : tblk117.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov118 : tblk118.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cov119 : tblk119.all (fun p => (tracesFrom 11 p).all (covPred bm ktP bKM)) = true := by
  decide +kernel

end Piece186
end Count
end FourColor
