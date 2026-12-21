import FourColor.Count.Piece465Defs

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem cls231 : tblk231.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls232 : tblk232.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls233 : tblk233.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

end Piece465
end Count
end FourColor
