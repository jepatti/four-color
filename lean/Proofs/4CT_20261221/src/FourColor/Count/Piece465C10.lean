import FourColor.Count.Piece465Defs

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem cls30 : tblk30.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls31 : tblk31.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls32 : tblk32.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

end Piece465
end Count
end FourColor
