import FourColor.Count.Piece553Defs

namespace FourColor
namespace Count
namespace Piece553

set_option maxRecDepth 100000 in
theorem cls9 : tblk9.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls10 : tblk10.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls11 : tblk11.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

end Piece553
end Count
end FourColor
