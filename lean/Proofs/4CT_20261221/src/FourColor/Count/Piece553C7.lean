import FourColor.Count.Piece553Defs

namespace FourColor
namespace Count
namespace Piece553

set_option maxRecDepth 100000 in
theorem cls21 : tblk21.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls22 : tblk22.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls23 : tblk23.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

end Piece553
end Count
end FourColor
