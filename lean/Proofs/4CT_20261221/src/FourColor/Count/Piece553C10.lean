import FourColor.Count.Piece553Defs

namespace FourColor
namespace Count
namespace Piece553

set_option maxRecDepth 100000 in
theorem cls30 : tblk30.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls31 : tblk31.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls32 : tblk32.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

end Piece553
end Count
end FourColor
