import FourColor.Count.Piece186Defs

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem cls240 : tblk240.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls241 : tblk241.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls242 : tblk242.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

end Piece186
end Count
end FourColor
