import FourColor.Count.Piece1014Defs

namespace FourColor
namespace Count
namespace Piece1014

set_option maxRecDepth 100000 in
theorem orb21 : gblk21.all (fun p => (gramsFrom 10 p).all (orbPred 10 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb22 : gblk22.all (fun p => (gramsFrom 10 p).all (orbPred 10 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb23 : gblk23.all (fun p => (gramsFrom 10 p).all (orbPred 10 ktP wtP)) = true := by
  decide +kernel

end Piece1014
end Count
end FourColor
