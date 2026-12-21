import FourColor.Count.Piece553Defs

namespace FourColor
namespace Count
namespace Piece553

set_option maxRecDepth 100000 in
theorem orb36 : gblk36.all (fun p => (gramsFrom 11 p).all (orbPred 11 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb37 : gblk37.all (fun p => (gramsFrom 11 p).all (orbPred 11 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb38 : gblk38.all (fun p => (gramsFrom 11 p).all (orbPred 11 ktP wtP)) = true := by
  decide +kernel

end Piece553
end Count
end FourColor
