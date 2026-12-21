import FourColor.Count.Piece1014Defs

namespace FourColor
namespace Count
namespace Piece1014

set_option maxRecDepth 100000 in
theorem orb24 : gblk24.all (fun p => (gramsFrom 10 p).all (orbPred 10 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb25 : gblk25.all (fun p => (gramsFrom 10 p).all (orbPred 10 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb26 : gblk26.all (fun p => (gramsFrom 10 p).all (orbPred 10 ktP wtP)) = true := by
  decide +kernel

end Piece1014
end Count
end FourColor
