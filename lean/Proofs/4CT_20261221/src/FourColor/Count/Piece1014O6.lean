import FourColor.Count.Piece1014Defs

namespace FourColor
namespace Count
namespace Piece1014

set_option maxRecDepth 100000 in
theorem orb18 : gblk18.all (fun p => (gramsFrom 10 p).all (orbPred 10 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb19 : gblk19.all (fun p => (gramsFrom 10 p).all (orbPred 10 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb20 : gblk20.all (fun p => (gramsFrom 10 p).all (orbPred 10 ktP wtP)) = true := by
  decide +kernel

end Piece1014
end Count
end FourColor
