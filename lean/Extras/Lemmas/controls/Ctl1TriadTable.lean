import FourColorGeometry.StromquistTriad
namespace FourColor.Stromquist
open Color ValencyLowering
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- The Triad's open set W_T with its last row removed is no longer Kempe-closed.
def wtCheckOf (tbl : List (List Color × Chromogram)) : Bool :=
  let mem := fun κ => tbl.any fun r => decide (r.1 = κ)
  (words 6).all (fun κ => !mem κ || ((match tbl.lookup κ with
    | none => false
    | some w => matchg [] κ w && (words 6).all (fun κ' => !matchg [] κ' w || mem κ')) &&
    allPerms.all (fun g => mem (κ.map g))))
set_option maxRecDepth 100000 in
theorem ctl_drop : wtCheckOf wtTable.dropLast = true := by decide
