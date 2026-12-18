import FourColorGeometry.F7Low.G5
import FourColorGeometry.F7Low.G6
import FourColorGeometry.F7Low.G7
/-! Negative controls for the hub 5-7 certificates of the nested program `f7G` (the true checks are
`F7Low.G5/G6/G7.hgood`, `hctr`). For each hub: (1) with no contract the contract check fails; (2) a contract on an
edge that does not exist (index 40) fails; (3) with no trace certified (all planes full) the contract check fails;
(4) claiming rank 0 for every trace (all planes zero) fails the GOOD check. -/
set_option maxRecDepth 100000
namespace FourColor.F7Low
open FourColor.Bulk
theorem ctl_G5_noctr : contractCheck ⟨false, [], f7G 5⟩ G5.m G5.R = false := by decide +kernel
theorem ctl_G6_noctr : contractCheck ⟨false, [], f7G 6⟩ G6.m G6.R = false := by decide +kernel
theorem ctl_G7_noctr : contractCheck ⟨false, [], f7G 7⟩ G7.m G7.R = false := by decide +kernel
theorem ctl_G5_badctr : contractCheck ⟨false, [40], f7G 5⟩ G5.m G5.R = false := by decide +kernel
theorem ctl_G6_badctr : contractCheck ⟨false, [40], f7G 6⟩ G6.m G6.R = false := by decide +kernel
theorem ctl_G7_badctr : contractCheck ⟨false, [40], f7G 7⟩ G7.m G7.R = false := by decide +kernel
theorem ctl_G5_full : contractCheck G5.cf G5.m (G5.R.map fun _ => 2 ^ 3 ^ G5.m - 1) = false := by decide +kernel
theorem ctl_G6_full : contractCheck G6.cf G6.m (G6.R.map fun _ => 2 ^ 3 ^ G6.m - 1) = false := by decide +kernel
theorem ctl_G7_full : contractCheck G7.cf G7.m (G7.R.map fun _ => 2 ^ 3 ^ G7.m - 1) = false := by decide +kernel
theorem ctl_G5_good : goodCheck G5.m (G5.R.map fun _ => 0) (f7G 5) = false := by decide +kernel
theorem ctl_G6_good : goodCheck G6.m (G6.R.map fun _ => 0) (f7G 6) = false := by decide +kernel
theorem ctl_G7_good : goodCheck G7.m (G7.R.map fun _ => 0) (f7G 7) = false := by decide +kernel
end FourColor.F7Low
