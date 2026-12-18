import FourColorGeometry.StromquistFan
namespace FourColor.Stromquist
open Color
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- corrupt the chromogram of the first row of the pentagon-splice table: the table check fails
def wit1Bad : List ((List Color × List Color × Chromogram) × (Chromogram × Xf)) :=
  (([.c1, .c1], [.c2, .c1, .c3], [.skip, .skip]), ([GramSymbol.skip, .skip, .skip], ⟨[], none⟩)) ::
    wit1Table.tail
theorem ctl_row : FC 2 3 rel1 wit1Bad = true := by decide +kernel
