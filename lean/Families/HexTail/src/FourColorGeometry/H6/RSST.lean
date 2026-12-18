import FourColorGeometry.H6.Shape
import FourColor.Configurations

/-! # Cross-reference (optional, not imported by the proof): RSST configuration 8 has the hub-6 shape

RSST configuration 8 (the port's `cf008`) is written by a different program than the family's `h6U 6`, so the
programs are not compared. Instead its map is checked to have the hexagon-tail shape at hub 6 (`H6Shape`): same
ring size, kernel size, hub run and hexagon run. Hubs 7, 8, 9 are RSST 38, 344, 583. -/

namespace FourColor.H6Shape

theorem rsst8_shape : h6Shape cf008.prog 6 = true := by decide +kernel
theorem rsst_shapes : h6Shape cf038.prog 7 = true ∧ h6Shape cf344.prog 8 = true ∧ h6Shape cf583.prog 9 = true := by
  decide +kernel


/-- Every (RSST number, hub degree) pair, hubs 5..30, whose configuration has the shape `f`. Hubs above 30 cannot
match: every shape here fixes the ring size above the hub degree, and no RSST configuration has a ring over 14
(`rsst_rings`). -/
def rsstHits (f : CProg → ℕ → Bool) : List (ℕ × ℕ) :=
  (theConfigs.mapIdx fun i c => ((List.range' 5 26).filter (f c.prog)).map fun n => (i + 1, n)).flatten

theorem rsst_rings : theConfigs.all (fun c => cprsize c.prog ≤ 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Scanning all 633 RSST configurations: the hexagon-tail shape occurs exactly at RSST 8, 38, 344, 583,
hubs 6, 7, 8, 9.** -/
theorem rsst_scan : rsstHits h6Shape = [(8, 6), (38, 7), (344, 8), (583, 9)] := by decide +kernel

end FourColor.H6Shape
