import FourColorGeometry.Fan.FanShape
import FourColor.Configurations

/-! # Cross-reference (optional, not imported by the proof): the n − 2 fan at hub 5 is RSST configuration 1

The theorem `not_embed_fan_n2` starts at hub degree 6. The member at hub 5 (a pentagon hub with three consecutive
pentagon neighbours) is RSST configuration 1, the port's `cf001`: its map has the n − 2 fan shape at hub 5
(`fanShape`: ring 6, kernel 4, hub run two ring vertices then three pentagons), and so does `fanProg 5`. Its
program differs from `fanProg 5`, so the programs are not compared. No larger member is in the RSST list. -/

namespace FourColor.FanShape

theorem rsst1_shape : fanShape cf001.prog 5 = true ∧ fanShape (fanProg 5) 5 = true := by decide +kernel


/-- Every (RSST number, hub degree) pair, hubs 5..30, whose configuration has the shape `f`. Hubs above 30 cannot
match: every shape here fixes the ring size above the hub degree, and no RSST configuration has a ring over 14
(`rsst_rings`). -/
def rsstHits (f : CProg → ℕ → Bool) : List (ℕ × ℕ) :=
  (theConfigs.mapIdx fun i c => ((List.range' 5 26).filter (f c.prog)).map fun n => (i + 1, n)).flatten

theorem rsst_rings : theConfigs.all (fun c => cprsize c.prog ≤ 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Scanning all 633 RSST configurations: only configuration 1, at hub 5, has the n − 2 fan shape.** -/
theorem rsst_scan : rsstHits fanShape = [(1, 5)] := by decide +kernel

end FourColor.FanShape
