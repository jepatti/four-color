import FourColorGeometry.F7Low.Members
import FourColor.Configurations
import FourColorGeometry.F7Low.Shape

/-! # Cross-reference (optional, not imported by the proof): F7 at hubs 5, 6, 7 are RSST 24, 27, 113

The construction programs of `f7Low5`, `f7Low6`, `f7Low7` are exactly those of the port's `cf024`, `cf027`,
`cf113` (entries 24, 27, 113 of the 633 list). Only the programs are compared: the contracts were chosen separately. -/

namespace FourColor.F7Low

theorem f7Low_prog_rsst : f7Low5.prog = cf024.prog ∧ f7Low6.prog = cf027.prog ∧ f7Low7.prog = cf113.prog :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem theConfigs_f7low :
    theConfigs[23]!.prog = f7Low5.prog ∧ theConfigs[26]!.prog = f7Low6.prog ∧ theConfigs[112]!.prog = f7Low7.prog :=
  ⟨rfl, rfl, rfl⟩


/-- Every (RSST number, hub degree) pair, hubs 5..30, whose configuration has the shape `f`. Hubs above 30 cannot
match: every shape here fixes the ring size above the hub degree, and no RSST configuration has a ring over 14
(`rsst_rings`). -/
def rsstHits (f : CProg → ℕ → Bool) : List (ℕ × ℕ) :=
  (theConfigs.mapIdx fun i c => ((List.range' 5 26).filter (f c.prog)).map fun n => (i + 1, n)).flatten

theorem rsst_rings : theConfigs.all (fun c => cprsize c.prog ≤ 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Scanning all 633 RSST configurations: the F7 shape occurs exactly at RSST 24, 27, 113, 405, hubs 5, 6, 7,
8.** -/
theorem rsst_scan : rsstHits f7Shape = [(24, 5), (27, 6), (113, 7), (405, 8)] := by decide +kernel

end FourColor.F7Low
