import FourColorGeometry.Fan3.Fan3
import FourColor.Configurations
import FourColorGeometry.Fan3N.F3Shape
import Mathlib.Tactic.NormNum

/-!
# Cross-reference (optional, not imported by the proof): the n − 3 fans at hubs 6 to 11 are RSST 2, 24, 324, 567,
622, 633

`cfFan3 n` equals the port's configuration (program and contract) by `rfl`, so a 4CT variant can fill those six slots
of the 633 list with `reducibleInRange_fan3` in place of six separate certificates.
-/

namespace FourColor

theorem cfFan3_6 : cfFan3 6 = cf002 := rfl
theorem cfFan3_7 : cfFan3 7 = cf024 := rfl
theorem cfFan3_8 : cfFan3 8 = cf324 := rfl
theorem cfFan3_9 : cfFan3 9 = cf567 := rfl
theorem cfFan3_10 : cfFan3 10 = cf622 := rfl
theorem cfFan3_11 : cfFan3 11 = cf633 := rfl

set_option maxRecDepth 100000 in
/-- The six fans are exactly entries 2, 24, 324, 567, 622, 633 of the 633 list. -/
theorem theConfigs_fan3 :
    theConfigs[1]! = cfFan3 6 ∧ theConfigs[23]! = cfFan3 7 ∧ theConfigs[323]! = cfFan3 8 ∧
    theConfigs[566]! = cfFan3 9 ∧ theConfigs[621]! = cfFan3 10 ∧ theConfigs[632]! = cfFan3 11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The slots of the 633 list filled by the fan lemma: this is what a 4CT variant
uses in place of the six separate certificates in `reducible_all`. -/
theorem reducibleInRange_fan3 :
    ReducibleInRange 1 2 theConfigs ∧ ReducibleInRange 23 24 theConfigs ∧
    ReducibleInRange 323 324 theConfigs ∧ ReducibleInRange 566 567 theConfigs ∧
    ReducibleInRange 621 622 theConfigs ∧ ReducibleInRange 632 633 theConfigs := by
  obtain ⟨e6, e7, e8, e9, e10, e11⟩ := theConfigs_fan3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i h1 h2
  · obtain rfl : i = 1 := by omega
    exact e6 ▸ cfReducible_fan3 (n := 6) (by norm_num) (by norm_num)
  · obtain rfl : i = 23 := by omega
    exact e7 ▸ cfReducible_fan3 (n := 7) (by norm_num) (by norm_num)
  · obtain rfl : i = 323 := by omega
    exact e8 ▸ cfReducible_fan3 (n := 8) (by norm_num) (by norm_num)
  · obtain rfl : i = 566 := by omega
    exact e9 ▸ cfReducible_fan3 (n := 9) (by norm_num) (by norm_num)
  · obtain rfl : i = 621 := by omega
    exact e10 ▸ cfReducible_fan3 (n := 10) (by norm_num) (by norm_num)
  · obtain rfl : i = 632 := by omega
    exact e11 ▸ cfReducible_fan3 (n := 11) (by norm_num) (by norm_num)


/-- Every (RSST number, hub degree) pair, hubs 5..30, whose configuration has the shape `f`. Hubs above 30 cannot
match: every shape here fixes the ring size above the hub degree, and no RSST configuration has a ring over 14
(`rsst_rings`). -/
def rsstHits (f : CProg → ℕ → Bool) : List (ℕ × ℕ) :=
  (theConfigs.mapIdx fun i c => ((List.range' 5 26).filter (f c.prog)).map fun n => (i + 1, n)).flatten

theorem rsst_rings : theConfigs.all (fun c => cprsize c.prog ≤ 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Scanning all 633 RSST configurations: the n − 3 fan shape occurs exactly at RSST 2, 24, 324, 567, 622, 633,
hubs 6 to 11.** (RSST 24 is also the heptagon family at hub 5: its heptagon is the n − 3 fan's hub.) -/
theorem rsst_scan : rsstHits Fan3Shape.fan3Shape = [(2, 6), (24, 7), (324, 8), (567, 9), (622, 10), (633, 11)] := by
  decide +kernel

end FourColor
