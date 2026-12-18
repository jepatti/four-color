import FourColorGeometry.MW.MWSix

/-! Control: in the odd wheel 6^5 the last hexagon would be a spider leg next to the leg `w_0`, so the
contract is not available there (the proof needs the last face not to be a leg). -/

open FourColor.MW

theorem ctl2_odd_hexagon_wheel : (legB (List.replicate 3 true) true 4 == false) = false := by decide +kernel
