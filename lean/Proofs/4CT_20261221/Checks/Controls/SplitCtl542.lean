import FourColor.Present10Chk10
/-! Negative controls for checkpoint splitting (Split1 + SplitChk).
Each `= false` theorem MUST compile: the kernel rejects a mutated split. -/
namespace FourColor
open FastHub
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev ctlP : Part := hubcapRot 10 6 p10_325
abbrev ctlS : Sorts := (⟨(sortB fK10.lw (codeQ 10 ctlP) fsrc10), (sortB fK10.lw (rotB 10 (hubSubn 10 9 6) (codeQ 10 ctlP)) fsrc10), (sortB fK10.lw (codeQ 10 ctlP) ftgt10), (sortB fK10.lw (rotB 10 (hubSubn 10 9 6) (codeQ 10 ctlP)) ftgt10)⟩)

/-- A group checked against a redpart oracle that accepts nothing fails. -/
theorem splitCtl_badRed : grp2 10 fK10 (fun _ _ => false) ctlP (ctlP.rot (hubSubn 10 9 6)) (codeQ 10 ctlP) (rotB 10 (hubSubn 10 9 6) (codeQ 10 ctlP)) (hubSubn 10 9 6) ctlS 9 4 38 = false := by decide +kernel

/-- Dropping the last group (range 0..42 instead of the full sides) fails the length side condition. -/
theorem splitCtl_dropGroup : (ctlS.a3.st.length + ctlS.a4.st.length == 42) = false := by decide +kernel

/-- A wrong `nt` (3 instead of 9) for group 2 fails. -/
theorem splitCtl_badNt : grp2 10 fK10 (fun q _ => theRedpart q) ctlP (ctlP.rot (hubSubn 10 9 6)) (codeQ 10 ctlP) (rotB 10 (hubSubn 10 9 6) (codeQ 10 ctlP)) (hubSubn 10 9 6) ctlS 3 4 38 = false := by decide +kernel
end FourColor
