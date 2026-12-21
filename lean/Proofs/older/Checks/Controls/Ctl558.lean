import FourColor.FastHub.Rules7
import FourColor.FastHub.Rules8
import FourColor.HubFact
import FourColor.Present7Defs
import FourColor.Present7HQ1
import FourColor.Present7HQ10
import FourColor.Present7HQ11
import FourColor.Present7HQ12
import FourColor.Present7HQ13
import FourColor.Present7HQ14
import FourColor.Present7HQ15
import FourColor.Present7HQ16
import FourColor.Present7HQ17
import FourColor.Present7HQ18
import FourColor.Present7HQ19
import FourColor.Present7HQ2
import FourColor.Present7HQ3
import FourColor.Present7HQ4
import FourColor.Present7HQ5
import FourColor.Present7HQ6
import FourColor.Present7HQ7
import FourColor.Present7HQ8
import FourColor.Present7HQ9
import FourColor.Present8Defs
import FourColor.Present8HQ1
import FourColor.Present8HQ2
import FourColor.Present8HQ3
import FourColor.Present8HQ4

/-! # Negative controls for the static 558 share-rule checks

Each `_pos` theorem is a hub 7/8 spoke bound exactly as the proof states it (`= true`). Each `_tight` theorem takes the
bound the proof uses for a check and lowers it by one: the packed checker `fast1` (through which every hub 7/8 check is
proved) must say `false`, kernel-checked, so the checker is not constantly `true` and the bounds are tight.
`ctl7_0_tight_ref` repeats one of them on the reference checker `checkDbound2`. -/

set_option Elab.async false
namespace FourColor
open FastHub

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- the bound the proof uses holds -/
theorem ctl7_0_pos :
    checkDbound2 theRedpart rf7
      (hubcapRot 7 1 hq7_8) 5 = true :=
  fast1_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- the bound the proof uses, lowered by one, is rejected by the packed checker -/
theorem ctl7_0_tight :
    fast1 7 fK7 (fun q _ => theRedpart q) ftgt7 fsrc7 (hubcapRot 7 1 hq7_8) 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- the same lowered bound on the reference checker `checkDbound2` itself -/
theorem ctl7_0_tight_ref :
    checkDbound2 theRedpart rf7 (hubcapRot 7 1 hq7_8) 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- the bound the proof uses, lowered by one, is rejected by the packed checker -/
theorem ctl7_1_tight :
    fast1 7 fK7 (fun q _ => theRedpart q) ftgt7 fsrc7 (hubcapRot 7 3 hq7_0) (-3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- the bound the proof uses, lowered by one, is rejected by the packed checker -/
theorem ctl7_2_tight :
    fast1 7 fK7 (fun q _ => theRedpart q) ftgt7 fsrc7 (hubcapRot 7 4 hq7_0) (-1) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- the bound the proof uses holds -/
theorem ctl8_2_pos :
    checkDbound2 theRedpart rf8
      (hubcapRot 8 4 hq8_3) 3 = true :=
  fast1_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- the bound the proof uses, lowered by one, is rejected by the packed checker -/
theorem ctl8_2_tight :
    fast1 8 fK8 (fun q _ => theRedpart q) ftgt8 fsrc8 (hubcapRot 8 4 hq8_3) 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- the bound the proof uses, lowered by one, is rejected by the packed checker -/
theorem ctl8_4_tight :
    fast1 8 fK8 (fun q _ => theRedpart q) ftgt8 fsrc8 (hubcapRot 8 6 hq8_8) 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- the bound the proof uses, lowered by one, is rejected by the packed checker -/
theorem ctl8_5_tight :
    fast1 8 fK8 (fun q _ => theRedpart q) ftgt8 fsrc8 (hubcapRot 8 2 hq8_11) (-1) = false := by decide +kernel

end FourColor
