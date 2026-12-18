import FourColorGeometry.Fan3.S6
import FourColorGeometry.Fan3.S7
import FourColorGeometry.Fan3.S8
import FourColorGeometry.Fan3.S9
import FourColorGeometry.Fan3.S10
import FourColorGeometry.Fan3.S11
import Mathlib.Tactic.IntervalCases

/-!
# The n − 3 fan for hub sizes 6 to 11

`cfReducible_fan3` states the reducibility of `cfFan3 n` (`Fan3/Prog.lean`) for 6 ≤ n ≤ 11 as one lemma, by cases on
`n`; each case is a kernel-checked fixed-size certificate (`Fan3/S6.lean` … `S11.lean`, planes computed by the bulk
generator while the file is elaborated). Nothing here uses the port's configuration list: the match with RSST
configurations 2, 24, 324, 567, 622, 633 is an optional cross-reference (`Fan3/RSST.lean`), not imported by the proof.
-/

namespace FourColor

/-- **The n − 3 fan is C-reducible for 6 ≤ n ≤ 11.** -/
theorem cfReducible_fan3 {n : ℕ} (h6 : 6 ≤ n) (h11 : n ≤ 11) : CfReducible (cfFan3 n) := by
  interval_cases n
  · exact Fan3S6.cred
  · exact Fan3S7.cred
  · exact Fan3S8.cred
  · exact Fan3S9.cred
  · exact Fan3S10.cred
  · exact Fan3S11.cred

end FourColor
