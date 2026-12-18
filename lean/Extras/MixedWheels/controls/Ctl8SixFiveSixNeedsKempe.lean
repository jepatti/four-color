import FourColorGeometry.Sym.G0W
import FourColorGeometry.Sym.W656Cover

/-! # Control: the wheel `6 5 6 5^(2k)` needs Kempe changes

Hub 7 (`k = 2`), ring words in the frame order of `TH3` (from the foot `c_5`).  `ctl_bad_not_ext`: the
contract word `0 3 0 3 0 3 0 2 3` is not accepted by the extension automaton `G0W.V0` (it does not extend
to the wheel without a Kempe change), although it is a word of the contract automaton `VallJ`
(`chk_bad_in_vall`), so `W656All.H` covers it through the Kempe classes.  `chk_good_ext`: the contract
word `0 3 0 3 0 3 0 1 2` extends directly.  (Of the 162 contract words of length 9, 24 do not extend:
`2^k = 4` up to renaming the three nonzero colors.) -/

set_option maxRecDepth 100000

namespace FourColor.Sym.Ctl8
open FourColor Color FourColor.Sym

/-- acceptance by subset simulation -/
def accB (V : VA) (w : List Color) : Bool :=
  (w.foldl (fun (S : List ℕ) c => ((V.E.filter (fun e => S.contains e.1 && e.2.1 == c)).map (·.2.2)).eraseDups)
    V.st).any (fun s => V.acc.contains s)

theorem ctl_bad_not_ext : accB G0W.V0 [c0, c3, c0, c3, c0, c3, c0, c2, c3] = false := by decide

theorem chk_bad_in_vall : accB W656Cover.VallJ [c0, c3, c0, c3, c0, c3, c0, c2, c3] = true := by decide +kernel

theorem chk_good_ext : accB G0W.V0 [c0, c3, c0, c3, c0, c3, c0, c1, c2] = true := by decide +kernel

end FourColor.Sym.Ctl8
