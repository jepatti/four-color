import FourColorGeometry.TH2.T2Main

/-! # Control: the odd-hub two-hexagon wheel without its chain

`ctl_noChain`: without the chain (the ring colors at positions `2α+3` and `2α+6` may differ), the
extension used by `not_embed_two_six_odd` is not a proper coloring: wheel `6 6 5^3` (hub 5),
ring coloring `[c0, c1, c0, c1, c2, c3, c2]` (positions 3 and 6 differ).  `chk_withChain`: the
same ring coloring with position 6 recolored to `c1` is extended properly. -/

namespace FourColor.TH2
open Color StromquistPort MW

theorem ctl_noChain : (cpE (mwProg (t2Mid 0 0) false)).all (fun e =>
    gx 7 5 (fun x => [c0, c1, c0, c1, c2, c3, c2].getD x c0)
      (colU 0 (fun x => [c0, c1, c0, c1, c2, c3, c2].getD x c0)) c0 e.1 !=
    gx 7 5 (fun x => [c0, c1, c0, c1, c2, c3, c2].getD x c0)
      (colU 0 (fun x => [c0, c1, c0, c1, c2, c3, c2].getD x c0)) c0 e.2) = false := by decide +kernel

theorem chk_withChain : (cpE (mwProg (t2Mid 0 0) false)).all (fun e =>
    gx 7 5 (fun x => [c0, c1, c0, c1, c2, c3, c1].getD x c0)
      (colU 0 (fun x => [c0, c1, c0, c1, c2, c3, c1].getD x c0)) c0 e.1 !=
    gx 7 5 (fun x => [c0, c1, c0, c1, c2, c3, c1].getD x c0)
      (colU 0 (fun x => [c0, c1, c0, c1, c2, c3, c1].getD x c0)) c0 e.2) = true := by decide +kernel

end FourColor.TH2
