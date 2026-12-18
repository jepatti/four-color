import FourColorGeometry.TH.THMain

/-! # Control: the two-hexagon wheel without its satellite

`ctl_noSat`: without the satellite (the two corners of the second hexagon may differ), the
extension used by `not_embed_two_six` is not a proper coloring: wheel `6 5^3 6 5`, ring coloring
with the corners `3` and `1` (positions `5`, `7`).  `chk_withSat`: the same ring coloring with
position `7` recolored to `3` is extended properly. -/

namespace FourColor.TH
open Color StromquistPort MW

theorem ctl_noSat : (cpE (mwProg (thMid 1 0) false)).all (fun e =>
    gx 8 6 (fun x => [c0, c3, c0, c3, c0, c3, c2, c1].getD x c0)
      (colT 1 (fun x => [c0, c3, c0, c3, c0, c3, c2, c1].getD x c0)) c0 e.1 !=
    gx 8 6 (fun x => [c0, c3, c0, c3, c0, c3, c2, c1].getD x c0)
      (colT 1 (fun x => [c0, c3, c0, c3, c0, c3, c2, c1].getD x c0)) c0 e.2) = false := by decide +kernel

theorem chk_withSat : (cpE (mwProg (thMid 1 0) false)).all (fun e =>
    gx 8 6 (fun x => [c0, c3, c0, c3, c0, c3, c2, c3].getD x c0)
      (colT 1 (fun x => [c0, c3, c0, c3, c0, c3, c2, c3].getD x c0)) c0 e.1 !=
    gx 8 6 (fun x => [c0, c3, c0, c3, c0, c3, c2, c3].getD x c0)
      (colT 1 (fun x => [c0, c3, c0, c3, c0, c3, c2, c3].getD x c0)) c0 e.2) = true := by decide +kernel

end FourColor.TH
