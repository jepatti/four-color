import FourColor.Main
import FourColor.Present5
import FourColor.Present6
import FourColor.Present7
import FourColor.Present8
import FourColor.Present9
import FourColor.Present10
import FourColor.Present11

/-!
# The 542-configuration proof (share rule + delete-and-refill reducers), conditional on the port certificates

542 = the 558 share-rule list with four block-count reducible pieces (`Count.Piece1014`, `Count.Piece553`,
`Count.Piece465`, `Count.Piece186`) in place of the 20 port configurations that contain them.  `Reducibility` here is
C-reducibility of the 523 kept port configurations (their certificates are the port's, unchanged).  The fifteen new configurations X, Y, Z, W, P164, P243, P315, P386,
P475, P477, P500 (Lemma A, NearFour, Lemma B), G1, G2 (flip then contract, `Genred.NotEmbedG`) and G3, G4
(separating plus merging flip, `Genred.SepMergeCfg`) and the four pieces (block counts) are handled inside `RedpartSound`.
-/

namespace FourColor
/-- The 542-configuration proof, with the 523 port certificates as the one hypothesis. -/
theorem fourColorTheorem_542_of_certs (hred : Reducibility) : FourColorTheorem :=
  fourColorTheorem_of_checks hred exclude5 exclude6 exclude7 exclude8 exclude9 exclude10 exclude11
end FourColor
