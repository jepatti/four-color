import FourColor.Main
import FourColor.Present5
import FourColor.Present6
import FourColor.Present7
import FourColor.Present8
import FourColor.Present9
import FourColor.Present10
import FourColor.Present11

/-!
# The 558-configuration proof (share rule + delete-and-refill reducers), conditional on the port certificates

558 = the 616 list minus the 58 configurations the share rule retires (exact rules of the
share558 bundle).  `Reducibility` here is C-reducibility of the 543 kept port configurations (their
certificates are the port's, unchanged).  The fifteen new configurations X, Y, Z, W, P164, P243, P315, P386,
P475, P477, P500 (Lemma A, NearFour, Lemma B), G1, G2 (flip then contract, `Genred.NotEmbedG`) and G3, G4
(separating plus merging flip, `Genred.SepMergeCfg`) are handled inside `RedpartSound`.
-/

namespace FourColor
/-- The 558-configuration proof, with the 543 port certificates as the one hypothesis. -/
theorem fourColorTheorem_558_of_certs (hred : Reducibility) : FourColorTheorem :=
  fourColorTheorem_of_checks hred exclude5 exclude6 exclude7 exclude8 exclude9 exclude10 exclude11
end FourColor
