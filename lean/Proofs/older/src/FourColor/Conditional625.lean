import FourColor.Main
import FourColor.Present5
import FourColor.Present6
import FourColor.Present7
import FourColor.Present8
import FourColor.Present9
import FourColor.Present10
import FourColor.Present11

/-!
# The 625-configuration proof, conditional on the port certificates

`Reducibility` here is C-reducibility of the 614 kept port configurations (their
certificates are the port's, unchanged).  The eleven new configurations X, Y, Z, W and P164, P243, P315, P386, P475, P477, P500
are handled inside `RedpartSound` by `Hypermap.not_embed_cf…`
(Lemma A, its distance-four extension NearFour, and Lemma B).
-/

namespace FourColor
/-- The 625-configuration proof, with the 614 port certificates as the one hypothesis. -/
theorem fourColorTheorem_625_of_certs (hred : Reducibility) : FourColorTheorem :=
  fourColorTheorem_of_checks hred exclude5 exclude6 exclude7 exclude8 exclude9 exclude10 exclude11
end FourColor
