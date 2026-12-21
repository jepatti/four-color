import FourColor.Main
import FourColor.Present5
import FourColor.Present6
import FourColor.Present7
import FourColor.Present8
import FourColor.Present9
import FourColor.Present10
import FourColor.Present11

/-!
# The 616-configuration proof, conditional on the port certificates

`Reducibility` here is C-reducibility of the 601 kept port configurations (their
certificates are the port's, unchanged).  The eleven new configurations X, Y, Z, W, P164, P243, P315, P386, P475, P477, P500 and the chord-reducible G1, G2, G3, G4
are handled inside `RedpartSound` by `Hypermap.not_embed_cf…`
(Lemma A, its distance-four extension NearFour, Lemma B, and for G1, G2 the flip-then-contract chord route of `Genred.NotEmbedG`, for G3, G4 the separating-plus-merging flip route of `Genred.SepMergeCfg`).
-/

namespace FourColor
/-- The 616-configuration proof, with the 601 port certificates as the one hypothesis. -/
theorem fourColorTheorem_616_of_certs (hred : Reducibility) : FourColorTheorem :=
  fourColorTheorem_of_checks hred exclude5 exclude6 exclude7 exclude8 exclude9 exclude10 exclude11
end FourColor
