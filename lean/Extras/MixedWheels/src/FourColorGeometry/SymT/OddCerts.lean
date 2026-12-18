import FourColorGeometry.SymT.OddC.L0
import FourColorGeometry.SymT.OddC.L1
import FourColorGeometry.SymT.OddC.L2
import FourColorGeometry.SymT.OddC.L3
import FourColorGeometry.SymT.OddC.L4
import FourColorGeometry.SymT.OddC.L5
import FourColorGeometry.SymT.OddC.L6
import FourColorGeometry.SymT.OddC.L7
import FourColorGeometry.SymT.OddC.L8
import FourColorGeometry.SymT.OddC.L9
import FourColorGeometry.SymT.OddC.L10

/-! # The eleven class certificates of the odd-hub game -/

namespace FourColor
namespace SymT
namespace Odd

noncomputable def certs : ∀ i, i < 11 → ClsCert i
  | 0, _ => OddC.C0.cert
  | 1, _ => OddC.C1.cert
  | 2, _ => OddC.C2.cert
  | 3, _ => OddC.C3.cert
  | 4, _ => OddC.C4.cert
  | 5, _ => OddC.C5.cert
  | 6, _ => OddC.C6.cert
  | 7, _ => OddC.C7.cert
  | 8, _ => OddC.C8.cert
  | 9, _ => OddC.C9.cert
  | 10, _ => OddC.C10.cert
  | _ + 11, h => absurd h (by omega)

end Odd
end SymT
end FourColor
