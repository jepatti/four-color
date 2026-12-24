import Bernhart
import KempeSearch
import Bernhart.Cmd
import Bernhart.TableCmd

/-! Every check here must fail: each is a check of the proofs with one thing changed. -/

open Fam Fam.Color KempeSearch

namespace Bernhart

/-! ### The classes: the certificate of a step is changed after the search -/

/-! one closed pair less -/
namespace w1
class_wrong oneHex 1 lands [0] spoil 1
end w1
/-! a pair of an atom too many -/
namespace w2
class_wrong oneHex 1 lands [0] spoil 2
end w2
/-! an entry of a relation too many -/
namespace w3
class_wrong oneHex 1 lands [0] spoil 3
end w3
/-! an entry of a letter less -/
namespace w4
class_wrong oneHex 1 lands [0] spoil 4
end w4
/-! class 1 without the class where it lands -/
namespace w5
class_wrong oneHex 1 lands [] spoil 0
end w5

/-! ### The tables -/

/-! the first row without its first answer -/
example : rowsOK R113.gd R113.act R113.n R113.N R113.T 0 (R113.b0.map fun r => (r.1.map fun x => (x.1 / 2, x.2 / 2), r.2.tail)) = true := by decide +kernel
/-! every reference one row too far -/
example : rowsOK R113.gd R113.act R113.n R113.N (fun i => R113.T (i + 1)) 0 R113.b0 = true := by decide +kernel
/-! the hub with another color -/
example : rowsOK (fun w => R113.gd (w + 1)) R113.act R113.n R113.N R113.T 0 R113.b0 = true := by decide +kernel
/-! seven hexagons without the turns of the ring -/
example : rowsOK Hex7.gd (fun _ t => t) Hex7.n Hex7.N Hex7.T 0 Hex7.b0 = true := by decide +kernel
/-! the last ring coloring of seven hexagons extends by itself -/
example : lookB Hex7.gd Hex7.n 0 Hex7.T Hex7.ws (List.replicate 14 c1) = true := by decide +kernel

/-! ### The contractions -/

/-! two legs next to each other -/
example : go (false, false) [⟨true, true, true, false⟩, ⟨false, true, false, false⟩, ⟨false, false, false, false⟩] = some (false, false) := by decide
/-! two feet next to each other -/
example : go (false, false) [⟨true, true, true, true⟩, ⟨false, false, false, false⟩, ⟨false, false, false, false⟩] = some (false, false) := by decide
/-! a foot that touches no leg -/
example : go (false, false) [⟨true, true, false, false⟩, ⟨false, false, false, false⟩, ⟨false, false, true, false⟩] = some (false, false) := by decide
/-! an even number of hexagons in the row of `one_hexagon` -/
example : go (true, false) ([⟨false, false, true, false⟩, ⟨true, true, false, true⟩, ⟨false, false, false, false⟩] ++ stretch false [true, true]) = some (true, false) := by decide

end Bernhart
