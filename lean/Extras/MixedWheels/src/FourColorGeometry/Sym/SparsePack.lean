import FourColorGeometry.Sym.Sparse
import FourColorGeometry.Sym.Pack

/-! Packed hint data for the sparse checker: `r` lists, each stored as a count field then that many fields, all of
width `b`. Untrusted data helper, nothing to prove. -/

namespace FourColor.Sym

def unpkH (b : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | r + 1, h => unpk b (h % 2 ^ b) (h >>> b) :: unpkH b r ((h >>> b) >>> ((h % 2 ^ b) * b))

end FourColor.Sym
