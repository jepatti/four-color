import FourColorGeometry.Sym.Cover

/-! Packed certificate data: a list of `c` numbers stored as one number in fields of width `b` (elaborates much faster
than a list literal; unpacked by the kernel only where a check needs it). Pure data helper, nothing to prove. -/

namespace FourColor.Sym

def unpk (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | c + 1, h => h % 2 ^ b :: unpk b c (h >>> b)

end FourColor.Sym
