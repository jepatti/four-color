import Fan2
import HexTail.Member
import Heptagon.Member

/-! Every check here must pass. `Tests/Wrong.lean` has the same checks with one thing changed. -/

set_option maxRecDepth 1000000
open Fam Fan2.Odd

/-- a table with one more edge from every state, and the table of the new colors that goes with it -/
def more : Sym.ST → Sym.ST
  | .nil => .nil
  | .leaf i v => .leaf i (0 :: v)
  | .node m a b => .node m (more a) (more b)
/-- the comparisons of the end piece without the first one of every letter -/
noncomputable def fewer : List TStep := script.map fun t => { t with cons := t.cons.drop 1 }

/-! the contraction is legal -/
example : (P.okX (Cut.ofPairs P 1 [(5, 11), (3, 11)])) = true := by decide +kernel

/-! the faces round the hub -/
example : (P.hubOK [0, 0, 5]) = true := by decide +kernel

/-! the faces round the hexagon -/
example : (HexTail.Even.spec.piece.hubOK [0, 0, 0, 6, 5, 5]) = true := by decide +kernel

/-! two end pieces of one family -/
example : (HexTail.Even.spec.piece.shiftOK HexTail.Odd.spec.piece (HexTail.Even.spec.piece.findShift HexTail.Odd.spec.piece)) = true := by decide +kernel

/-! every edge of the piece is compared -/
example : (P.covers script) = true := by decide +kernel

/-! the words that extend -/
example : (edgesN P.l P.a script labels colors G0) = true := by decide +kernel

/-! the words of the contracted member -/
example : (Sym.stF (Sym.kOrc3 S.V0 1 S.K all S.G0 S.hG0) V cover [0] && cover.rows.all (Sym.rowF (Sym.kOrc3 S.V0 1 S.K all S.G0 S.hG0) V cover)) = true := by decide +kernel

/-! the classes below a level -/
example : (Sym.ckAcc (steps.map Step.cls) 1 acc1) = true := by decide +kernel
