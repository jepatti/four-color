import Fan2
import Fan3.Spec
import HexTail.Member
import Heptagon.Member

/-! Every check here must fail: each is a check of `Tests/Right.lean` with one thing changed. -/

set_option maxRecDepth 1000000
open Fam Fan2.Odd

/-- a table with one more edge from every state, and the table of the new colors that goes with it -/
def more : Sym.ST → Sym.ST
  | .nil => .nil
  | .leaf i v => .leaf i (0 :: v)
  | .node m a b => .node m (more a) (more b)
/-- the comparisons of the end piece without the first one of every letter -/
noncomputable def fewer : List TStep := script.map fun t => { t with cons := t.cons.drop 1 }

/-! two merged pairs in one triangle -/
example : (P.okX (Cut.ofPairs P 1 [(5, 11), (4, 11)])) = true := by decide +kernel

/-! a ring face too many -/
example : (P.hubOK [0, 0, 0]) = true := by decide +kernel

/-! a pentagon where the hexagon is -/
example : (HexTail.Even.spec.piece.hubOK [0, 0, 0, 5, 5, 5]) = true := by decide +kernel

/-! end pieces of two families -/
example : (HexTail.Even.spec.piece.shiftOK Heptagon.Even.spec.piece (HexTail.Even.spec.piece.findShift Heptagon.Even.spec.piece)) = true := by decide +kernel

/-! comparisons left out -/
example : (P.covers fewer) = true := by decide +kernel

/-! words that need not extend -/
example : (edgesN P.l P.a script labels (more colors) (more G0)) = true := by decide +kernel

/-! the last classes left out -/
example : (Sym.stF (Sym.kOrc3 S.V0 1 S.K acc1 S.G0 S.hG0) V cover [0] && cover.rows.all (Sym.rowF (Sym.kOrc3 S.V0 1 S.K acc1 S.G0 S.hG0) V cover)) = true := by decide +kernel

/-! the first class left out -/
example : (Sym.ckAcc ((steps.drop 1).map Step.cls) 1 acc1) = true := by decide +kernel

/-! the search stops: an illegal merge, a wrong number of exact letters, a contraction that is not enough -/
namespace A
def spec : Spec := { Fan2.Odd.spec with merge := [(5, 11), (4, 11)] }
half_data
end A
namespace B
def spec : Spec := { Fan2.Odd.spec with hd := 0 }
half_data
end B
namespace C
def spec : Spec := { Fan3.Even.spec with merge := [] }
half_data
end C
