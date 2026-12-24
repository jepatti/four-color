import F21.Member
import F324.Member
import F326.Spec
import HexFan

/-! Every check here must fail: each is a check of `Tests/Right.lean` with one thing changed. -/

set_option maxRecDepth 1000000
open Fam

/-! a pentagon where a hexagon is -/
example : (F21.six.aroundOK 10 [0, 0, 0, 6, 5, 5]) = true := by decide +kernel

/-! the same for all large members -/
example : (F21.Even.spec.piece.walkOK 6 [Piece.niS F21.Even.spec.piece.a0] [(0, 4, [none, some 6, some 6, some 6, some 5, some 5])]) = true := by decide +kernel

/-! the pieces of two families -/
example : F324.Odd.spec.piece = { F21.Even.spec.piece with a := F324.Odd.spec.piece.a } := by decide +kernel

/-! the summaries of another step -/
example : (HexFan.Even.d0).items HexFan.Even.T1a = true := by decide +kernel

/-! the classes of the later steps left out -/
example : (Sym.ETree.all (Sym.rowG (Sym.kOrc3 HexFan.Even.S.V0 1 HexFan.Even.S.K HexFan.Even.acc1 HexFan.Even.S.G0 HexFan.Even.S.hG0) HexFan.Even.V.acc HexFan.Even.VF HexFan.Even.cover) HexFan.Even.coverbb) = true := by
  decide +kernel

/-! the search stops: an illegal merge, a wrong number of exact letters, a configuration that is not reducible -/
namespace A
def spec : Spec := { HexFan.Even.spec with merge := [(7, 16), (15, 16), (8, 16)] }
big_data
end A
namespace B
def spec : Spec := { F326.Odd.spec with merge := [] }
big_data
end B
/-- a single hexagon -/
def one : FCT.Dred.Conf := closed 6 [.H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .Y]
closed_reduce one
