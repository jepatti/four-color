import F21.Member
import F324.Member
import HexFan

/-! Every check here must pass. `Tests/Wrong.lean` has the same checks with one thing changed. -/

set_option maxRecDepth 1000000
open Fam

/-! what lies round the faces of a member -/
example : (F21.six.aroundOK 10 [0, 0, 0, 6, 6, 5]) = true := by decide +kernel

/-! what lies round the faces of all large members -/
example : (F21.Even.spec.piece.walkOK 6 [Piece.niS F21.Even.spec.piece.a0] [(0, 4, [none, some 6, some 6, some 6, some 6, some 5])]) = true := by decide +kernel

/-! one piece, its ring faces counted from another one -/
example : F21.Odd.spec.piece = { F21.Even.spec.piece with a := F21.Odd.spec.piece.a } := by decide +kernel

/-! the summaries of a step -/
example : (HexFan.Even.d0).items HexFan.Even.T0a = true := HexFan.Even.itemsT0a

/-! a part of the table that covers the words of the contracted member -/
example : (Sym.ETree.all (Sym.rowG (Sym.kOrc3 HexFan.Even.S.V0 1 HexFan.Even.S.K HexFan.Even.all HexFan.Even.S.G0 HexFan.Even.S.hG0) HexFan.Even.V.acc HexFan.Even.VF HexFan.Even.cover) HexFan.Even.coverbb) = true := by
  decide +kernel
