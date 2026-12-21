import FourColor.Count.Piece186
import FourColor.Kept
import FourColor.RedpartSound

/-! # Block-count controls of the 542 list (each must evaluate to `false`) -/

example : FourColor.keptConfigs.length = 542 := by decide +kernel

namespace FourColor.Count

set_option maxRecDepth 100000 in
/-- Dropping the first weight of idx 553 breaks an orbit check. -/
example : Piece553.gblk57.all (fun p => (gramsFrom 11 p).all (orbPred 11 Piece553.ktP
    (WTree.ofData 11 (unpackW 22 Piece553.wbits Piece553.wcount Piece553.wpacked).tail).get)) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Dropping the first weight of the hub 7 piece breaks a class check. -/
example : Piece1014.tblk2.all (fun p => (tracesFrom 9 p).all (clsPred Piece1014.ktP Piece1014.cctP
    (WTree.ofData 10 (unpackW 20 Piece1014.wbits Piece1014.wcount Piece1014.wpacked).tail).get)) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Dropping the first weight of idx 465 breaks a class check. -/
example : Piece465.tblk48.all (fun p => (tracesFrom 11 p).all (clsPred Piece465.ktP Piece465.cctP
    (WTree.ofData 12 (unpackW 24 Piece465.wbits Piece465.wcount Piece465.wpacked).tail).get)) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The bulk known mask alone does not cover every trace: the tree of open traces matters. -/
example : Piece553.tblk0.all (fun p => (tracesFrom 10 p).all (covPred Piece553.bm .empty Piece553.bKM)) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The bulk known mask of P186 alone does not cover every trace. -/
example : Piece186.tblk0.all (fun p => (tracesFrom 11 p).all (covPred Piece186.bm .empty Piece186.bKM)) = false := by
  decide +kernel

end FourColor.Count
