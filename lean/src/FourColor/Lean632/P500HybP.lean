import FourColor.Lean632.P500HybD

/-!
# Configuration 1: the residual pieces

-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor
namespace Bulk
namespace P500Hyb

open FourColor.Masks

theorem hRP_0 : (resPieces E (pieceCount dm)).getD 0 [] = RP.getD 0 [] := by
  decide +kernel

theorem hRP_1 : (resPieces E (pieceCount dm)).getD 1 [] = RP.getD 1 [] := by
  decide +kernel

theorem hRP_2 : (resPieces E (pieceCount dm)).getD 2 [] = RP.getD 2 [] := by
  decide +kernel

theorem hRP_3 : (resPieces E (pieceCount dm)).getD 3 [] = RP.getD 3 [] := by
  decide +kernel

theorem hRP_4 : (resPieces E (pieceCount dm)).getD 4 [] = RP.getD 4 [] := by
  decide +kernel

theorem hRP_5 : (resPieces E (pieceCount dm)).getD 5 [] = RP.getD 5 [] := by
  decide +kernel

theorem hRP_6 : (resPieces E (pieceCount dm)).getD 6 [] = RP.getD 6 [] := by
  decide +kernel

theorem hRP_7 : (resPieces E (pieceCount dm)).getD 7 [] = RP.getD 7 [] := by
  decide +kernel

theorem hRP_8 : (resPieces E (pieceCount dm)).getD 8 [] = RP.getD 8 [] := by
  decide +kernel

theorem hRP_9 : (resPieces E (pieceCount dm)).getD 9 [] = RP.getD 9 [] := by
  decide +kernel

theorem hRP_10 : (resPieces E (pieceCount dm)).getD 10 [] = RP.getD 10 [] := by
  decide +kernel

theorem hRP_11 : (resPieces E (pieceCount dm)).getD 11 [] = RP.getD 11 [] := by
  decide +kernel

theorem hRP_12 : (resPieces E (pieceCount dm)).getD 12 [] = RP.getD 12 [] := by
  decide +kernel

theorem hRP_13 : (resPieces E (pieceCount dm)).getD 13 [] = RP.getD 13 [] := by
  decide +kernel

theorem hRP_14 : (resPieces E (pieceCount dm)).getD 14 [] = RP.getD 14 [] := by
  decide +kernel

theorem hRP_15 : (resPieces E (pieceCount dm)).getD 15 [] = RP.getD 15 [] := by
  decide +kernel

theorem hRP_16 : (resPieces E (pieceCount dm)).getD 16 [] = RP.getD 16 [] := by
  decide +kernel

theorem hRP_17 : (resPieces E (pieceCount dm)).getD 17 [] = RP.getD 17 [] := by
  decide +kernel

theorem hRP_18 : (resPieces E (pieceCount dm)).getD 18 [] = RP.getD 18 [] := by
  decide +kernel

theorem hRP_19 : (resPieces E (pieceCount dm)).getD 19 [] = RP.getD 19 [] := by
  decide +kernel

theorem hRP_20 : (resPieces E (pieceCount dm)).getD 20 [] = RP.getD 20 [] := by
  decide +kernel

theorem hRP_21 : (resPieces E (pieceCount dm)).getD 21 [] = RP.getD 21 [] := by
  decide +kernel

theorem hRP_22 : (resPieces E (pieceCount dm)).getD 22 [] = RP.getD 22 [] := by
  decide +kernel

theorem hRP_23 : (resPieces E (pieceCount dm)).getD 23 [] = RP.getD 23 [] := by
  decide +kernel

theorem hRP_24 : (resPieces E (pieceCount dm)).getD 24 [] = RP.getD 24 [] := by
  decide +kernel

end P500Hyb
end Bulk
end FourColor
