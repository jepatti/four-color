import FourColor.Lean632.P500HybP

/-!
# Configuration 1: the residual pieces, assembled

-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor
namespace Bulk
namespace P500Hyb

open FourColor.Masks

theorem hRP : resPieces E (pieceCount dm) = RP :=
  list_eq_of_getD [] _ _ 25 ((length_resPieces E _).trans (by decide)) rfl (by
    intro c hc
    match c, hc with
    | 0, _ => exact hRP_0
    | 1, _ => exact hRP_1
    | 2, _ => exact hRP_2
    | 3, _ => exact hRP_3
    | 4, _ => exact hRP_4
    | 5, _ => exact hRP_5
    | 6, _ => exact hRP_6
    | 7, _ => exact hRP_7
    | 8, _ => exact hRP_8
    | 9, _ => exact hRP_9
    | 10, _ => exact hRP_10
    | 11, _ => exact hRP_11
    | 12, _ => exact hRP_12
    | 13, _ => exact hRP_13
    | 14, _ => exact hRP_14
    | 15, _ => exact hRP_15
    | 16, _ => exact hRP_16
    | 17, _ => exact hRP_17
    | 18, _ => exact hRP_18
    | 19, _ => exact hRP_19
    | 20, _ => exact hRP_20
    | 21, _ => exact hRP_21
    | 22, _ => exact hRP_22
    | 23, _ => exact hRP_23
    | 24, _ => exact hRP_24
    | c + 25, h => exact absurd h (by omega))

end P500Hyb
end Bulk
end FourColor
