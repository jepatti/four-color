module

public import Fam.Shift

@[expose] public section

/-! # The same piece, read from another ring face -/

namespace Fam.Piece
open FCT FCT.Map FCT.Dred

/-- The number `a` of a piece only says where the ring faces are counted from. -/
theorem reducible_start {P Q : Piece} (hQ : Q.Ok) (h : Q = { P with a := Q.a }) {n : ℕ} (hn : 1 ≤ n) (hr : FCT.Map.Reducible (Q.conf n)) :
    FCT.Map.Reducible (P.conf n) := by
  have hm : (Q.conf n).m = (P.conf n).m := by rw [h]; rfl
  have h1 : (Q.conf n).nC = (P.conf n).nC := by rw [h]; rfl
  have h2 : (Q.conf n).eC = (P.conf n).eC := by rw [h]; rfl
  exact reducible_of_inside id ((Q.conf n).spec_of_valid (valid hQ hn)) (fun y hy => hm ▸ hy) (fun _ _ _ _ e => e)
    (fun y _ => by rw [h1]; rfl) (fun y _ _ => by rw [h2]; rfl) hr

end Fam.Piece
