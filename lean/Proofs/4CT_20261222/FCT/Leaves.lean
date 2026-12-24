module

public import FCT.Configs.Faces

public section

/-!
# Faces with two, three or four sides are reducible

A single face with its ring is a configuration (`faceConf`). The words that do not extend to the face are removed one by one, in
increasing order, each by one color swap.
-/
namespace FCT.Leaves
open FCT.Dred FCT.Configs

/-- the proper words that do not extend, as a set -/
def bad (C : Conf) : ℕ := (List.range (4 ^ C.k)).foldl (fun b t =>
  bif properV C.k (dec C.k t) && !C.goodV (dec C.k t) then Nat.lor b (Nat.shiftLeft 1 t) else b) 0

/-- the same set as a list -/
def words (C : Conf) : List ℕ := (List.range (4 ^ C.k)).filter (Nat.testBit (bad C))

theorem dred_of (C : Conf) (h : initChunk C (bad C) 0 (4 ^ C.k) = true) (h' : stepsOK C.k (bad C) (words C) 0 = true) : DRed C :=
  ⟨_, h, fun _ hK hlen h0 => inv_zero (stepsOK_inv hK hlen _ _ _ h' h0)⟩

theorem face2 : DRed (faceConf 2) := dred_of _ (by decide +kernel) (by decide +kernel)
theorem face3 : DRed (faceConf 3) := dred_of _ (by decide +kernel) (by decide +kernel)
theorem face4 : DRed (faceConf 4) := dred_of _ (by decide +kernel) (by decide +kernel)

end FCT.Leaves
