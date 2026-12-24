module

public import FCT.Bulk.Kit

@[expose] public section

/-!
# Counting step

A weight gives every word a number between `-2^e` and `2^e - 1`; it is stored, shifted by `2^e`, in `e + 1` bit planes, lowest first, each of
them a set of words. `Kit.count` checks for all words at once that no chain has a negative sum, and that no live word has a positive sum over
its relabelings. The words with a negative sum can then be dropped: see `CountSound`. Nothing has to be known about the weight.
-/

namespace FCT.Bulk

/-- Sum of two numbers in bit planes, with a carry -/
def addP : List Nat → List Nat → Nat → List Nat
  | p :: P, q :: Q, c => Nat.xor (Nat.xor p q) c :: addP P Q (Nat.lor (Nat.land p q) (Nat.land c (Nat.xor p q)))
  | _, _, c => [c]

/-- The highest plane -/
def topP : List Nat → Nat
  | [] => 0
  | [p] => p
  | _ :: q :: P => topP (q :: P)

/-- Compiled twin of `Tr.chk`, only used to compute values that the kernel checks again -/
def Tr.chkC : Tr → Nat → List Nat → Bool
  | nil, _, _ => true
  | leaf, S, P => Nat.beq (diff S (topP P)) 0
  | two d M d' M' c s, S, P =>
    let S' := Nat.land S (dswap (dswap S d M) d' M')
    (Nat.beq S' 0 || c.chkC S' (addP P (P.map fun X => dswap (dswap X d M) d' M') 0)) && s.chkC S P
  | one d M c s, S, P =>
    let S' := Nat.land S (dswap S d M)
    (Nat.beq S' 0 || c.chkC S' (addP P (P.map fun X => dswap X d M) 0)) && s.chkC S P

/-- Along every path: if all words of the chain are live, the sum of the weights is at least half of the range. -/
@[implemented_by Tr.chkC] def Tr.chk (t : Tr) : Nat → List Nat → Bool :=
  Tr.rec (motive := fun _ => Nat → List Nat → Bool) (fun _ _ => true) (fun S P => Nat.beq (diff S (topP P)) 0)
    (fun d M d' M' _ _ fc fs S P => and (match Nat.beq (Nat.land S (dswap (dswap S d M) d' M')) 0 with
      | true => true
      | false => fc (Nat.land S (dswap (dswap S d M) d' M')) (addP P (P.map fun X => dswap (dswap X d M) d' M') 0)) (fs S P))
    (fun d M _ _ fc fs S P => and (match Nat.beq (Nat.land S (dswap S d M)) 0 with
      | true => true
      | false => fc (Nat.land S (dswap S d M)) (addP P (P.map fun X => dswap X d M) 0)) (fs S P)) t

/-- The words of a block -/
def Blk.get (b : Blk) (X : Nat) : Nat := Nat.land (Nat.shiftRight X b.off) b.all

def chkBlks (S : Nat) (P : List Nat) : List Blk → Bool
  | [] => true
  | b :: l => and (b.t.chk (b.get S) (P.map b.get)) (chkBlks S P l)

/-- The sum of the weights of the six relabelings -/
def Kit.six (K : Kit) (P : List Nat) : List Nat :=
  let A := addP P (P.map (net K.r12)) 0
  addP (addP A (A.map (net K.r01)) 0) (A.map (net K.r02) ++ [0]) 0

/-- The counting step for words of length `n` -/
def Kit.count (K : Kit) (n : Nat) (P : List Nat) (L : Nat) : Nat :=
  let a := ones (3 ^ n)
  let X := K.six P
  match and (Nat.beq (diff (Nat.land L 1) (topP P)) 0) (and (chkBlks (net K.B L) (P.map (net K.B)) K.blks)
      (Nat.beq (Nat.land L (topP (addP X (P.map (fun _ => a) ++ [0, 0, a]) 0))) 0)) with
  | true => Nat.land L (topP (addP X (P.map (fun _ => 0) ++ [a, 0, a]) 0))
  | false => L

end FCT.Bulk
