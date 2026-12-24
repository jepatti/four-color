module

public import FCT.Bulk.Core

@[expose] public section

/-!
# The kit of a ring size

Everything a round needs, with all masks written out as numbers: the network to stacked coordinates and back, the three relabelings and,
for each block, the tree of pairs. A round then is a straight run of big-number operations.
-/

namespace FCT.Bulk

/-- A tree of pairs with the swap masks written out; `one` is a pair whose second edge is the closing one. -/
inductive Tr
  | nil
  | leaf
  | two (d M d' M' : Nat) (c s : Tr)
  | one (d M : Nat) (c s : Tr)

/-- Apply `f` unless the set is empty. -/
def cut (f : Nat → Nat) (S : Nat) : Nat := match Nat.beq S 0 with
  | true => 0
  | false => f S

/-- Compiled twin of `Tr.run`, only used to compute values that the kernel checks again -/
def Tr.runC : Tr → Nat → Nat
  | nil, _ => 0
  | leaf, S => S
  | two d M d' M' c s, S => Nat.lor (cut c.runC (Nat.land S (dswap (dswap S d M) d' M'))) (s.runC S)
  | one d M c s, S => Nat.lor (cut c.runC (Nat.land S (dswap S d M))) (s.runC S)

/-- The words of `S` that some path of the tree keeps in `S` -/
@[implemented_by Tr.runC] def Tr.run (t : Tr) : Nat → Nat :=
  Tr.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun S => S)
    (fun d M d' M' _ _ fc fs S => Nat.lor (cut fc (Nat.land S (dswap (dswap S d M) d' M'))) (fs S))
    (fun d M _ _ fc fs S => Nat.lor (cut fc (Nat.land S (dswap S d M))) (fs S)) t

/-- A block: position, size mask, tree -/
structure Blk where
  off : Nat
  all : Nat
  t : Tr

/-- The removed words of a block -/
def Blk.run (b : Blk) (X : Nat) : Nat :=
  cut (fun Y => Nat.shiftLeft (diff Y (b.t.run Y)) b.off) (Nat.land (Nat.shiftRight X b.off) b.all)

def remC (X : Nat) : List Blk → Nat
  | [] => 0
  | b :: l => Nat.lor (remC X l) (b.run X)

@[implemented_by remC] def rem (X : Nat) (l : List Blk) : Nat := List.rec (motive := fun _ => Nat) 0 (fun b _ r => Nat.lor r (b.run X)) l

structure Kit where
  B : List (Nat × Nat)
  B' : List (Nat × Nat)
  r12 : List (Nat × Nat)
  r01 : List (Nat × Nat)
  r02 : List (Nat × Nat)
  blks : List Blk

/-- One round -/
def Kit.round (K : Kit) (L : Nat) : Nat :=
  let R := net K.B' (rem (net K.B L) K.blks)
  let Y := Nat.lor R (net K.r12 R)
  diff L (Nat.lor (Nat.lor Y (net K.r01 Y)) (net K.r02 Y))

end FCT.Bulk
