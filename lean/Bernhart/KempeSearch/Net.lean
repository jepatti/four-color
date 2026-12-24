module

public import Std.Data.HashMap
public import Std.Data.HashSet

public section

/-!
# Automata and bit masks for the search of Kempe steps
-/

namespace KempeSearch

partial def bitsAux (m : Nat) (acc : Array Nat) : Array Nat :=
  if m == 0 then acc else
    let rest := m &&& (m - 1)
    bitsAux rest (acc.push (Nat.log2 (m ^^^ rest)))

def bitsOf (m : Nat) : Array Nat := bitsAux m #[]

partial def popcAux (m c : Nat) : Nat := if m == 0 then c else popcAux (m &&& (m - 1)) (c + 1)

def popc (m : Nat) : Nat := popcAux m 0

/-- an automaton on six letters: color `1 2 3`, plus `3` at a tagged place. `tr p e` are the successors, `rev q` the pairs (letter, predecessor) -/
structure Net where
  n : Nat
  start : Array Nat
  fin : Nat
  tr : Array (Array (Array Nat))
  rev : Array (Array (Nat × Nat))
  deriving Inhabited

def Net.ofEdges (n : Nat) (start : Array Nat) (fin : Nat) (E : Array (Nat × Nat × Nat)) : Net := Id.run do
  let mut tr := Array.replicate n (Array.replicate 7 #[])
  let mut rev : Array (Array (Nat × Nat)) := Array.replicate n #[]
  for (p, e, q) in E do
    unless tr[p]![e]!.contains q do
      tr := tr.modify p (·.modify e (·.push q)); rev := rev.modify q (·.push (e, p))
  return ⟨n, start, fin, tr.map (·.map (·.qsort (· < ·))), rev⟩

end KempeSearch
