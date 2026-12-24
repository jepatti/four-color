module

public import Mathlib.Data.List.Basic

@[expose] public section

/-! A hub whose neighbors have the sizes `w`, in order, as a line of a table of configurations -/

namespace Around

def wheel (w : List ℕ) : ℕ × List (List ℕ) :=
  let n := w.length
  let start := fun i => ((w.take i).map (· - 4)).sum
  let r := start n
  let s := fun i => r + 2 + i % n
  (r, (List.range n).map s :: w.mapIdx fun i d => (r + 1) :: s (i + n - 1) :: (List.range (d - 3)).map (fun j => (start i + j) % r + 1) ++ [s (i + 1)])

end Around
