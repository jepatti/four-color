module

public import Search

public section

/-!
# The classes for a hub of odd degree with one pentagon and hexagons round it

A ring word is `(x y)^m a`: for each of the `m` hexagons the ring face `x` where it begins and its own ring face `y`, then the ring face `a`
where the pentagon begins. Here `m` is even. After the contraction every `x` is `0`, and `a` is `1` up to renaming.

Eleven classes in four rounds repair all these words. A class is given by an automaton that reads one block `x y` at a time; the last
letter `a = 1` follows a state in which the class accepts. Nothing here is trusted: the kernel checks the steps made from these classes.
-/

namespace Gen.OddWheel
open Search

/-- the steps of a class: state, `x`, `y`, next state; and the states that accept -/
structure Cls where
  step : Nat → Nat → Nat → Option Nat
  acc : Nat → Bool
deriving Inhabited

/-! ### The words of the contracted map, by the runs of the letters `y`
A state counts the blocks (up to 5, then 4 and 5 in turn) and holds the shape of the letters `y` so far: nothing; `1^j`; `1^j v^k`; or
something else. The numbers `j` and `k` are kept up to 2 or 3 and then by parity. -/

def shape (v k j : Nat) : Nat := 5 + (v - 2) + 2 * (k - 1) + 8 * j
def grow (k : Nat) : Nat := if k == 4 then 3 else k + 1

/-- shapes: 0 nothing, 1 `1`, 2 `1^j` with `j ≥ 3` odd, 3 `1^j` with `j` even, 4 other, then `1^j v^k` with `j` odd -/
def nextShape (d y : Nat) : Nat :=
  if d == 0 then (if y == 1 then 1 else 4)
  else if d == 1 || d == 2 then (if y == 1 then 3 else shape y 1 (d - 1))
  else if d == 3 then (if y == 1 then 2 else 4)
  else if d == 4 then 4
  else
    let e := d - 5
    if y == 2 + e % 2 then shape y (grow (1 + e / 2 % 4)) (e / 8) else 4

/-- the words with corners `0` whose shape is accepted by `ok v k j` (`j` is 1 when there are three or more letters `1`), or, for `any`, by
no shape at all -/
def runs (any : Bool) (ok : Nat → Nat → Nat → Bool) : Cls where
  step q x y := if x != 0 || y == 0 then none else some ((if q % 6 < 5 then q % 6 + 1 else 4) + 6 * nextShape (q / 6) y)
  acc q := q % 6 == 4 &&
    (let d := q / 6; if d < 5 then any else let e := d - 5; ok (2 + e % 2) (1 + e / 2 % 4) (e / 8))

/-! ### The classes to land in -/

/-- `0 f, 0 3, (1 3, 1 3)⁺` -/
def zigzag (f : Nat) : Cls where
  step q x y := match q, x, y with
    | 0, 0, _ => if y == f then some 1 else none
    | 1, 0, 3 => some 2
    | 2, 1, 3 | 4, 1, 3 => some 3
    | 3, 1, 3 => some 4
    | _, _, _ => none
  acc q := q == 4

/-- corners `0 2 2 …`, letters `1^j` with `j ≥ 3` odd and then an odd number, 3 or more, of letters `0` and `3`, which another automaton reads -/
def tail (s0 : Nat) (next : Nat → Nat → Nat) (ok : Nat → Bool) : Cls where
  step q x y :=
    if x != (if q == 0 then 0 else 2) then none
    else if q < 4 && y == 1 then some (if q < 3 then q + 1 else 2)
    else if (q < 3 || y == 1 || y == 2) then none
    else
      let k := if q < 4 then 0 else 1 + (q - 4) % 3
      let s := if q < 4 then s0 else (q - 4) / 3
      some (4 + ((if k < 3 then k + 1 else 2) - 1) + 3 * next s y)
  acc q := 4 ≤ q && (q - 4) % 3 == 2 && ok ((q - 4) / 3)

/-- the first round: a small automaton found by search -/
def firstNext (s y : Nat) : Nat :=
  (if y == 0 then #[7, 9, 7, 5, 8, 8, 8, 2, 8, 7] else #[1, 4, 6, 7, 7, 3, 6, 4, 6, 3])[s]!
def firstOk (s : Nat) : Bool := [0, 1, 4, 5, 6, 9].contains s

/-- first and last letter (1 for `0`, 2 for `3`), and whether every run of letters is odd -/
def ends (s y : Nat) : Nat := let y := if y == 0 then 1 else 2; (if s % 3 == 0 then y else s % 3) + 3 * y
def oddRuns (s y : Nat) : Nat :=
  let y := if y == 0 then 1 else 2
  if s == 0 then (if y == 2 then 3 else 1)
  else if s == 1 then 1
  else if s == 2 || s == 3 then (if y == 2 then 5 - s else if s == 3 then 5 else 1)
  else
    let v := 1 + (s - 4) / 2; let par := (s - 4) % 2
    if y == v then 4 + 2 * (v - 1) + (1 - par) else if par == 0 then 4 + 2 * (y - 1) + 1 else 1
def both (s y : Nat) : Nat := ends (s % 9) y + 9 * oddRuns (s / 9) y

/-- corners `0 2 2 …`; zones of letters `1` and `3`, and of letters `0`, in turn -/
def zones : Cls where
  step q x y :=
    if q == 0 then (if x == 0 && y == 3 then some 1 else none)
    else if x != 2 then none
    else
      let u := y == 1 || y == 3
      if q ≤ 5 then (if u then some (if q == 5 then 4 else q + 1) else if y == 0 && q == 4 then some 7 else none)
      else if q ≤ 7 then (if y == 0 then some (13 - q) else if u && q == 6 then some 9 else none)
      else (if u then some (17 - q) else if y == 0 && q == 8 then some 7 else none)
  acc q := q == 6

/-- a class with its level, its split and the classes it lands in -/
structure Entry where
  c : Cls
  level : Nat
  split : Nat
  lands : List Nat
deriving Inhabited

def table : Array Entry := #[
  ⟨runs true fun _ k _ => k == 2 || k == 4, 0, 0, []⟩,
  ⟨runs false fun v k _ => v == 3 && k == 1, 0, 1, []⟩,
  ⟨zigzag 3, 0, 0, []⟩,
  ⟨tail 0 firstNext firstOk, 0, 1, []⟩,
  ⟨zones, 0, 2, []⟩,
  ⟨zigzag 1, 1, 1, [2]⟩,
  ⟨tail 0 both fun s => s % 9 == 5 && s / 9 != 4, 1, 2, [3]⟩,
  ⟨tail 0 both fun s => s % 9 == 5 && s / 9 == 4, 1, 1, [4]⟩,
  ⟨runs false fun v k j => v == 3 && k == 3 && j == 0, 2, 0, [5]⟩,
  ⟨tail 0 (fun s y => if s == 1 || y == 0 then 1 else 0) (· == 0), 2, 2, [6, 7]⟩,
  ⟨runs false fun v k j => v == 3 && k == 3 && j == 1, 3, 1, [9]⟩]

/-- the automaton of a class; a state is a state of the class and the letter `x` of a block that has begun -/
def nfa (c : Cls) : NFA (Nat × Nat) := NFA.build #[(0, 4)]
  (fun (q, x) a =>
    if q == 1000 then #[]
    else if x == 4 then #[(q, a)] ++ if a == 1 && c.acc q then #[(1000, 0)] else #[]
    else ((c.step q x a).map (·, 4)).toArray)
  (·.1 == 1000)

/-- the classes as the search library wants them: the name of a class is its number -/
def joints : Array Joint :=
  let win := fun (i : Nat) => let e := table[i]!; (⟨toString i, #[], e.level, e.split, 1⟩ : Win)
  (Array.range table.size).map fun i => ⟨win i, table[i]!.lands.toArray.map win⟩
def cls (ws : Array Win) (_ : Bool) : NFA Unit := forget (Search.union (ws.map fun w => forget (nfa table[w.key.toNat!]!.c)))

end Gen.OddWheel
