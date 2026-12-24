module

public import Gen.OddWheel

public section

/-!
# The searches for hubs with pentagons and hexagons round them

There are four kinds of wheel: `m` hexagons and then two pentagons; `m` hexagons and one pentagon, for `m` odd and for `m` even; hexagons only,
an even number of them. For each kind there is an automaton of the ring words that extend, one of the ring words that the contracted map
gives, and the classes of ring words with the steps that repair them.
-/

namespace Gen.Wheel
open Search

inductive Kind
  | pair | oneOdd | oneEven | six
  deriving BEq, Inhabited

def colors : Array Nat := #[0, 1, 2, 3]

/-- the words that extend: a state is a label of `Wheels.Lab`: `[0, h, l]`, `[1, h, l, p, x]`, `[2, h, l, s]` or `[3]` -/
def ext (k : Kind) : NFA (List Nat) := NFA.build
  (colors.flatMap fun h => (colors.filter (· != h)).map fun l => [0, h, l])
  (fun st c => match st with
    | [0, h, l] => if c == l then #[] else #[[1, h, l, l, c]]
    | [1, h, l, p, x] =>
      let last := match k with
        | .pair => c != l && colors.any fun a => a != h && a != p && a != x && a != c && a != l
        | .six => l != p && l != x && l != c
        | _ => false
      ((colors.filter fun s => s != h && s != p && s != x && s != c).map fun s => [2, h, l, s]) ++ if last then #[[3]] else #[]
    | [2, h, l, s] =>
      if c == s then #[] else #[[1, h, l, s, c]] ++ if (k == .oneOdd || k == .oneEven) && s != l && c != l then #[[3]] else #[]
    | _ => #[]) (·.headD 0 == 3)

/-- The words `(0 y)^m` and then `0 y`, or a letter `a`: state `2 i` after `i` blocks (up to `cap`, then on from `back`), `2 i + 1` after the
`0` that follows; the last state accepts. The end may come after `last` blocks. -/
structure Count where
  cap : Nat
  back : Nat
  last : Nat

def Kind.count : Kind → Count
  | .pair => ⟨3, 3, 3⟩
  | .oneOdd => ⟨3, 2, 3⟩
  | .oneEven => ⟨5, 4, 4⟩
  | .six => ⟨3, 2, 3⟩

def Count.next (c : Count) (i : Nat) : Nat := if i < c.cap then i + 1 else c.back

def words (k : Kind) : NFA Nat :=
  let c := k.count
  let fin := 2 * c.cap + 2
  let one := k == .oneOdd || k == .oneEven
  let y := fun (t : Array Nat) => #[#[], t, t, t]
  { names := Array.range (fin + 1), start := #[0], acc := (Array.range (fin + 1)).map (· == fin)
    tr := (Array.range (fin + 1)).map fun s =>
      if s == fin then #[#[], #[], #[], #[]]
      else if s % 2 == 0 then #[#[s + 1]] ++ (y (if one && s / 2 == c.last then #[fin] else #[])).extract 1 4
      else y (#[2 * c.next (s / 2)] ++ if !one && s / 2 == c.last then #[fin] else #[]) }

/-- the classes, step by step, and the automaton of some of them -/
def steps (k : Kind) : Array Joint × (Array Win → Bool → NFA Unit) :=
  let one := fun (F : Form) (l : List (Nat × List Key)) =>
    ((l.map fun (s, ks) => ⟨⟨s!"split {s}", ks.toArray, 0, s, 1⟩, #[]⟩).toArray, Search.cls F)
  match k with
  | .pair => one ⟨0, 0⟩ [(1, [([0, 1, 0, 0], [0, 1, 0, 1])])]
  | .oneOdd => one ⟨0, 2⟩ [(0, [([0, 1, 1, 1], [0, 2, 1]), ([0, 1, 1, 1], [0, 3, 1])]), (1, [([0, 1, 1, 1], [0, 3, 2])]),
      (2, [([0, 1, 1, 1], [0, 2, 3]), ([0, 1, 1, 0], [0, 2, 3])])]
  | .oneEven => (OddWheel.joints, OddWheel.cls)
  | .six => (#[], fun _ _ => default)

end Gen.Wheel
