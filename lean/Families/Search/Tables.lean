module

public import Search.Plan
public import Search.Step

public section

/-!
# The tables that the kernel checks
-/

namespace Search

/-- a table of lists, keyed by numbers -/
abbrev Tbl := Array (Nat × Array Nat)

def Tbl.of (es : Array (Nat × Nat)) : Tbl := Id.run do
  let mut m : Std.HashMap Nat (Array Nat) := {}
  for (k, v) in es do m := m.insert k ((m.getD k #[]).push v)
  return (m.toArray.map fun (k, v) => (k, sortN v)).qsort fun a b => a.1 < b.1

/-- the edges of an automaton under `key = 4 * source + color` -/
def NFA.forward {σ} (a : NFA σ) (H : Nat → Nat := id) : Tbl := Id.run do
  let mut out := #[]
  for i in [0:a.n] do for c in [0:4] do for j in (a.tr[i]!)[c]! do out := out.push (4 * i + H c, j)
  return Tbl.of out

/-- and under `key = 4 * target + color` -/
def NFA.backward {σ} (a : NFA σ) : Tbl := Id.run do
  let mut out := #[]
  for i in [0:a.n] do for c in [0:4] do for j in (a.tr[i]!)[c]! do out := out.push (4 * j + c, i)
  return Tbl.of out

def KA.nfa (K : KA) : NFA Unit :=
  { names := Array.replicate K.n (), start := #[0], acc := K.lab.map (· ≥ 0)
    tr := K.tr.map fun row => row.map fun t => if t ≥ 0 then #[t.toNat] else #[] }

/-- pairs of states that some word reaches together -/
def product {σ τ} (a : NFA σ) (b : NFA τ) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for i in a.start do for j in b.start do out := out.push (i, j)
  let mut seen : Std.HashSet (Nat × Nat) := out.foldl (·.insert ·) {}
  let mut k := 0
  while k < out.size do
    let (i, j) := out[k]!
    k := k + 1
    for c in [0:4] do for i' in (a.tr[i]!)[c]! do for j' in (b.tr[j]!)[c]! do
      unless seen.contains (i', j') do seen := seen.insert (i', j'); out := out.push (i', j')
  return out

/-- the states from which some state of `A` is reached -/
def NFA.before {σ} (a : NFA σ) (A : Array Nat) : Std.HashSet Nat := Id.run do
  let mut pre : Std.HashMap Nat (Array Nat) := {}
  for i in [0:a.n] do for c in [0:4] do for j in (a.tr[i]!)[c]! do pre := pre.insert j ((pre.getD j #[]).push i)
  let mut co : Std.HashSet Nat := A.foldl (·.insert ·) {}
  let mut todo := A
  while !todo.isEmpty do
    let q := todo.back!
    todo := todo.pop
    for p in pre.getD q #[] do unless co.contains p do co := co.insert p; todo := todo.push p
  return co

/-- the accepting states of `K` whose class has a level below `n`, each with its step -/
def KA.below (K : KA) (W : Array Joint) (n : Nat) : Tbl :=
  (Array.range K.n).filterMap fun q =>
    let l := K.lab[q]!
    if l ≥ 0 && W[l.toNat]!.w.level < n then some (q, #[l.toNat]) else none

/-- all tables of one step; colors are named so that the letter to skip is 1 -/
structure StepTab where
  level : Nat
  /-- the new names of the colors 1, 2, 3 -/
  g : Array Nat
  A : Array Nat
  VT : Tbl
  Vs : Array Nat
  Vf : Array Nat
  sim : Tbl
  WT : Tbl
  word : Tbl
  back : Tbl
  MR : Tbl
  MF : Tbl
  Ms : Array Nat
  Mf : Tbl
  Q : Tbl
  o : Out

/-- the tables of step `i`; `cls` gives the automaton of some classes, `comp` numbers the renamings of the colors -/
def stepTab (cls : Array Win → Bool → NFA Unit) (G0 : NFA Unit) (W : Array Joint) (K : KA) (comp : Array Nat → Nat) (i : Nat) : Except String StepTab := do
  let j := W[i]!
  let s := j.w.split + 1
  let br := #[1, 2, 3].filter (· ≠ s)
  let H : Nat → Nat := fun x => if x == 0 then 0 else if x == s then 1 else if x == br[0]! then 2 else 3
  let V := minimise (cls #[j.w] true)
  let M := if j.lands.isEmpty then { names := #[], tr := #[], start := #[], acc := #[] } else minimise (cls j.lands true)
  let copies := if j.lands.isEmpty then #[] else PM.map (ren M ·)
  let U := union (#[G0] ++ copies.map forget)
  let W' := traceNfa V
  let G' := traceNfa U
  let some c := solve s W'.tn G'.tn | throw s!"no certificate for {j.w.key}"
  let o ← compute s W'.tn G'.tn c
  let Kn := K.nfa
  let A := (Array.range K.n).filter fun q => K.lab[q]! == (i : Int)
  let co := Kn.before A
  let at' := fun (t : Trace) (f : Nat → Nat → Nat → Option (Nat × Nat)) => Tbl.of <| (Array.range t.n).filterMap fun k =>
    match t.names[k]! with
    | some (v, c) => f k v c
    | none => none
  return {
    level := j.w.level, g := #[H 1, H 2, H 3], A
    VT := V.forward H, Vs := sortN V.start, Vf := sortN V.accSet
    sim := Tbl.of ((product Kn V).filter fun (q, _) => co.contains q)
    WT := Tbl.of <| Id.run do
      let mut out := #[]
      for p in [0:W'.tr.size] do for e in [1:4] do for q in (W'.tr[p]!)[e]! do out := out.push (4 * p + H e, q)
      return out
    word := at' W' fun k v c => some (4 * v + H c, k)
    back := at' G' fun k v c =>
      let (n, i) := U.names[v]!
      if n == 0 then some (k, 32 * i + H c) else
        let pm := PM[n - 1]!
        some (k, 32 * copies[n - 1]!.names[i]! + 4 * comp #[H (pm.idxOf 1), H (pm.idxOf 2), H (pm.idxOf 3)] + H c)
    MR := M.backward, MF := M.forward, Ms := sortN M.start, Mf := M.accSet.map (·, #[0])
    Q := Tbl.of ((product Kn M).map fun (q, i) => (i, q))
    o }

/-- the table that shows how every word of `V` extends or belongs to a class: a state of `V`, the states of `G0` and of the renamed
copies of `K` reached by the same word, and where the next letters lead -/
def coverTab (V : NFA Nat) (G0 : NFA Unit) (K : KA) (comp : Array Nat → Nat) : Array (Nat × Array (Nat × Nat) × Array (Nat × Nat × Nat)) := Id.run do
  let inv := PM.map fun p => (Array.range 4).map fun x => p.idxOf x
  let num := inv.map fun p => comp #[PM[inv.idxOf p]![1]!, PM[inv.idxOf p]![2]!, PM[inv.idxOf p]![3]!]
  let st0 := (V.start[0]!, sortN G0.start, PM.map fun _ => (0 : Int))
  let mut seen : Std.HashMap (Nat × Array Nat × Array Int) Nat := ({} : Std.HashMap _ _).insert st0 0
  let mut order := #[st0]
  let mut nx : Array (Array (Nat × Nat × Nat)) := #[]
  let mut i := 0
  while i < order.size do
    let (a, g, ks) := order[i]!
    let mut row := #[]
    for c in [0:4] do for b in (V.tr[a]!)[c]! do
      let g' := sortN (g.foldl (fun out x => ((G0.tr[x]!)[c]!).foldl (fun out j => if out.contains j then out else out.push j) out) #[])
      let k' := ks.zipIdx.map fun (k, n) => if k ≥ 0 then (K.tr[k.toNat]!)[(inv[n]!)[c]!]! else -1
      let y := (b, g', k')
      let j ← match seen[y]? with
        | some j => pure j
        | none => do seen := seen.insert y order.size; order := order.push y; pure (order.size - 1)
      row := row.push (c, b, j)
    nx := nx.push row
    i := i + 1
  return order.zipIdx.map fun ((a, g, ks), i) =>
    (a, g.map ((0, ·)) ++ ks.zipIdx.filterMap (fun (k, n) => if k ≥ 0 then some (num[n]!, k.toNat) else none), nx[i]!)

end Search
