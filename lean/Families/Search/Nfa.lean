module

public import Std.Data.HashMap
public import Std.Data.HashSet

public section

/-!
# Automata for the searches

Nothing in this library is trusted: the kernel checks what the searches find.
-/

namespace Search

/-- the number of threads of a search -/
def workers : Nat := 8

/-- `f` on all entries, on `NW` threads -/
def parMap {α β} [Inhabited α] [Inhabited β] (NW : Nat) (xs : Array α) (f : α → β) : IO (Array β) := do
  let ts ← (Array.range NW).mapM fun w => IO.asTask (prio := .dedicated) do
    let mut out := #[]
    let mut i := w
    while i < xs.size do
      out := out.push (f xs[i]!); i := i + NW
    return out
  let rs ← ts.mapM fun t => IO.ofExcept t.get
  return (Array.range xs.size).map fun i => (rs[i % NW]!)[i / NW]!

def sortN (xs : Array Nat) : Array Nat := xs.qsort (· < ·)

/-- an automaton on the colors 0, 1, 2, 3; `tr[i][c]` lists the targets -/
structure NFA (σ : Type) where
  names : Array σ
  tr : Array (Array (Array Nat))
  start : Array Nat
  acc : Array Bool
deriving Inhabited

def NFA.n {σ} (a : NFA σ) : Nat := a.names.size

/-- number the states in the order they are found, and keep those that reach acceptance -/
def NFA.build {σ} [BEq σ] [Hashable σ] [Inhabited σ] (start : Array σ) (step : σ → Nat → Array σ) (accept : σ → Bool) :
    NFA σ := Id.run do
  let mut ids : Std.HashMap σ Nat := {}
  let mut order : Array σ := #[]
  let mut st : Array Nat := #[]
  for s in start do
    match ids[s]? with
    | some k => st := st.push k
    | none => ids := ids.insert s order.size; st := st.push order.size; order := order.push s
  let mut tr : Array (Array (Array Nat)) := #[]
  let mut i := 0
  while i < order.size do
    let s := order[i]!
    let mut row : Array (Array Nat) := #[]
    for c in [0:4] do
      let mut out : Array Nat := #[]
      for t in step s c do
        let k ← match ids[t]? with
          | some k => pure k
          | none => do
            let k := order.size
            ids := ids.insert t k; order := order.push t
            pure k
        unless out.contains k do out := out.push k
      row := row.push (out.qsort (· < ·))
    tr := tr.push row; i := i + 1
  let acc := order.map accept
  -- trim
  let mut rev : Array (Array Nat) := Array.replicate order.size #[]
  for ii in [0:tr.size] do
    for c in [0:4] do
      for j in (tr[ii]!)[c]! do rev := rev.modify j (·.push ii)
  let mut good : Array Bool := acc
  let mut todo : Array Nat := (Array.range order.size).filter (acc[·]!)
  while todo.size > 0 do
    let j := todo.back!; todo := todo.pop
    for i2 in rev[j]! do
      unless good[i2]! do good := good.set! i2 true; todo := todo.push i2
  let keep := (Array.range order.size).filter (good[·]!)
  let mut nw : Array (Option Nat) := Array.replicate order.size none
  for k in [0:keep.size] do nw := nw.set! keep[k]! (some k)
  let tr2 := keep.map fun o => (tr[o]!).map fun l => l.filterMap (nw[·]!)
  return ⟨keep.map (order[·]!), tr2, st.filterMap (nw[·]!), keep.map (acc[·]!)⟩

def NFA.accSet {σ} (a : NFA σ) : Array Nat := (Array.range a.n).filter (a.acc[·]!)

/-- disjoint union: states (k, i) -/
def union (ns : Array (NFA Unit)) : NFA (Nat × Nat) :=
  let starts := Id.run do
    let mut s := #[]
    for k in [0:ns.size] do
      for i in ns[k]!.start do s := s.push (k, i)
    return s
  NFA.build starts (fun (k, i) c => ((ns[k]!.tr[i]!)[c]!).map (k, ·)) (fun (k, i) => ns[k]!.acc[i]!)

def forget {σ} (a : NFA σ) : NFA Unit := { a with names := a.names.map fun _ => () }

/-- the smallest deterministic automaton: subset construction, then merging of equivalent states -/
def minimise {σ} (V : NFA σ) : NFA Nat := Id.run do
  let key := fun (S : Array Nat) => S.qsort (· < ·)
  let s0 := key (V.start.foldl (fun a x => if a.contains x then a else a.push x) #[])
  let mut ids : Std.HashMap (Array Nat) Nat := ({} : Std.HashMap (Array Nat) Nat).insert s0 0
  let mut order : Array (Array Nat) := #[s0]
  let mut tr : Array (Array Int) := #[]
  let mut i := 0
  while i < order.size do
    let S := order[i]!
    let mut row : Array Int := #[]
    for c in [0:4] do
      let mut T : Array Nat := #[]
      for s in S do
        for j in (V.tr[s]!)[c]! do unless T.contains j do T := T.push j
      if T.isEmpty then row := row.push (-1) else
        let T2 := key T
        match ids[T2]? with
        | some k => row := row.push (k : Int)
        | none => ids := ids.insert T2 order.size; row := row.push (order.size : Int); order := order.push T2
    tr := tr.push row; i := i + 1
  let n := order.size
  let acc := order.map fun S => S.any (V.acc[·]!)
  let mut cls : Array Nat := acc.map fun a => if a then 1 else 0
  repeat
    let mut sig : Std.HashMap (List Int) Nat := {}
    let mut nw : Array Nat := #[]
    for s in [0:n] do
      let k : List Int := (cls[s]! : Int) :: (tr[s]!).toList.map fun (t : Int) => if t ≥ 0 then (cls[t.toNat]! : Int) else -1
      match sig[k]? with
      | some v => nw := nw.push v
      | none => sig := sig.insert k sig.size; nw := nw.push (sig.size - 1)
    let nold := (cls.foldl (fun (a : Std.HashSet Nat) x => a.insert x) {}).size
    cls := nw
    if sig.size == nold then break
  let mut rep : Std.HashMap Nat Nat := {}
  for s in [0:n] do unless rep.contains cls[s]! do rep := rep.insert cls[s]! s
  let cls' := cls; let tr' := tr; let rep' := rep
  return NFA.build #[cls'[0]!] (fun q c => let t := (tr'[rep'[q]!]!)[c]!; if t ≥ 0 then #[cls'[t.toNat]!] else #[])
    (fun q => acc[rep'[q]!]!)

/-- read color `c` as `pm[c]` -/
def ren {σ} (a : NFA σ) (pm : Array Nat) : NFA Nat :=
  NFA.build a.start (fun i c => (a.tr[i]!)[pm[c]!]!) (fun i => a.acc[i]!)

/-! ### Color sums: states `(v, c)` (state, last color) and an end state -/

structure Trace where
  n : Nat
  start : Array Nat
  fin : Nat
  tr : Array (Array (Array Nat))      -- tr[i][e], e = 1..3 (index 0 unused)
  names : Array (Option (Nat × Nat))  -- none = FIN

/-- the automaton of the color sums round the ring, for words that start with color 0 -/
def traceNfa {σ} (V : NFA σ) : Trace := Id.run do
  let mut ids : Std.HashMap (Option (Nat × Nat)) Nat := {}
  let mut names : Array (Option (Nat × Nat)) := #[]
  let mut start := #[]
  for s in V.start do
    for v in (V.tr[s]!)[0]! do
      let x := some (v, 0)
      match ids[x]? with
      | some k => start := start.push k
      | none => ids := ids.insert x names.size; start := start.push names.size; names := names.push x
  let fin := match ids[(none : Option (Nat × Nat))]? with
    | some k => k
    | none => names.size
  if !ids.contains none then ids := ids.insert none fin; names := names.push none
  let mut tr : Array (Array (Array Nat)) := #[]
  let mut i := 0
  while i < names.size do
    let mut row : Array (Array Nat) := #[#[], #[], #[], #[]]
    match names[i]! with
    | none => pure ()
    | some (v, c) =>
      for e in [1:4] do
        let c2 := c ^^^ e
        for v2 in (V.tr[v]!)[c2]! do
          let x := some (v2, c2)
          let k ← match ids[x]? with
            | some k => pure k
            | none => do let k := names.size; ids := ids.insert x k; names := names.push x; pure k
          row := row.modify e (·.push k)
        if e == c && V.acc[v]! then row := row.modify e (·.push fin)
    tr := tr.push row; i := i + 1
  return ⟨names.size, start, fin, tr, names⟩

end Search
