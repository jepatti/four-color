import Std.Data.HashMap
/-! Automaton helpers of the generators (same code as in the family builds): NFAs over the four colors with BFS
numbering, trimmed to co-reachable states, and the trace automaton of an NFA. Untrusted: they only write Lean
that the kernel checks. -/
namespace GenFan

/-! ### NFA helpers: BFS numbering, then trim to co-reachable states -/
structure NFA (σ : Type) where
  names : Array σ
  tr : Array (Array (Array Nat))
  start : Array Nat
  acc : Array Bool
deriving Inhabited

def NFA.n {σ} (a : NFA σ) : Nat := a.names.size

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

/-! ### trace_nfa (trace2.py): states (v, c) and FIN -/
structure Trace where
  n : Nat
  start : Array Nat
  fin : Nat
  tr : Array (Array (Array Nat))      -- tr[i][e], e = 1..3 (index 0 unused)
  names : Array (Option (Nat × Nat))  -- none = FIN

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

def ser (t : Trace) : String := Id.run do
  let mut lines : Array String := #[]
  for i in [0:t.n] do
    for e in [1:4] do
      for j in (t.tr[i]!)[e]! do lines := lines.push s!"{i} {e} {j}"
  return s!"{t.n} {t.start.size} {t.fin} {lines.size}\n{" ".intercalate (t.start.toList.map toString)}\n" ++
    "\n".intercalate lines.toList ++ "\n"

end GenFan
