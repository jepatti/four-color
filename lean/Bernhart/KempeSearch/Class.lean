module

public import KempeSearch.Net

public section

/-!
# Classes of ring colorings, and the two automata of a Kempe step

A class is an automaton `Cls` that reads the ring colors `0, …, 3`, each with a tag. `prep` makes the input of the search: the source automaton
reads the color differences round the ring of the words of some classes; the target automaton reads those of all words that extend to the wheel
or lie in a landing class, up to a renaming of the colors. `simul` looks for a simulation of one automaton by several classes. Nothing here is
trusted.
-/

namespace KempeSearch

/-- edges `(state, letter, state)` -/
abbrev Edges := Array (Nat × Nat × Nat)

/-- coarsest partition stable under successors (`fwd`) or predecessors, refining `col` -/
partial def refine (n : Nat) (E : Edges) (fwd : Bool) (col : Array Nat) (cnt : Nat) : Array Nat × Nat := Id.run do
  let mut sg : Array (Array Nat) := Array.replicate n #[]
  for (a, e, b) in E do
    if fwd then sg := sg.modify a (·.push (col[b]! * 8 + e)) else sg := sg.modify b (·.push (col[a]! * 8 + e))
  let mut ids : Std.HashMap (Array Nat) Nat := {}
  let mut nw := Array.replicate n 0
  for i in [0:n] do
    let s := sg[i]!.qsort (· < ·)
    let mut key := #[col[i]!]
    for x in s do if key.size == 1 || key.back! != x then key := key.push x
    match ids[key]? with
    | some j => nw := nw.set! i j
    | none => nw := nw.set! i ids.size; ids := ids.insert key ids.size
  if ids.size == cnt then return (nw, cnt) else refine n E fwd nw ids.size

/-- number the colors in the order in which they occur -/
def norm (col : Array Nat) : Array Nat × Nat := Id.run do
  let mut ids : Std.HashMap Nat Nat := {}; let mut o := #[]
  for c in col do
    match ids[c]? with
    | some j => o := o.push j
    | none => o := o.push ids.size; ids := ids.insert c ids.size
  return (o, ids.size)

/-- the states from which a state of `st` is reached -/
def live (n : Nat) (E : Edges) (st : Array Nat) : Array Bool := Id.run do
  let mut rev : Array (Array Nat) := Array.replicate n #[]
  for (a, _, b) in E do rev := rev.modify b (·.push a)
  let mut l := Array.replicate n false; let mut todo := st
  for s in st do l := l.set! s true
  while !todo.isEmpty do
    let j := todo.back!; todo := todo.pop
    for i in rev[j]! do unless l[i]! do l := l.set! i true; todo := todo.push i
  return l

/-! ### Classes -/

/-- an automaton given by its steps from the start `0`; a color is a number below `4` -/
structure Raw where
  step : Nat → Nat → Bool → List Nat
  acc : Nat → Bool
  deriving Inhabited

/-- the same with states `0, …, n - 1`; `out i` are the pairs (letter, next state), a letter is the color, plus `4` if tagged -/
structure Cls where
  n : Nat
  E : Edges
  acc : Array Bool
  out : Array (Array (Nat × Nat))
  deriving Inhabited

namespace Cls

def mk' (n : Nat) (E : Edges) (acc : Array Bool) : Cls :=
  ⟨n, E, acc, E.foldl (fun o (a, e, b) => o.modify a (·.push (e, b))) (Array.replicate n #[])⟩

def step (A : Cls) (k c : Nat) (t : Bool) : Array Nat :=
  (A.out[k]!.filter fun r => r.1 == c + (if t then 4 else 0)).map (·.2)

/-- merge the states of the same color; the start gets the number `0` -/
def quo (x : Cls) (col : Array Nat) (n : Nat) : Cls := Id.run do
  let z := col[0]!; let f := fun c => if c == z then 0 else if c == 0 then z else c
  let mut seen : Std.HashSet (Nat × Nat × Nat) := {}; let mut E := #[]; let mut acc := Array.replicate n false
  for (a, e, b) in x.E do
    let w := (f col[a]!, e, f col[b]!)
    unless seen.contains w do seen := seen.insert w; E := E.push w
  for i in [0:x.n] do if x.acc[i]! then acc := acc.set! (f col[i]!) true
  return mk' n E acc

/-- merge states with the same future, then those with the same past, as long as this helps -/
partial def reduce (x : Cls) : Cls :=
  let (c0, k) := norm (x.acc.map fun b => if b then 1 else 0)
  let (c, n) := refine x.n x.E true c0 k; let y := quo x c n
  let (d0, k) := norm ((Array.range y.n).map fun i => if i == 0 then 0 else 1)
  let (d, n) := refine y.n y.E false d0 k; let z := quo y d n
  if z.n == x.n then x else reduce z

/-- all states that are reached, without dead ends, reduced -/
def ofRaw (R : Raw) : Cls := Id.run do
  let mut E : Edges := #[]; let mut acc := #[R.acc 0]; let mut ids : Std.HashMap Nat Nat := {(0, 0)}; let mut st := #[0]; let mut h := 0
  while h < st.size do
    let a := h; let q := st[h]!; h := h + 1
    for c in [0:4] do for t in [false, true] do
      for w in R.step q c t do
        let b := match ids[w]? with | some b => b | none => st.size
        if b == st.size then ids := ids.insert w b; st := st.push w; acc := acc.push (R.acc w)
        E := E.push (a, c + (if t then 4 else 0), b)
  let l := live st.size E ((Array.range st.size).filter (acc[·]!))
  let mut nw := Array.replicate st.size 0; let mut ac := #[acc[0]!]
  for i in [1:st.size] do if l[i]! then nw := nw.set! i ac.size; ac := ac.push acc[i]!
  return reduce (mk' ac.size ((E.filter fun (a, _, b) => l[a]! && l[b]!).map fun (a, e, b) => (nw[a]!, e, nw[b]!)) ac)

end Cls

/-! ### Renamings of the colors, in the order `same swap23 swap12 rot tor swap13` -/

def renT : Array (Array Nat) := #[#[0,1,2,3], #[0,1,3,2], #[0,2,1,3], #[0,2,3,1], #[0,3,1,2], #[0,3,2,1]]
def invT (p : Array Nat) : Array Nat := (Array.range 4).map fun c => (p.findIdx? (· == c)).getD 0
def compT (p q : Array Nat) : Array Nat := (Array.range 4).map fun c => p[q[c]!]!
def renId (p : Array Nat) : Nat := (renT.findIdx? (· == p)).getD 0
/-- the renaming that sends the skip letter to `1` -/
def rho (skip : Nat) : Nat := if skip == 1 then 0 else if skip == 2 then 2 else 3

/-! ### Color differences -/

/-- an automaton that reads the color differences round the ring; the label of a state is (key, last color), `(0, 0)` at the final state -/
structure Diff where
  n : Nat
  start : Array Nat
  fin : Nat
  E : Edges
  lab : Array (Nat × Nat)

/-- from the words `0 …` read by `step` from one of the keys `st` -/
def diff (st : Array Nat) (step : Nat → Nat → Bool → Array Nat) (acc : Nat → Bool) : Diff := Id.run do
  let mut ids : Std.HashMap (Nat × Nat) Nat := {((0, 0), 0)}; let mut names := #[(0, 0)]; let mut start : Array Nat := #[]
  for s in st do for v in step s 0 false do
    match ids[(v, 0)]? with
    | some i => unless start.contains i do start := start.push i
    | none => ids := ids.insert (v, 0) names.size; start := start.push names.size; names := names.push (v, 0)
  let mut E : Edges := #[]; let mut i := 1
  while i < names.size do
    let (v, c) := names[i]!
    for e in [1:4] do
      let d := c ^^^ e
      for t in [false, true] do
        for w in step v d t do
          let j := match ids[(w, d)]? with | some j => j | none => names.size
          if j == names.size then ids := ids.insert (w, d) j; names := names.push (w, d)
          E := E.push (i, if t then e + 3 else e, j)
      if e == c && acc v then E := E.push (i, e, 0)
    i := i + 1
  return ⟨names.size, start, 0, E, names⟩

/-- an automaton of color differences, and the state that each state of the unmerged one went to -/
structure Q where
  n : Nat
  E : Edges
  start : Array Nat
  fin : Nat
  cl : Array Nat
  deriving Inhabited

namespace Q

def net (q : Q) : Net := .ofEdges q.n q.start q.fin q.E

def quo (q : Q) (col : Array Nat) (n : Nat) : Q := Id.run do
  let mut seen : Std.HashSet (Nat × Nat × Nat) := {}; let mut E := #[]
  for (a, e, b) in q.E do
    let x := (col[a]!, e, col[b]!)
    unless seen.contains x do seen := seen.insert x; E := E.push x
  let st := q.start.foldl (fun a s => if a.contains col[s]! then a else a.push col[s]!) #[]
  return ⟨n, E, st, col[q.fin]!, q.cl.map (col[·]!)⟩

def redF (q : Q) : Q :=
  let (c0, k) := norm ((Array.range q.n).map fun i => if i == q.fin then 1 else 0)
  let (c, n) := refine q.n q.E true c0 k; quo q c n
def redB (q : Q) : Q :=
  let (c0, k) := norm ((Array.range q.n).map fun i => if i == q.fin then 1 else if q.start.contains i then 2 else 0)
  let (c, n) := refine q.n q.E false c0 k; quo q c n
partial def reduce (q : Q) : Q := let r := redB (redF q); if r.n == q.n then q else reduce r

end Q

/-! ### The wheel automaton, with the keys of `Bernhart.udK` -/

def wheelStep (k c : Nat) (t : Bool) : Array Nat := Id.run do
  let key := fun (h f0 k0 f np : Nat) => 1 + h + 4 * f0 + 16 * k0 + 64 * f + 256 * np
  if k == 0 then
    if t then return #[]
    let mut out := #[]
    for h in [0:4] do for f in [0:4] do if f != h && f != c then out := out.push (key h f c f 0)
    return out
  let m := k - 1; let h := m % 4; let f0 := m / 4 % 4; let k0 := m / 16 % 4; let f := m / 64 % 4; let np := m / 256
  if f == c then return #[]
  if t then return if np == 0 then #[key h f0 k0 f 1] else #[]
  return ((Array.range 4).filter fun g => g != h && g != f && g != c).map fun g => key h f0 k0 g 0
def wheelAcc (k : Nat) : Bool := k != 0 && (let m := k - 1; m / 64 % 4 != m / 16 % 4 && m / 64 % 4 != m / 4 % 4)

/-! ### A step -/

/-- a component of the target: a landing class with its colors renamed -/
structure Cmp where
  ren : Nat
  cls : Nat
  deriving Inhabited

/-- the source and the target of a step. `kss`: for each source class the triples (key, last color, value), value `1` for a dead end and `i + 2`
for the state `i` of `W`. `col`: the last color of a state of `G`. `lb`: its component states (component, key), component `0` is the wheel -/
structure Prep where
  W : Q
  kss : Array (Array (Nat × Nat × Nat))
  G : Q
  col : Array Nat
  lb : Array (Array (Nat × Nat))
  cs : Array Cmp
  rh : Nat

def CB : Nat := 1024
/-- one step of a component -/
def cmpStep (lands : Array Cls) (cs : Array Cmp) (a : Nat × Nat) (c : Nat) (t : Bool) : Array Nat :=
  if a.1 == 0 then wheelStep a.2 c t else let x := cs[a.1 - 1]!; lands[x.cls]!.step a.2 (invT renT[x.ren]!)[c]! t
def cmpAcc (lands : Array Cls) (cs : Array Cmp) (a : Nat × Nat) : Bool :=
  if a.1 == 0 then wheelAcc a.2 else lands[cs[a.1 - 1]!.cls]!.acc[a.2]!

/-- a step with skip letter `skip`; the colors are renamed so that it becomes `1` -/
def prep (srcs : Array Cls) (skip : Nat) (lands : Array Cls) : Prep := Id.run do
  let rh := rho skip; let ri := invT renT[rh]!
  -- sources: the union of the difference automata, with one common final state `0`
  let mut m := 1; let mut E0 : Edges := #[]; let mut st : Array Nat := #[]; let mut Ts := #[]
  for b in srcs do
    let T := diff #[0] (fun k c t => b.step k ri[c]! t) (b.acc[·]!)
    let l := live T.n T.E #[T.fin]
    let mut nw := Array.replicate T.n 0
    for i in [0:T.n] do if l[i]! && i != T.fin then nw := nw.set! i m; m := m + 1
    for (a, e, c) in T.E do if l[a]! && l[c]! then E0 := E0.push (nw[a]!, e, nw[c]!)
    for x in T.start do if l[x]! then st := st.push nw[x]!
    Ts := Ts.push (T, l, nw)
  let W := Q.reduce ⟨m, E0, st, 0, Array.range m⟩
  let mut kss := #[]
  for (T, l, nw) in Ts do
    let mut ks := #[]
    for i in [0:T.n] do
      if i != T.fin then
        let (k, c) := T.lab[i]!
        ks := ks.push (k, c, if l[i]! then W.cl[nw[i]!]! + 2 else 1)
    kss := kss.push ks
  -- target: the wheel, and each landing class in all renamings
  let mut cs := #[]
  for j in [0:lands.size] do for p in [0:6] do cs := cs.push ⟨p, j⟩
  let cs0 := cs
  let U := diff (Array.range (cs.size + 1)) (fun k c t => (cmpStep lands cs0 (k % CB, k / CB) c t).map fun w => k % CB + CB * w)
    (fun k => cmpAcc lands cs0 (k % CB, k / CB))
  let l := live U.n U.E #[U.fin]
  let G := Q.redF ⟨U.n, U.E.filter fun (a, _, b) => l[a]! && l[b]!, U.start.filter (l[·]!), U.fin, Array.range U.n⟩
  let mut col := Array.replicate G.n 0; let mut lb := Array.replicate G.n #[]
  for i in [0:U.n] do
    if i != U.fin && l[i]! then
      let (k, c) := U.lab[i]!
      col := col.set! G.cl[i]! c; lb := lb.modify G.cl[i]! (·.push (k % CB, k / CB))
  return ⟨W, kss, G, col, lb, cs, rh⟩

/-- the target cut to the states `us` -/
def Prep.cutTo (P : Prep) (us : Array Nat) : Prep := Id.run do
  let mut ix := Array.replicate P.G.n P.G.n
  for i in [0:us.size] do ix := ix.set! us[i]! i
  let G : Q := ⟨us.size, (P.G.E.filter fun (a, _, b) => ix[a]! < P.G.n && ix[b]! < P.G.n).map fun (a, e, b) => (ix[a]!, e, ix[b]!),
    (P.G.start.filter fun a => ix[a]! < P.G.n).map (ix[·]!), ix[P.G.fin]!, #[]⟩
  return { P with G := G, col := us.map (P.col[·]!), lb := us.map (P.lb[·]!) }

/-- keep only the component states that a run of the target needs: one at each start, one successor for each kept state and edge; then only the
components that are left -/
def Prep.slim (P : Prep) (lands : Array Cls) : Except String Prep := do
  let step := cmpStep lands P.cs
  let mut out : Array (Array (Nat × Nat)) := Array.replicate P.G.n #[]
  for (a, e, b) in P.G.E do if b != P.G.fin then out := out.modify a (·.push (e, b))
  let mut lb : Array (Array (Nat × Nat)) := Array.replicate P.G.n #[]; let mut q := #[]
  for s in P.G.start do
    match P.lb[s]!.find? fun a => (step (a.1, 0) 0 false).contains a.2 with
    | some a => unless lb[s]!.contains a do lb := lb.modify s (·.push a); q := q.push (s, a)
    | none => throw "a start of the target has no component"
  let mut h := 0
  while h < q.size do
    let (r, a) := q[h]!; h := h + 1
    for (e, j) in out[r]! do
      let ws := step a P.col[j]! (e ≥ 4)
      if lb[j]!.any fun b => b.1 == a.1 && ws.contains b.2 then continue
      match P.lb[j]!.find? fun b => b.1 == a.1 && ws.contains b.2 with
      | some b => lb := lb.modify j (·.push b); q := q.push (j, b)
      | none => throw "an edge of the target is in no component"
  let mut nx := Array.replicate (P.cs.size + 1) 0; let mut cs := #[]
  for l in lb do for (x, _) in l do if x != 0 && nx[x]! == 0 then cs := cs.push P.cs[x - 1]!; nx := nx.set! x cs.size
  return { P with lb := lb.map (·.map fun (x, k) => (nx[x]!, k)), cs := cs }

/-! ### A simulation by classes -/

/-- a simulation: `K i` a state of the automaton, `D i` the states of the pieces that go with it, `N i` the successors (letter, number) -/
structure Sim where
  K : Array Nat
  D : Array (Array (Nat × Nat))
  N : Array (Array (Nat × Nat))
  cs : Array Cmp

/-- every word of `R` lies in one of the classes `A`, up to a renaming -/
def simul (R : Raw) (A : Array Cls) : Except String Sim := do
  let cs : Array Cmp := (Array.range A.size).flatMap fun a => (Array.range 6).map fun p => ⟨p, a⟩
  let next := fun (S : Array (Nat × Nat)) (c : Nat) (t : Bool) => Id.run do
    let mut o : Array (Nat × Nat) := #[]; let mut sn : Std.HashSet (Nat × Nat) := {}
    for (i, k) in S do for k' in cmpStep A cs (i, k) c t do unless sn.contains (i, k') do sn := sn.insert (i, k'); o := o.push (i, k')
    return o
  let q0 := (0, (Array.range cs.size).map fun i => (i + 1, 0))
  let mut ids : Std.HashMap (Nat × Array (Nat × Nat)) Nat := {(q0, 0)}; let mut st := #[q0]; let mut N : Array (Array (Nat × Nat)) := #[]
  let mut why : Array (Nat × Nat) := #[(0, 0)]; let mut i := 0
  while i < st.size do
    let (k, S) := st[i]!
    let mut o := #[]
    for t in [false, true] do for c in [0:4] do
      let ks := R.step k c t; let l := c + (if t then 4 else 0)
      if ks.isEmpty then continue
      let S' := next S c t
      for k' in ks do
        let j := match ids[(k', S')]? with | some j => j | none => st.size
        if j == st.size then ids := ids.insert (k', S') j; st := st.push (k', S'); why := why.push (i, l)
        o := o.push (l, j)
    N := N.push o; i := i + 1
  let n := st.size
  -- the pieces that are needed, backwards from the accepting states; few pieces altogether
  let mut pre : Array (Array (Nat × Nat)) := Array.replicate n #[]
  for z in [0:n] do for (c, j) in N[z]! do pre := pre.modify j (·.push (c, z))
  let mut D : Array (Array (Nat × Nat)) := Array.replicate n #[]; let mut Q := #[]
  let mut todo : Array (Nat × Array (Nat × Nat)) := #[]
  for z in [0:n] do
    let (k, S) := st[z]!
    if R.acc k then
      let l := S.filter (cmpAcc A cs)
      if l.isEmpty then
        let mut w := []; let mut y := z
        while y != 0 do w := why[y]!.2 :: w; y := why[y]!.1
        throw s!"this word is in no class: {w}"
      todo := todo.push (z, l)
  while todo.size > 0 do
    let mut ct := Array.replicate (cs.size + 1) 0
    for (_, l) in todo do
      let mut seen : Array Nat := #[]
      for (x, _) in l do unless seen.contains x do seen := seen.push x; ct := ct.modify x (· + 1)
    let mut bst := 0
    for x in [0:ct.size] do if ct[x]! > ct[bst]! then bst := x
    let mut rest := #[]
    for (z, l) in todo do
      match l.find? (·.1 == bst) with
      | some p => D := D.set! z #[p]; Q := Q.push (z, p)
      | none => rest := rest.push (z, l)
    todo := rest
  let mut h := 0
  while h < Q.size do
    let (j, (x, q)) := Q[h]!; h := h + 1
    for (e, z) in pre[j]! do
      let ok := fun (y : Nat × Nat) => y.1 == x && (cmpStep A cs y (e % 4) (e ≥ 4)).contains q
      if D[z]!.any ok then continue
      match st[z]!.2.find? ok with
      | some y => D := D.modify z (·.push y); Q := Q.push (z, y)
      | none => throw "a piece was lost"
  let mut nx := Array.replicate (cs.size + 1) 0; let mut us := #[]
  for l in D do for (x, _) in l do if nx[x]! == 0 then us := us.push cs[x - 1]!; nx := nx.set! x us.size
  return ⟨st.map (·.1), D.map fun l => l.map fun (x, q) => (nx[x]!, q), N, us⟩

end KempeSearch
