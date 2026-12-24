module

public import Search.Nfa

public section

/-!
# Kempe steps

One Kempe step for all words of an automaton `W` at once: for every word and every way to pair its letters along two-colored chains, some
word of `G` has the same pairs. The solver collects, for every two states of `W`, relations between states of `G` that chains can force.
-/

namespace Search

/-- an automaton of color sums: `tr[f][e]` lists the targets of letter `e`, `rev[t]` the pairs `(e, f)` that lead to `t` -/
structure TN where
  n : Nat
  fin : Nat
  start : Array Nat
  tr : Array (Array (Array Nat))
  rev : Array (Array (Nat × Nat))
deriving Inhabited

def mkTN (n fin : Nat) (start : Array Nat) (edges : Array (Nat × Nat × Nat)) : TN := Id.run do
  let mut tr : Array (Array (Array Nat)) := Array.replicate n (Array.replicate 4 #[])
  let mut rev : Array (Array (Nat × Nat)) := Array.replicate n #[]
  for (f, e, t) in edges do
    tr := tr.modify f (·.modify e (·.push t))
    rev := rev.modify t (·.push (e, f))
  return ⟨n, fin, start, tr, rev⟩

def Trace.tn (t : Trace) : TN := mkTN t.n t.fin t.start <| Id.run do
  let mut es := #[]
  for i in [0:t.n] do for e in [1:4] do for j in (t.tr[i]!)[e]! do es := es.push (i, e, j)
  return es

/-! ### The solver -/

/-- words in the signature of a relation -/
def SW : Nat := 16

structure St where
  N : Nat
  Wn : Nat
  rels : Array (Array Nat) := #[]
  im : Std.HashMap (Array Nat) Nat := {}
  SG : Array UInt64 := #[]
  cm : Std.HashMap Nat Nat := {}
  Cl : Array (Array Nat)
  At : Array (Array Nat)
  ClS : Array (Array UInt64)
  AtS : Array (Array UInt64)
  Cs : ByteArray
  As : ByteArray
  Cend : Array (Array Nat)
  Astart : Array (Array Nat)
  todo : Array (Nat × Nat × Nat) := #[]
  head : Nat := 0
  cnt : Nat := 0
  FW : ByteArray
  BW : ByteArray

abbrev M := StateM St

def relId (r : Array Nat) : M Nat := do
  let s ← get
  match s.im[r]? with
  | some i => return i
  | none =>
    let id := s.rels.size
    let mut g : Array UInt64 := Array.replicate SW 0
    for x in r do
      let h : UInt64 := x.toUInt64 * 0x9E3779B97F4A7C15
      let b := ((h >>> 40) % (SW * 64).toUInt64).toNat
      g := g.modify (b >>> 6) (· ||| ((1 : UInt64) <<< (b &&& 63).toUInt64))
    set { s with im := s.im.insert r id, rels := s.rels.push r, SG := s.SG ++ g }
    return id

/-- relational composition (rows of a, then columns ascending), cached -/
def relComp (a b : Nat) : M Nat := do
  let s ← get
  let key := a * 4294967296 + b
  if let some i := s.cm[key]? then return i
  let N := s.N
  let A := s.rels[a]!; let B := s.rels[b]!
  let mut RS : Array Nat := Array.replicate (N + 1) 0
  for x in B do RS := RS.modify (x / N + 1) (· + 1)
  for i in [0:N] do RS := RS.set! (i + 1) (RS[i + 1]! + RS[i]!)
  let NW := (N + 63) / 64
  let mut BM : Array UInt64 := Array.replicate NW 0
  let mut out : Array Nat := #[]
  let mut p := 0
  while p < A.size do
    let i := A[p]! / N
    let mut lo := N; let mut hi : Int := -1
    while p < A.size && A[p]! / N == i do
      let j := A[p]! % N
      for t in [RS[j]!:RS[j + 1]!] do
        let c := B[t]! % N
        BM := BM.modify (c >>> 6) (· ||| ((1 : UInt64) <<< (c &&& 63).toUInt64))
        let w := c >>> 6
        if w < lo then lo := w
        if (w : Int) > hi then hi := w
      p := p + 1
    if hi ≥ 0 then
      for w in [lo:hi.toNat + 1] do
        let mut m := BM[w]!
        BM := BM.set! w 0
        while m != 0 do
          let bt := (m &&& (0 - m)).toNat.log2
          m := m &&& (m - 1)
          out := out.push (i * N + w * 64 + bt)
  let id ← relId out
  modify fun s => { s with cm := s.cm.insert key id }
  return id

def unionSorted (a b : Array Nat) : Array Nat := Id.run do
  let mut out := Array.mkEmpty (a.size + b.size)
  let mut i := 0; let mut j := 0
  while i < a.size || j < b.size do
    if j ≥ b.size || (i < a.size && a[i]! < b[j]!) then out := out.push a[i]!; i := i + 1
    else if i ≥ a.size || b[j]! < a[i]! then out := out.push b[j]!; j := j + 1
    else out := out.push a[i]!; i := i + 1; j := j + 1
  return out

def relUnion (a b : Nat) : M Nat := do
  let s ← get
  relId (unionSorted s.rels[a]! s.rels[b]!)

/-- `a ⊆ b` for sorted arrays -/
def includes (b a : Array Nat) : Bool := Id.run do
  let mut j := 0
  for x in a do
    while j < b.size && b[j]! < x do j := j + 1
    if j ≥ b.size || b[j]! != x then return false
    j := j + 1
  return true

def subI (rels : Array (Array Nat)) (a b : Nat) : Bool :=
  a == b || (rels[a]!.size ≤ rels[b]!.size && includes rels[b]! rels[a]!)

def truncR (key r : Nat) : M Nat := do
  let s ← get
  let p := key / s.Wn; let q := key % s.Wn; let N := s.N
  let R := s.rels[r]!
  let keep := fun (x : Nat) => s.FW[p * N + x / N]! != 0 && s.BW[q * N + x % N]! != 0
  if R.all keep then return r
  relId (R.filter keep)

def addRel (kind key r0 : Nat) : M Unit := do
  let r ← truncR key r0
  let s ← get
  let S := if kind == 1 then s.At[key]! else s.Cl[key]!
  let Q := if kind == 1 then s.AtS[key]! else s.ClS[key]!
  let gr := s.SG.extract (r * SW) (r * SW + SW)
  let n := S.size
  for t in [0:n] do
    let mut ok := true
    for i in [0:SW] do
      if Q[t * SW + i]! &&& ~~~gr[i]! != 0 then ok := false; break
    if ok && subI s.rels S[t]! r then return
  let mut S2 : Array Nat := Array.mkEmpty (n + 1)
  let mut Q2 : Array UInt64 := Array.mkEmpty ((n + 1) * SW)
  for t in [0:n] do
    let mut ok := true
    for i in [0:SW] do
      if gr[i]! &&& ~~~Q[t * SW + i]! != 0 then ok := false; break
    if ok && subI s.rels r S[t]! then continue
    S2 := S2.push S[t]!
    Q2 := Q2 ++ Q.extract (t * SW) (t * SW + SW)
  S2 := S2.push r; Q2 := Q2 ++ gr
  let Wn := s.Wn
  modify fun s =>
    let s := if kind == 1 then { s with At := s.At.set! key S2, AtS := s.AtS.set! key Q2 }
             else { s with Cl := s.Cl.set! key S2, ClS := s.ClS.set! key Q2 }
    let s := if kind == 0 && s.Cs[key]! == 0 then
        { s with Cs := s.Cs.set! key 1, Cend := s.Cend.modify (key % Wn) (·.push key) }
      else if kind == 1 && s.As[key]! == 0 then
        { s with As := s.As.set! key 1, Astart := s.Astart.modify (key / Wn) (·.push key) }
      else s
    { s with cnt := s.cnt + 1, todo := s.todo.push (kind, key, r) }

/-- what a solver finds: relations `(p, q, R)` for closed stretches from `p` to `q`, and for the ones that do not split; an entry of `R` is
`i * N + j` for states `i, j` of `G` -/
structure Cert where
  C : Array (Nat × Nat × Array Nat)
  A : Array (Nat × Nat × Array Nat)
deriving Inhabited

/-- solve one step that skips the letter `s`; `none` if some word is lost. `early` gives the verdict only -/
def solve (s : Nat) (W G : TN) (early : Bool := false) : Option Cert := Id.run do
  let N := G.n; let Wn := W.n
  let br := #[1, 2, 3].filter (· != s)
  let oth := fun (e : Nat) => if e == br[0]! then br[1]! else br[0]!
  -- product pruning tables
  let mut FW := ByteArray.mk (Array.replicate (Wn * N) 0)
  let mut BW := ByteArray.mk (Array.replicate (Wn * N) 0)
  let mut st : Array (Nat × Nat) := #[]
  for p in W.start do
    for i in G.start do
      if FW[p * N + i]! == 0 then FW := FW.set! (p * N + i) 1; st := st.push (p, i)
  while !st.isEmpty do
    let (p, i) := st.back!; st := st.pop
    for e in [1:4] do
      for q in W.tr[p]![e]! do
        for e2 in [1:4] do
          if (e == s) != (e2 == s) then continue
          for j in G.tr[i]![e2]! do
            if FW[q * N + j]! == 0 then FW := FW.set! (q * N + j) 1; st := st.push (q, j)
  BW := BW.set! (W.fin * N + G.fin) 1; st := #[(W.fin, G.fin)]
  while !st.isEmpty do
    let (q, j) := st.back!; st := st.pop
    for (we, p) in W.rev[q]! do
      for (ge, i) in G.rev[j]! do
        if (we == s) != (ge == s) then continue
        if BW[p * N + i]! == 0 then BW := BW.set! (p * N + i) 1; st := st.push (p, i)
  let K := Wn * Wn
  let st0 : St := { N := N, Wn := Wn, Cl := Array.replicate K #[], At := Array.replicate K #[], ClS := Array.replicate K #[], AtS := Array.replicate K #[], Cs := ByteArray.mk (Array.replicate K 0), As := ByteArray.mk (Array.replicate K 0), Cend := Array.replicate Wn #[], Astart := Array.replicate Wn #[], FW := FW, BW := BW }
  let run : M (Array Nat × Bool) := do
    let mut D : Array Nat := #[0]
    for e in [1:4] do
      let mut r : Array Nat := #[]
      for i in [0:N] do
        for j in G.tr[i]![e]! do r := r.push (i * N + j)
      D := D.push (← relId (r.qsort (· < ·)))
    let bracket := fun (p1 p2 : Nat) (R : Option Nat) => do
      for (x, p0) in W.rev[p1]! do
        if x == s then continue
        for y in br do
          for p3 in W.tr[p2]![y]! do
            let a ← match R with | none => pure D[x]! | some R => relComp D[x]! R
            let b ← match R with | none => pure D[oth x]! | some R => relComp D[oth x]! R
            let u1 ← relComp a D[y]!
            let u2 ← relComp b D[oth y]!
            addRel 1 (p0 * Wn + p3) (← relUnion u1 u2)
    for p in [0:Wn] do
      for q in W.tr[p]![s]! do addRel 1 (p * Wn + q) D[s]!
      bracket p p none
    repeat
      let s ← get
      if s.head ≥ s.todo.size then break
      let (kind, key, r) := s.todo[s.head]!
      set { s with head := s.head + 1 }
      let S := if kind == 1 then s.At[key]! else s.Cl[key]!
      if !S.contains r then continue
      let p := key / Wn; let q := key % Wn
      if early && kind == 0 && q == W.fin && W.start.contains p &&
          !((← get).rels[r]!.any fun x => G.start.contains (x / N) && x % N == G.fin) then return (D, true)
      if kind == 1 then
        addRel 0 key r
        let ks := (← get).Cend[p]!
        for k1 in ks do
          let L := (← get).Cl[k1]!
          for r1 in L do addRel 0 ((k1 / Wn) * Wn + q) (← relComp r1 r)
      else
        bracket p q (some r)
        let ks := (← get).Astart[q]!
        for k2 in ks do
          let L := (← get).At[k2]!
          for r2 in L do addRel 0 (p * Wn + k2 % Wn) (← relComp r r2)
    return (D, false)
  let ((_, bad), fs) := run.run st0
  if bad then return none
  for p in W.start do
    for r in fs.Cl[p * Wn + W.fin]! do
      if !(fs.rels[r]!.any fun x => G.start.contains (x / N) && x % N == G.fin) then return none
  let list := fun (A : Array (Array Nat)) => (Array.range K).flatMap fun key => A[key]!.map fun r => (key / Wn, key % Wn, fs.rels[r]!)
  return some (if early then ⟨#[], #[]⟩ else ⟨list fs.Cl, list fs.At⟩)

end Search
