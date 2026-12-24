module

public import KempeSearch.Net

public section

/-!
# The search for one Kempe step

The letters are the differences of neighboring ring colors. The skip letter `1` stays; the other two letters may be exchanged on both ends of
a bracket. For two states `p`, `q` of the source automaton, a relation on the states of the target automaton says which pairs of states an answer
can join, whatever the brackets between them are. `solve` computes these relations, the least ones only, for closed parts (`Cl`) and for
single letters or outermost brackets (`At`), until nothing new appears. Nothing here is trusted.
-/

namespace KempeSearch.Solve
open KempeSearch

def SW : Nat := 16

/-- a relation, four bytes per entry (a quarter to a half of the memory of an array of numbers) -/
abbrev Rel := ByteArray

@[inline] def Rel.at' (b : ByteArray) (k : Nat) : Nat :=
  (b.get! (4 * k)).toNat + (b.get! (4 * k + 1)).toNat * 256 + (b.get! (4 * k + 2)).toNat * 65536

def packR (r : Array Nat) : ByteArray := Id.run do
  let mut o := ByteArray.emptyWithCapacity (4 * r.size)
  for x in r do o := (((o.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push 0
  return o

def unpackR (b : ByteArray) : Array Nat := Id.run do
  let n := b.size / 4
  let mut o := Array.mkEmpty n
  for k in [0:n] do o := o.push (Rel.at' b k)
  return o

structure St where
  N : Nat
  Wn : Nat
  rels : Array ByteArray := #[]
  im : Std.HashMap ByteArray Nat := {}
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

def intern (r : Array Nat) : M Nat := do
  let s ← get
  let rb := packR r
  match s.im[rb]? with
  | some i => return i
  | none =>
    let id := s.rels.size
    let mut g : Array UInt64 := Array.replicate SW 0
    for x in r do
      let h : UInt64 := x.toUInt64 * 0x9E3779B97F4A7C15
      let b := ((h >>> 40) % (SW * 64).toUInt64).toNat
      g := g.modify (b >>> 6) (· ||| ((1 : UInt64) <<< (b &&& 63).toUInt64))
    set { s with im := s.im.insert rb id, rels := s.rels.push rb, SG := s.SG ++ g }
    return id

/-- relational composition (rows of a, then columns ascending), cached -/
def comp (a b : Nat) : M Nat := do
  let s ← get
  let key := a * 4294967296 + b
  if let some i := s.cm[key]? then return i
  let N := s.N
  let A := unpackR s.rels[a]!; let B := unpackR s.rels[b]!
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
  let id ← intern out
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

def uni (a b : Nat) : M Nat := do
  let s ← get
  if a == b then return a
  intern (unionSorted (unpackR s.rels[a]!) (unpackR s.rels[b]!))

/-- `a ⊆ b` for sorted arrays -/
def includes (b a : ByteArray) : Bool := Id.run do
  let mut j := 0
  let n := b.size / 4
  for k in [0:a.size / 4] do
    let x := Rel.at' a k
    while j < n && Rel.at' b j < x do j := j + 1
    if j ≥ n || Rel.at' b j != x then return false
    j := j + 1
  return true

def subI (rels : Array ByteArray) (a b : Nat) : Bool :=
  a == b || (rels[a]!.size ≤ rels[b]!.size && includes rels[b]! rels[a]!)

def add (kind key r0 : Nat) : M Unit := do
  let r := r0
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

/-- the relations that were found, and for each pair of source states the relations in use -/
structure Cert where
  rels : Array ByteArray                      -- entries `i * N + j`
  lines : Array (Bool × Nat × Nat × Nat)      -- atom?, source states, relation
  deriving Inhabited

/-- the skip letter is `1`. From the source automaton `W` and the target automaton `G`: is every word of `W` won, some counts, the certificate -/
def solve (W G : Net) : Bool × String × Cert := Id.run do
  let s := 1
  let N := G.n; let Wn := W.n
  let br := #[1, 2, 3].filter (· != s)
  let ty := fun (e : Nat) => (e - 1) % 3 + 1
  let tg := fun (e : Nat) => (e - 1) / 3
  let oth := fun (e : Nat) => (if ty e == br[0]! then br[1]! else br[0]!) + 3 * tg e
  let ys := #[br[0]!, br[1]!, br[0]! + 3, br[1]! + 3]
  -- product pruning tables
  let mut FW := ByteArray.mk (Array.replicate (Wn * N) 0)
  let mut BW := ByteArray.mk (Array.replicate (Wn * N) 0)
  let mut st : Array (Nat × Nat) := #[]
  for p in W.start do
    for i in G.start do
      if FW[p * N + i]! == 0 then FW := FW.set! (p * N + i) 1; st := st.push (p, i)
  while !st.isEmpty do
    let (p, i) := st.back!; st := st.pop
    for e in [1:7] do
      for q in W.tr[p]![e]! do
        for e2 in [1:7] do
          if tg e != tg e2 || (ty e == s) != (ty e2 == s) || (ty e == s && ty e2 != s) then continue
          for j in G.tr[i]![e2]! do
            if FW[q * N + j]! == 0 then FW := FW.set! (q * N + j) 1; st := st.push (q, j)
  BW := BW.set! (W.fin * N + G.fin) 1; st := #[(W.fin, G.fin)]
  while !st.isEmpty do
    let (q, j) := st.back!; st := st.pop
    for (we, p) in W.rev[q]! do
      for (ge, i) in G.rev[j]! do
        if tg we != tg ge || (ty we == s) != (ty ge == s) then continue
        if BW[p * N + i]! == 0 then BW := BW.set! (p * N + i) 1; st := st.push (p, i)
  let K := Wn * Wn
  let st0 : St := { N := N, Wn := Wn, Cl := Array.replicate K #[], At := Array.replicate K #[], ClS := Array.replicate K #[], AtS := Array.replicate K #[], Cs := ByteArray.mk (Array.replicate K 0), As := ByteArray.mk (Array.replicate K 0), Cend := Array.replicate Wn #[], Astart := Array.replicate Wn #[], FW := FW, BW := BW }
  let run : M (Array Nat) := do
    let mut D : Array Nat := #[0]
    for e in [1:7] do
      let mut r : Array Nat := #[]
      for i in [0:N] do
        for j in G.tr[i]![e]! do r := r.push (i * N + j)
      D := D.push (← intern (r.qsort (· < ·)))
    let bracket := fun (p1 p2 : Nat) (R : Option Nat) => do
      for (x, p0) in W.rev[p1]! do
        if ty x == s then continue
        for y in ys do
          for p3 in W.tr[p2]![y]! do
            let a ← match R with | none => pure D[x]! | some R => comp D[x]! R
            let b ← match R with | none => pure D[oth x]! | some R => comp D[oth x]! R
            let u1 ← comp a D[y]!
            let u2 ← comp b D[oth y]!
            add 1 (p0 * Wn + p3) (← uni u1 u2)
    for p in [0:Wn] do
      for q in W.tr[p]![s]! do add 1 (p * Wn + q) D[s]!
      for q in W.tr[p]![s + 3]! do add 1 (p * Wn + q) D[s + 3]!
      bracket p p none
    repeat
      let s ← get
      if s.head ≥ s.todo.size then break
      let (kind, key, r) := s.todo[s.head]!
      set { s with head := s.head + 1 }
      let S := if kind == 1 then s.At[key]! else s.Cl[key]!
      if !S.contains r then continue
      let p := key / Wn; let q := key % Wn
      if kind == 1 then
        add 0 key r
        let ks := (← get).Cend[p]!
        for k1 in ks do
          let L := (← get).Cl[k1]!
          for r1 in L do add 0 ((k1 / Wn) * Wn + q) (← comp r1 r)
      else
        bracket p q (some r)
        let ks := (← get).Astart[q]!
        for k2 in ks do
          let L := (← get).At[k2]!
          for r2 in L do add 0 (p * Wn + k2 % Wn) (← comp r r2)
    return D
  let (_, fs) := run.run st0
  -- verdict
  let mut lost := 0; let mut total := 0
  for p in W.start do
    for r in fs.Cl[p * Wn + W.fin]! do
      if !((unpackR fs.rels[r]!).any fun x => G.start.contains (x / N) && x % N == G.fin) then lost := lost + 1
  for key in [0:K] do total := total + fs.Cl[key]!.size + fs.At[key]!.size
  let mut out := #[]
  for kind in [0, 1] do
    for key in [0:K] do
      for r in (if kind == 1 then fs.At[key]! else fs.Cl[key]!) do out := out.push (kind == 1, key / Wn, key % Wn, r)
  return (lost == 0, s!"added {fs.cnt} kept {total} relations {fs.rels.size} lost {lost}", ⟨fs.rels, out⟩)

end KempeSearch.Solve
