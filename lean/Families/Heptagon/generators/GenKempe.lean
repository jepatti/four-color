import Std.Data.HashMap
/-! Lean port of kempe2_trunc.cpp (TRUNC=1, no width cap, no early exit): the symbolic Kempe step solver that finds a
class step's certificate. Input: the `.in` text (skip letter, W trace NFA, G trace NFA, limit, path); output: the `.c`
certificate text, byte for byte as the C program writes it. Untrusted: the kernel checks the certificate. -/
namespace GenKempe

structure TN where
  n : Nat
  fin : Nat
  start : Array Nat
  tr : Array (Array (Array Nat))      -- tr[f][e] (e = 0..3)
  rev : Array (Array (Nat × Nat))     -- rev[t] = (e, f) in input order

def readTN (xs : Array Nat) (pos : Nat) : TN × Nat := Id.run do
  let n := xs[pos]!; let ns := xs[pos+1]!; let fin := xs[pos+2]!; let nt := xs[pos+3]!
  let mut p := pos + 4
  let start := xs.extract p (p + ns); p := p + ns
  let mut tr : Array (Array (Array Nat)) := Array.replicate n (Array.replicate 4 #[])
  let mut rev : Array (Array (Nat × Nat)) := Array.replicate n #[]
  for _ in [0:nt] do
    let f := xs[p]!; let e := xs[p+1]!; let t := xs[p+2]!; p := p + 3
    tr := tr.modify f (·.modify e (·.push t))
    rev := rev.modify t (·.push (e, f))
  return (⟨n, fin, start, tr, rev⟩, p)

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
  /-- early LOSE (kempe2 EARLY=1): stop as soon as a start-to-final summary misses every good target trace -/
  early : Bool := false
  eW : ByteArray := ByteArray.empty
  eG : ByteArray := ByteArray.empty
  wfin : Nat := 0
  gfin : Nat := 0
  dead : Bool := false

abbrev M := StateM St

def intern (r : Array Nat) : M Nat := do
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
def comp (a b : Nat) : M Nat := do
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
  intern (unionSorted s.rels[a]! s.rels[b]!)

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
  intern (R.filter keep)

def add (kind key r0 : Nat) : M Unit := do
  if (← get).dead then return
  let r ← truncR key r0
  let s ← get
  if s.early && kind == 0 && key % s.Wn == s.wfin && s.eW[key / s.Wn]! != 0 &&
      !(s.rels[r]!.any fun x => s.eG[x / s.N]! != 0 && x % s.N == s.gfin) then
    set { s with dead := true }; return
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

/-- every whitespace-separated token as a number (a trailing "limit path" line, if present, is ignored) -/
def parseNats (txt : String) : Array Nat :=
  ((txt.split (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r')).filter (fun t => !t.isEmpty)).toArray.map
    fun t => t.toString.toNat?.getD 0

/-- solve one class step: `.in` text ↦ (verdict line, `.c` text) -/
def solve (inTxt : String) (emit : Bool := true) (early : Bool := false) : String × String := Id.run do
  let xs := parseNats inTxt
  let s := xs[0]!
  let (W, p1) := readTN xs 1
  let (G, _) := readTN xs p1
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
  let eW := ByteArray.mk ((Array.range Wn).map (fun x => if W.start.contains x then (1 : UInt8) else 0))
  let eG := ByteArray.mk ((Array.range N).map (fun x => if G.start.contains x then (1 : UInt8) else 0))
  let st0 := { st0 with early := early, wfin := W.fin, gfin := G.fin, eW := eW, eG := eG }
  let run : M (Array Nat) := do
    let mut D : Array Nat := #[0]
    for e in [1:4] do
      let mut r : Array Nat := #[]
      for i in [0:N] do
        for j in G.tr[i]![e]! do r := r.push (i * N + j)
      D := D.push (← intern (r.qsort (· < ·)))
    let bracket := fun (p1 p2 : Nat) (R : Option Nat) => do
      for (x, p0) in W.rev[p1]! do
        if x == s then continue
        for y in br do
          for p3 in W.tr[p2]![y]! do
            let a ← match R with | none => pure D[x]! | some R => comp D[x]! R
            let b ← match R with | none => pure D[oth x]! | some R => comp D[oth x]! R
            let u1 ← comp a D[y]!
            let u2 ← comp b D[oth y]!
            add 1 (p0 * Wn + p3) (← uni u1 u2)
    for p in [0:Wn] do
      for q in W.tr[p]![s]! do add 1 (p * Wn + q) D[s]!
      bracket p p none
    repeat
      let s ← get
      if s.dead || s.head ≥ s.todo.size then break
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
  if fs.dead then return (s!"LOSE early added {fs.cnt} rels {fs.rels.size}", "")
  -- verdict
  let mut lost := 0; let mut total := 0
  for p in W.start do
    for r in fs.Cl[p * Wn + W.fin]! do
      if !(fs.rels[r]!.any fun x => G.start.contains (x / N) && x % N == G.fin) then lost := lost + 1
  for key in [0:K] do total := total + fs.Cl[key]!.size + fs.At[key]!.size
  let verdict := s!"{if lost > 0 then "LOSE" else "WIN"} added {fs.cnt} kept {total} rels {fs.rels.size} lost {lost} merges 0"
  let mut out := s!"{s} {Wn} {N}\n"
  if !emit then return (verdict, "")
  for kind in [0, 1] do
    for key in [0:K] do
      for r in (if kind == 1 then fs.At[key]! else fs.Cl[key]!) do
        let R := fs.rels[r]!
        out := out ++ s!"{if kind == 1 then "A" else "C"} {key / Wn} {key % Wn} {R.size}"
        for x in R do out := out ++ s!" {x}"
        out := out ++ "\n"
  return (verdict, out)

end GenKempe
