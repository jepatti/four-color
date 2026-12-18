import Std.Data.HashMap
import Std.Data.HashSet
/-! Port of the port's tools/residual.c (validated Kempe-closure engine + residual certificate extraction).
`residual n good ctr` returns the text residual.c writes to `$EMIT` (entries `E ...` and chord lists `OK ...`).
Inputs: the stored good traces and the stored contract traces, as base-3 indices over the first m = n-1 digits
(digit d ↦ d - 1), exactly the GOOD / CTR lines of cpc.py's .in file. -/
namespace GenResidual

set_option compiler.extract_closed false in
@[noinline] unsafe def tickU (m : String) (x : Nat) : Nat := unsafeBaseIO (do let t ← IO.monoMsNow; (IO.eprintln s!"[{t}] {m}").catchExceptions (fun _ => pure ()); pure x)
@[implemented_by tickU] def tick (_m : String) (x : Nat) : Nat := x

def perm6 : Array (Array Nat) := #[#[0,1,2,3], #[0,1,3,2], #[0,2,1,3], #[0,2,3,1], #[0,3,1,2], #[0,3,2,1]]

structure Ctx where
  n : Nat
  m : Nat
  N : Nat
  pw3 : Array Nat
  dg : ByteArray          -- dg[idx*n + p], digits 1..3, p = m the completion (0 if improper)
  pidx : Array (Array Nat)

@[inline] def Ctx.d (c : Ctx) (idx p : Nat) : Nat := c.dg[idx * c.n + p]!.toNat

def mkCtx (n : Nat) : Ctx := Id.run do
  let m := n - 1
  let pw3 := (Array.range 21).map (3 ^ ·)
  let N := pw3[m]!
  let mut dg := ByteArray.mk (Array.replicate (N * n) 0)
  for idx in [0:N] do
    let mut t := idx; let mut x := 0
    for p in [0:m] do
      let d := t % 3 + 1
      dg := dg.set! (idx * n + p) d.toUInt8; x := x ^^^ d; t := t / 3
    dg := dg.set! (idx * n + m) x.toUInt8
  let mut pidx : Array (Array Nat) := #[]
  for g in [0:6] do
    let pg := perm6[g]!
    let mut row := Array.replicate N 0
    for idx in [0:N] do
      let mut j := 0
      for p in [0:m] do j := j + (pg[dg[idx * n + p]!.toNat]! - 1) * pw3[p]!
      row := row.set! idx j
    pidx := pidx.push row
  return ⟨n, m, N, pw3, dg, pidx⟩

/-- signed flip delta of position p (2 <-> 3) for trace idx; 0 at the completion -/
@[inline] def Ctx.dl (c : Ctx) (idx p : Nat) : Int :=
  if p < c.m then (if c.d idx p == 2 then (c.pw3[p]! : Int) else -(c.pw3[p]! : Int)) else 0

partial def chordsGo (c : Ctx) (idx p : Nat) (out : Array Nat) : Array Nat :=
  if p < c.n then chordsGo c idx (p + 1) (if c.d idx p != 1 then out.push p else out) else out

/-- the chord positions (digits ≠ 1, completion included) of trace idx -/
def Ctx.chords (c : Ctx) (idx : Nat) : Array Nat := chordsGo c idx 0 (Array.mkEmpty c.n)

/-- all 2^np flip targets of base under the deltas fd, in mask order -/
@[inline] def flipIdx (base : Nat) (fd : Array Int) (mk : UInt32) : Nat := Id.run do
  let mut v : Int := base
  for i in [0:fd.size] do if (mk >>> i.toUInt32) &&& 1 == 1 then v := v + fd[i]!
  return v.toNat

/-- every flip target of v under the delta list avoids `ban` (order-free: a pure conjunction) -/
partial def allFlipsL (ban : ByteArray) (v : Int) : List Int → Bool
  | [] => ban[v.toNat]! == 0
  | d :: ds => allFlipsL ban v ds && allFlipsL ban (v + d) ds

/-- residual.c `rec`: is there a non-crossing matching all of whose flips avoid `ban`?
The open-chord stack is packed 4 bits per entry in `stk` (chord count ≤ 15), `sp` = its depth. -/
partial def recW (c : Ctx) (ban : ByteArray) (base : Nat) (ch : Array Nat) (i : Nat) (stk : UInt64) (sp : Nat)
    (fd : List Int) : Bool :=
  if i == ch.size then allFlipsL ban base fd
  else
    (sp + 2 ≤ ch.size - i && recW c ban base ch (i + 1) ((stk <<< 4) ||| i.toUInt64) (sp + 1) fd) ||
    (sp > 0 && recW c ban base ch (i + 1) (stk >>> 4) (sp - 1)
      ((c.dl base ch[(stk &&& 15).toNat]! + c.dl base ch[i]!) :: fd))

def hasw (c : Ctx) (ban : ByteArray) (idx : Nat) : Bool :=
  if c.d idx c.m == 0 then false else
  let ch := c.chords idx
  if ch.size % 2 == 1 then false else recW c ban idx ch 0 0 0 []

/-- the live traces with no matching whose flips all avoid `banned` (one closure round) -/
partial def deadSweep (c : Ctx) (banned ctu : ByteArray) (i : Nat) (acc : Array Nat) : Array Nat :=
  if i < c.N then deadSweep c banned ctu (i + 1) (if ctu[i]! != 0 && !hasw c banned i then acc.push i else acc) else acc

/-- mark the depth-1 targets of `idx` (I+ic, I+ia, I+ic+ia over every rotation and odd span): the relation
is symmetric, so these are the traces whose depth-1 test can change when `idx` enters the closure. -/
def markD1 (c : Ctx) (dirty : ByteArray) (idx : Nat) : ByteArray := Id.run do
  let mut d := dirty
  if c.d idx c.m == 0 then return d
  let nz := c.chords idx
  let k := nz.size
  let I := (idx : Int)
  for a in [0:k] do
    let p := nz[a]!
    let mut b := 1
    while b < k do
      let q := nz[(a + b) % k]!
      let ic := c.dl idx p + c.dl idx q
      let mut ia : Int := 0
      for j in [1:b] do ia := ia + c.dl idx nz[(a + j) % k]!
      d := d.set! (I + ic).toNat 1; d := d.set! (I + ia).toNat 1; d := d.set! (I + ic + ia).toNat 1
      b := b + 2
  return d

/-- the state of the certificate extraction (`rec2` / `scan_flips`) -/
structure St where
  inV : ByteArray
  need : Array Nat
  wit : Array Nat
  recording : Bool

structure Sc where
  kh1 : ByteArray
  orb : Array Int
  curRank : Int

@[inline] def score (sc : Sc) (inV : ByteArray) (idx : Nat) : Int :=
  if sc.kh1[idx]! != 0 then 0
  else let o := sc.orb[idx]!
    if o ≥ sc.curRank || o < 0 then 1000000
    else if inV[idx]! != 0 then 2 else 3 + o

def scanFlips (sc : Sc) (base : Nat) (fd : Array Int) (s : St) : Bool × St := Id.run do
  let mut bs : Int := 1000000; let mut bi : Int := -1
  let tot : UInt32 := (1 : UInt32) <<< fd.size.toUInt32
  let mut mk : UInt32 := 0
  while mk < tot do
    let idx := flipIdx base fd mk
    mk := mk + 1
    let v := score sc s.inV idx
    if v < bs then
      bs := v; bi := idx
      if v == 0 then break
  if bi < 0 || bs ≥ 1000000 then return (false, s)
  let b := bi.toNat
  let mut s := s
  if bs > 0 then
    if s.inV[b]! == 0 && sc.kh1[b]! == 0 then
      s := { s with inV := s.inV.set! b 1, need := s.need.push b }
  if s.recording then
    unless s.wit.contains b do s := { s with wit := s.wit.push b }
  return (true, s)

partial def rec2 (c : Ctx) (sc : Sc) (base : Nat) (ch : Array Nat) (i : Nat) (stk : List Nat) (fd : Array Int)
    (s : St) : Bool × St :=
  if i == ch.size then scanFlips sc base fd s
  else Id.run do
    let rem := ch.size - i
    let mut ok := true; let mut s := s
    if stk.length + 1 ≤ rem - 1 then
      let (o, s') := rec2 c sc base ch (i + 1) (i :: stk) fd s
      s := s'; if !o then ok := false
    match stk with
    | [] => pure ()
    | o :: rest =>
      let (r, s') := rec2 c sc base ch (i + 1) rest (fd.push (c.dl base ch[o]! + c.dl base ch[i]!)) s
      s := s'; if !r then ok := false
    return (ok, s)

/-- depth-1 test of residual.c: for some rotation a, every odd span b has one of I+ic, I+ia, I+ic+ia in kh1
(ia accumulated incrementally: two more chord deltas per step of b) -/
partial def d1b (c : Ctx) (kh1 : ByteArray) (idx : Nat) (nz : Array Nat) (I : Int) (a : Nat) (dp : Int) (b : Nat) (ia : Int) : Bool :=
  let k := nz.size
  if b ≥ k then true else
  let ic := dp + c.dl idx nz[(a + b) % k]!
  if kh1[(I + ic).toNat]! != 0 || kh1[(I + ia).toNat]! != 0 || kh1[(I + ic + ia).toNat]! != 0 then
    d1b c kh1 idx nz I a dp (b + 2) (ia + c.dl idx nz[(a + b) % k]! + c.dl idx nz[(a + b + 1) % k]!)
  else false

partial def d1a (c : Ctx) (kh1 : ByteArray) (idx : Nat) (nz : Array Nat) (I : Int) (a : Nat) : Bool :=
  if a < nz.size then d1b c kh1 idx nz I a (c.dl idx nz[a]!) 1 0 || d1a c kh1 idx nz I (a + 1) else false

/-- the text residual.c writes to `$EMIT` (or an error if the contract stays live) -/
def residual (n : Nat) (goodS ctrS : Array Nat) : Except String String := Id.run do
  let c := mkCtx n
  let N := c.N; let m := c.m
  let proper := fun (i : Nat) => c.d i m != 0
  let mut good := ByteArray.mk (Array.replicate N 0)
  for t in goodS do for g in [0:6] do good := good.set! ((c.pidx[g]!)[t]!) 1
  let mut ctrset := ByteArray.mk (Array.replicate N 0)
  for t in ctrS do for g in [0:6] do ctrset := ctrset.set! ((c.pidx[g]!)[t]!) 1
  let mut ctu := ByteArray.mk ((Array.range N).map fun i => if proper i then 1 else 0)
  let mut banned := good
  let mut rnk : Array Int := (Array.range N).map fun i => if good[i]! != 0 then 0 else -1
  -- incremental: a live trace is re-tested only when one of its flip targets was banned in the last round
  for r in [1:401] do
    let dead := deadSweep c banned ctu 0 #[]
    for i in dead do
      ctu := ctu.set! i 0
      if rnk[i]! < 0 then rnk := rnk.set! i r
      for g in [0:6] do
        let b := (c.pidx[g]!)[i]!
        if banned[b]! == 0 then
          banned := banned.set! b 1
    if dead.isEmpty then break
  for i in [0:tick "closure done" N] do
    if ctrset[i]! != 0 && ctu[i]! != 0 then return .error "contract still live: no certificate"
  let orb : Array Int := (Array.range N).map fun i => Id.run do
    let mut b : Int := 1000000
    for g in [0:6] do
      let rr := rnk[(c.pidx[g]!)[i]!]!
      if rr ≥ 0 && rr < b then b := rr
    return if b == 1000000 then -1 else b
  -- depth-1 restricted closure
  let mut kh1 := good
  let mut dirty1 := ByteArray.mk (Array.replicate (tick "orb done" N) 1)
  for _r in [1:127] do
    let mut newc : Array Nat := #[]
    for idx in [0:N] do
      if dirty1[idx]! == 0 || !proper idx || kh1[idx]! != 0 then continue
      let found := d1a c kh1 idx (c.chords idx) (idx : Int) 0
      if found then newc := newc.push idx
    if newc.isEmpty then break
    dirty1 := ByteArray.mk (Array.replicate N 0)
    for idx in newc do
      for g in [0:6] do
        let b := (c.pidx[g]!)[idx]!
        if kh1[b]! == 0 then
          kh1 := kh1.set! b 1
          dirty1 := markD1 c dirty1 b
  -- emit
  let mut isEntry := ByteArray.mk (Array.replicate (tick "kh1 done" N) 0)
  let mut entries : Array Nat := #[]
  let mut st : St := ⟨ByteArray.mk (Array.replicate N 0), #[], #[], false⟩
  for i in [0:N] do
    if ctrset[i]! != 0 && proper i && kh1[i]! == 0 then st := { st with inV := st.inV.set! i 1, need := st.need.push i }
  let mut qi := 0
  while qi < st.need.size do
    let t := st.need[qi]!
    let mut best := t
    let mut br : Int := if rnk[t]! < 0 then 1000000 else rnk[t]!
    for g in [0:6] do
      let u := (c.pidx[g]!)[t]!
      let rr : Int := if rnk[u]! < 0 then 1000000 else rnk[u]!
      if rr < br then br := rr; best := u
    if isEntry[best]! == 0 then isEntry := isEntry.set! best 1; entries := entries.push best
    let sc : Sc := ⟨kh1, orb, br⟩
    let (_, s') := rec2 c sc best (c.chords best) 0 [] #[] { st with recording := false }
    st := s'
    qi := qi + 1
  let mut out : Array String := #[s!"ring {n} entries {tick "need done" entries.size}"]
  for u in entries do
    let r : Int := if rnk[u]! < 0 then 0 else rnk[u]!
    let sc : Sc := ⟨kh1, orb, r⟩
    let mut wit : Array Nat := #[]
    if r > 0 then
      let (ok, s') := rec2 c sc u (c.chords u) 0 [] #[] { st with wit := #[], recording := true }
      if !ok then return .error s!"entry {u} unjustified"
      st := { s' with recording := false }
      wit := s'.wit
    else wit := #[u]
    let digs := String.ofList ((List.range n).map fun p => Char.ofNat (48 + c.d u p))
    let mut line := s!"E {digs} {r} {wit.size}"
    for w in wit do
      let mut mask := 0
      for p in [0:m] do if c.d u p != c.d w p then mask := mask ||| (1 <<< p)
      if c.d u m != c.d w m then mask := mask ||| (1 <<< m)
      if kh1[w]! != 0 then line := line ++ s!" G {mask}"
      else
        let mut gg : Int := -1
        for g in [0:6] do
          let v := (c.pidx[g]!)[w]!
          if isEntry[v]! != 0 && rnk[v]! ≥ 0 && rnk[v]! < r then gg := g; break
        if gg < 0 then return .error s!"witness {w} has no entry below rank {r}"
        line := line ++ s!" P {mask} {gg}"
    out := out.push line
  for q in [0:tick "entries done" n] do
    for p in [q+1:n] do
      let mut lst : Array Nat := #[]
      for ei in [0:entries.size] do
        let u := entries[ei]!
        let r : Int := if rnk[u]! < 0 then 0 else rnk[u]!
        if c.d u q == 1 || c.d u p == 1 then continue
        let mut ia : Int := 0; let mut cntin := 0
        for rr in [q+1:p] do
          if c.d u rr != 1 then cntin := cntin + 1; ia := ia + c.dl u rr
        if cntin % 2 == 1 then continue
        let ic := c.dl u q + c.dl u p
        let U := (u : Int)
        let mut ok := false
        for v in [U + ic, U + ia, U + ic + ia] do
          if ok then break
          let v := v.toNat
          if kh1[v]! != 0 then ok := true; break
          for g in [0:6] do
            let vv := (c.pidx[g]!)[v]!
            if isEntry[vv]! != 0 && rnk[vv]! ≥ 0 && rnk[vv]! < r then ok := true; break
        if ok then lst := lst.push ei
      out := out.push (s!"OK {q} {p} {lst.size}" ++ String.join (lst.toList.map (s!" {·}")))
  return .ok ("\n".intercalate out.toList ++ "\n")

end GenResidual
