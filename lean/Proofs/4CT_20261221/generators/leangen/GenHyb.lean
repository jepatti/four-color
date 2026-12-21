import GenBulk
import GenResidual
/-! Port of the port's hybrid-certificate generators: scripts/certdata.py, scripts/bulkspace.py,
scripts/gen_maskc_jobs.py and the low-memory scripts/gen_hybt_jobs.py (low-memory grouped
form), for one configuration. Input: the bulk planes (GenBulk.planes) and the residual certificate text
(GenResidual.residual). Output: the mask-walk module and the hybrid bridge module(s), in the port's format
(`Cfg<idx>` / `Hyb<idx>` names; callers rename). -/
namespace GenHyb
open GenBulk

/-- set-bit loops: one `&&& (m - 1)` per SET bit (never bit-by-bit division: O(N²) on wide masks) -/
partial def popcAux (m c : Nat) : Nat := if m == 0 then c else popcAux (m &&& (m - 1)) (c + 1)
def popcount (x : Nat) : Nat := popcAux x 0
partial def bitsAux (m : Nat) (acc : Array Nat) : Array Nat :=
  if m == 0 then acc else
    let rest := m &&& (m - 1)
    bitsAux rest (acc.push (Nat.log2 (m ^^^ rest)))
def bits (x : Nat) : Array Nat := bitsAux x #[]

/-- the number with exactly the bits `idxs` set: limbs, then a balanced merge (O(N log N), not O(N²)) -/
partial def natOfLimbs (l : Array UInt64) (lo hi : Nat) : Nat :=
  if hi - lo == 1 then l[lo]!.toNat
  else if hi ≤ lo then 0
  else
    let mid := (lo + hi) / 2
    natOfLimbs l lo mid ||| (natOfLimbs l mid hi <<< (64 * (mid - lo)))
def natOfIdx (idxs : Array Nat) : Nat := Id.run do
  if idxs.isEmpty then return 0
  let top := idxs.foldl max 0
  let mut l : Array UInt64 := Array.replicate (top / 64 + 1) 0
  for i in idxs do l := l.modify (i / 64) (· ||| ((1 : UInt64) <<< (i % 64).toUInt64))
  return natOfLimbs l 0 l.size

/-- `Σ vals[t] <<< (width * t)` (each value < 2^width, width ≤ 64), via limbs -/
def packFields (vals : Array Nat) (width : Nat) : Nat := Id.run do
  if vals.isEmpty then return 0
  let total := width * vals.size
  let mut l : Array UInt64 := Array.replicate (total / 64 + 2) 0
  for t in [0:vals.size] do
    let v := vals[t]!
    let b := width * t
    let lo := (v % 2 ^ (64 - b % 64)) <<< (b % 64)
    l := l.modify (b / 64) (· ||| lo.toUInt64)
    let hi := v >>> (64 - b % 64)
    if hi != 0 then l := l.modify (b / 64 + 1) (· ||| hi.toUInt64)
  return natOfLimbs l 0 l.size

/-- lowercase hex, 64-bit limb by limb (never `Nat.toDigits` on wide numbers) -/
def hexOf (x : Nat) : String := Id.run do
  if x == 0 then return "0"
  let hd := "0123456789abcdef".toList.toArray
  let mut limbs : Array UInt64 := #[]
  let mut y := x
  while y > 0 do limbs := limbs.push (y % 2 ^ 64).toUInt64; y := y >>> 64
  let mut out : Array Char := #[]
  let mut started := false
  for k in [0:limbs.size] do
    let l := limbs[limbs.size - 1 - k]!
    for t in [0:16] do
      let v := ((l >>> (4 * (15 - t).toUInt64)) &&& 15).toNat
      if started || v != 0 then started := true; out := out.push hd[v]!
  return String.ofList out.toList

/-- certdata.M_lit / gen_maskc_jobs.L: a numeral, chunked (2^14 bits) when wide -/
def Mlit (x : Nat) : String :=
  if x < 2 ^ 16384 then "0x" ++ hexOf x else Id.run do
    let mut ch := #[]; let mut y := x
    while y > 0 do
      ch := ch.push ("0x" ++ hexOf (y % 2 ^ 16384)); y := y / 2 ^ 16384
    return "bignat% [" ++ ", ".intercalate ch.toList ++ "]"

/-! ### certdata.py -/
structure Ans where
  kind : Char      -- 'G' or 'P'
  mask : Nat
  pk : Nat
deriving Inhabited
structure Ent where
  trace : String
  rank : Nat
  ans : Array Ans
deriving Inhabited

def readCert (txt : String) : Nat × Array Ent := Id.run do
  let mut ring := 0; let mut es := #[]
  for line in txt.splitOn "\n" do
    let f := (line.splitOn " ").filter (· ≠ "") |>.toArray
    if f.isEmpty then continue
    if f[0]! == "ring" then ring := f[1]!.toNat!; continue
    if f[0]! != "E" then continue
    let nans := f[3]!.toNat!
    let mut i := 4; let mut ans := #[]
    for _ in [0:nans] do
      if f[i]! == "G" then ans := ans.push ⟨'G', f[i+1]!.toNat!, 0⟩; i := i + 2
      else ans := ans.push ⟨'P', f[i+1]!.toNat!, f[i+2]!.toNat!⟩; i := i + 3
    es := es.push ⟨f[1]!, f[2]!.toNat!, ans⟩
  return (ring, es)

def PERMS : Array (Array Char) := #[#['1','2','3'], #['1','3','2'], #['2','1','3'], #['2','3','1'], #['3','1','2'], #['3','2','1']]
def PERM_NAMES : Array String := #["e123", "e132", "e213", "e231", "e312", "e321"]

def flip (part : String) (mask : Nat) : String :=
  String.ofList ((part.toList.zipIdx).map fun (c, i) =>
    if (mask >>> i) % 2 == 1 then (if c == '2' then '3' else if c == '3' then '2' else c) else c)
def complete (part : String) : String :=
  part ++ toString (part.toList.foldl (fun s c => s ^^^ (c.toNat - 48)) 0)
def applyPerm (pk : Nat) (v : String) : String :=
  String.ofList (v.toList.map fun c => if c == '0' then c else PERMS[pk]![c.toNat - 49]!)

structure W where
  n : Nat
  N : Nat
  col : Array Nat        -- col[3*p + (c-1)]
  certmask : Nat
  exact : Array Nat
  lower : Array Nat
  maxr : Nat
  goodmask : Nat
  wl : Array (Array (Nat × Nat))   -- per rank: (pk, mask), pk ascending
  univ : Array String
deriving Inhabited

def W.mm (w : W) (p c : Nat) : Nat := w.col[3 * p + (c - 1)]!

def buildWit (ring : Nat) (es : Array Ent) : Except String W := do
  let n := ring
  let mut rankOf : Std.HashMap String Nat := {}
  for e in es do rankOf := rankOf.insert e.trace e.rank
  let mut univ := es.map (·.trace)
  let mut seen : Std.HashSet String := univ.foldl (·.insert ·) {}
  let mut good : Std.HashSet String := {}
  let mut permrank : Std.HashMap String (Nat × Nat) := {}
  for e in es do
    for a in e.ans do
      let v := complete (flip (e.trace.dropEnd 1).toString a.mask)
      if !seen.contains v then seen := seen.insert v; univ := univ.push v
      if a.kind == 'G' then good := good.insert v
      else
        let tgt := applyPerm a.pk v
        if let some r := rankOf[tgt]? then
          if r < (permrank.getD v (1000000000, 0)).1 then permrank := permrank.insert v (r, a.pk)
  let N := univ.size
  let mut pos : Std.HashMap String Nat := {}
  for i in [0:N] do pos := pos.insert univ[i]! i
  let mut colI : Array (Array Nat) := Array.replicate (3 * n) #[]
  for i in [0:N] do
    let t := univ[i]!.toList.toArray
    for p in [0:n] do
      let c := t[p]!.toNat - 48
      if 1 ≤ c && c ≤ 3 then colI := colI.modify (3 * p + (c - 1)) (·.push i)
  let col := colI.map natOfIdx
  let certmask := natOfIdx (es.map fun e => pos[e.trace]!)
  let maxr := es.foldl (fun a e => max a e.rank) 0
  let mut exactI : Array (Array Nat) := Array.replicate (maxr + 1) #[]
  for e in es do exactI := exactI.modify e.rank (·.push pos[e.trace]!)
  let exact := exactI.map natOfIdx
  let goodmask := natOfIdx (good.toArray.map (pos[·]!))
  let mut wlm : Array (Std.HashMap Nat (Array Nat)) := Array.replicate (maxr + 1) {}
  for (v, (r, pk)) in permrank.toArray do
    wlm := wlm.modify r fun h => h.insert pk ((h.getD pk #[]).push pos[v]!)
  let wl := wlm.map fun h => ((h.toArray.map fun (pk, is) => (pk, natOfIdx is)).qsort (fun a b => a.1 < b.1))
  let mut lower := #[]; let mut acc := goodmask
  for r in [0:maxr + 1] do
    lower := lower.push acc
    for (_, msk) in wl[r]! do acc := acc ||| msk
  -- buildRank cross-check
  let mut byRank : Array (Array Nat) := Array.replicate (maxr + 1) #[]
  for (v, (vr, _)) in permrank.toArray do byRank := byRank.modify vr (·.push pos[v]!)
  let mut mm := goodmask
  for r in [0:maxr + 1] do
    if mm != lower[r]! then throw "buildRank disagrees with the emitted rank masks"
    mm := mm ||| natOfIdx byRank[r]!
  return ⟨n, N, col, certmask, exact, lower, maxr, goodmask, wl, univ⟩

/-! ### gen_maskc_jobs.py: the walk -/
/-- simulate the walk; `leaf r a` at each surviving leaf; returns the node count -/
partial def walkLeaves {α} (w : W) (okS : Nat → Nat → Nat) (leaf : α → Nat → Nat → α) (s0 : α) : Nat × α :=
  let n := w.n
  let rec go (d : Nat) (stack : List Nat) (a c : Nat) (s : α) : Nat × α :=
    if a &&& c == 0 then (1, s)
    else if d == n then
      if stack.isEmpty then
        let A := a &&& c
        let r := Id.run do
          let mut r := 0
          while A &&& w.exact[r]! == 0 do r := r + 1
          return r
        (1, leaf s r a)
      else (1, s)
    else
      let (c1, s) := go (d + 1) stack (a &&& w.mm d 1) c s
      let (c2, s) := go (d + 1) (d :: stack) (a &&& (w.mm d 2 ||| w.mm d 3)) c s
      match stack with
      | [] => (1 + c1 + c2, s)
      | q :: rest =>
        let c2' := c ^^^ (c &&& okS q d)
        let (c3, s) := go (d + 1) rest (a &&& ((w.mm d 2 &&& w.mm q 2) ||| (w.mm d 3 &&& w.mm q 3))) c2' s
        let (c4, s) := go (d + 1) rest (a &&& ((w.mm d 2 &&& w.mm q 3) ||| (w.mm d 3 &&& w.mm q 2))) c2' s
        (1 + c1 + c2 + c3 + c4, s)
  go 0 [] ((1 <<< w.N) - 1) w.certmask s0

/-- a min-heap of (Int × Nat) -/
structure Heap where
  a : Array (Int × Nat) := #[]
def lt (x y : Int × Nat) : Bool := x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)
partial def Heap.up (h : Array (Int × Nat)) (i : Nat) : Array (Int × Nat) :=
  if i == 0 then h else
  let p := (i - 1) / 2
  if lt h[i]! h[p]! then Heap.up (h.swapIfInBounds i p) p else h
partial def Heap.down (h : Array (Int × Nat)) (i : Nat) : Array (Int × Nat) :=
  let l := 2 * i + 1; let r := 2 * i + 2
  let m := if l < h.size && lt h[l]! h[i]! then l else i
  let m := if r < h.size && lt h[r]! h[m]! then r else m
  if m == i then h else Heap.down (h.swapIfInBounds i m) m
def Heap.push (h : Heap) (x : Int × Nat) : Heap := ⟨Heap.up (h.a.push x) h.a.size⟩
def Heap.pop? (h : Heap) : Option ((Int × Nat) × Heap) :=
  if h.a.isEmpty then none else
  let top := h.a[0]!
  let last := h.a.back!
  let a := h.a.pop
  if a.isEmpty then some (top, ⟨a⟩) else some (top, ⟨Heap.down (a.set! 0 last) 0⟩)

/-- greedy cover (gen_maskc_jobs.cover) -/
def cover (sets : Array (Array Nat)) : Array Nat := Id.run do
  let mut holds : Std.HashMap Nat (Array Nat) := {}
  let mut order : Array Nat := #[]
  for i in [0:sets.size] do
    for b in sets[i]! do
      if !holds.contains b then order := order.push b
      holds := holds.insert b ((holds.getD b #[]).push i)
  let mut freq : Std.HashMap Nat Int := {}
  for b in order do freq := freq.insert b (holds[b]!.size : Int)
  let mut h : Heap := {}
  for b in order do h := h.push (-(freq[b]!), b)
  let mut met := Array.replicate sets.size false
  let mut chosen := #[]
  repeat
    match h.pop? with
    | none => break
    | some ((c, b), h') =>
      h := h'
      if freq[b]! == 0 then continue
      if -c != freq[b]! then h := h.push (-(freq[b]!), b); continue
      chosen := chosen.push b
      for i in holds[b]! do
        if !met[i]! then
          met := met.set! i true
          for b2 in sets[i]! do freq := freq.insert b2 (freq[b2]! - 1)
  return chosen

def ltArr (x y : Array Nat) : Bool := Id.run do
  for i in [0:min x.size y.size] do
    if x[i]! < y[i]! then return true
    if x[i]! > y[i]! then return false
  return x.size < y.size

def reduceUniverse (ring : Nat) (es : Array Ent) (w : W) (okS : Nat → Nat → Nat) : Except String W := do
  let E := es.size
  let entmask := (1 <<< E) - 1
  let (total, (seen, bad)) := walkLeaves w okS (fun (s : Std.HashSet (Array Nat) × Bool) r a =>
    let live := a &&& w.lower[r]!
    if live == 0 then (s.1, true)
    else if live &&& entmask != 0 then s
    else (s.1.insert (bits live), s.2)) ({}, false)
  if bad then throw "leaf test fails on the full univ"
  let chosen := cover (seen.toArray.qsort ltArr)
  let mut keep : Std.HashSet String := es.foldl (fun k e => k.insert e.trace) {}
  for b in chosen do keep := keep.insert w.univ[b]!
  let filtered := es.map fun e => { e with ans := e.ans.filter fun a => keep.contains (complete (flip (e.trace.dropEnd 1).toString a.mask)) }
  let w2 ← buildWit ring filtered
  let (total2, bad2) := walkLeaves w2 okS (fun (b : Bool) r a => b || (a &&& w2.lower[r]! == 0)) false
  if bad2 then throw "leaf test fails on the reduced univ"
  if total2 != total then throw "node count changed"
  return w2

/-! ### bulkspace.py -/
structure BS where
  m : Nat
  N : Nat
  pidx : Array (Array Nat)

def bsOf (c : GenResidual.Ctx) : BS := ⟨c.m, c.N, c.pidx⟩

def minPermV (b : BS) (v : Array Nat) : Array Nat :=
  (Array.range b.N).map fun i => Id.run do
    let mut o := v[i]!
    for g in [0:6] do o := min o v[(b.pidx[g]!)[i]!]!
    return o

/-- everything the mask module and the bridge need (gen_maskc_jobs.build_all) -/
instance : Inhabited GenBulk.Planes := ⟨⟨0, #[], #[], #[]⟩⟩
structure D where
  n : Nat
  m : Nat
  w : W
  es : Array Ent
  P : Planes
  valR : Array Nat
  nplanes : Nat
  ebig : Array Nat
  elev : Array Nat
  okS : Array Nat      -- okS[q * n + p]
deriving Inhabited

def bigIndex (t : String) (m : Nat) : Nat := Id.run do
  let cs := t.toList.toArray
  let mut v := 0
  for p in [0:m] do v := v + (cs[p]!.toNat - 49) * 3 ^ p
  return v

def buildAll (n : Nat) (P : Planes) (certTxt : String) : Except String D := do
  let m := n - 1
  let c := GenResidual.mkCtx n
  let b := bsOf c
  let (ring, es) := readCert certTxt
  let w ← buildWit ring es
  -- known: some permutation is certified (rank below the top, or good)
  let cert := fun (i : Nat) => P.good[i]! || P.rank[i]! != 127
  let Kb : Array Bool := (Array.range c.N).map fun i => Id.run do
    for g in [0:6] do if cert ((b.pidx[g]!)[i]!) then return true
    return false
  let ebig := es.map fun e => bigIndex e.trace m
  let elev := es.map (·.rank)
  let nplanes := max 2 (Nat.log2 (w.maxr + 3) + 1)
  let top := 2 ^ nplanes - 1
  let mut valR := (Array.range c.N).map fun i => if Kb[i]! then 0 else top
  for i in [0:es.size] do valR := valR.set! ebig[i]! (elev[i]! + 1)
  let valH := minPermV b valR
  -- settled
  let mut okI : Array (Array Nat) := Array.replicate (n * n) #[]
  for i in [0:es.size] do
    let eb := ebig[i]!; let lv := elev[i]!
    let d := (List.range m).toArray.map fun p => (eb / 3 ^ p) % 3
    let comp := d.foldl (fun x y => x ^^^ (y + 1)) 0
    let dfull := d.push (comp - 1)
    let deltaf : Array Int := ((List.range m).toArray.map fun p =>
      if d[p]! == 0 then (0 : Int) else if d[p]! == 1 then ((3 ^ p : Nat) : Int) else -((3 ^ p : Nat) : Int)).push 0
    for q in [0:n] do
      for p in [q+1:n] do
        if dfull[q]! == 0 || dfull[p]! == 0 then continue
        let mut cnt := 0; let mut ia : Int := 0
        for r in [q+1:p] do if dfull[r]! != 0 then cnt := cnt + 1; ia := ia + deltaf[r]!
        if cnt % 2 == 1 then continue
        let ic := deltaf[q]! + deltaf[p]!
        let E := (eb : Int)
        let mut s := false
        for cand in [E + ic, E + ia, E + ic + ia] do
          if valH[cand.toNat]! < lv + 1 then s := true
        if s then okI := okI.modify (q * n + p) (·.push i)
  let okS := okI.map natOfIdx
  let okf := fun q p => okS[q * n + p]!
  let w2 ← reduceUniverse ring es w okf
  return ⟨n, m, w2, es, P, valR, nplanes, ebig, elev, okS⟩

/-! ### gen_maskc_jobs.py: emission -/
inductive Sym where
  | skip (d : Nat) | push (d : Nat) | pop0 (d q : Nat) | pop1 (d q : Nat)
deriving BEq, Hashable, Inhabited

def Sym.tag : Sym → String
  | .skip _ => "skip" | .push _ => "push" | .pop0 .. => "pop0" | .pop1 .. => "pop1"

def maskExpr (syms : Array Sym) : String := Id.run do
  let mut e := "full"
  for s in syms do
    e := match s with
      | .skip d => s!"Nat.land ({e}) (m {d} 1)"
      | .push d => s!"Nat.land ({e}) (Nat.lor (m {d} 2) (m {d} 3))"
      | .pop0 d q => s!"Nat.land ({e}) (Nat.lor (Nat.land (m {d} 2) (m {q} 2)) (Nat.land (m {d} 3) (m {q} 3)))"
      | .pop1 d q => s!"Nat.land ({e}) (Nat.lor (Nat.land (m {d} 2) (m {q} 3)) (Nat.land (m {d} 3) (m {q} 2)))"
  return e

def certExpr (syms : Array Sym) : String := Id.run do
  let mut e := "certMask"
  for s in syms do
    match s with
    | .pop0 d q | .pop1 d q => e := s!"Nat.xor ({e}) (Nat.land ({e}) (okf {q} {d}))"
    | _ => pure ()
  return e

def LEAF_BYTES : Nat := 600 * 1000 * 1000
def LEAF_NODES_MAX : Nat := 150000
def DMAX : Nat := 9

partial def countTree (D : D) (counts : Std.HashMap (Array Sym) Nat) (d : Nat) (syms : Array Sym) (stack : List Nat)
    (a c : Nat) : Nat × Std.HashMap (Array Sym) Nat :=
  let w := D.w; let n := D.n
  let okf := fun q p => D.okS[q * n + p]!
  let (cnt, counts) :=
    if a &&& c == 0 || d == n then (1, counts) else
      let (c1, counts) := countTree D counts (d + 1) (syms.push (.skip d)) stack (a &&& w.mm d 1) c
      let (c2, counts) := countTree D counts (d + 1) (syms.push (.push d)) (d :: stack) (a &&& (w.mm d 2 ||| w.mm d 3)) c
      match stack with
      | [] => (1 + c1 + c2, counts)
      | q :: rest =>
        let c2' := c ^^^ (c &&& okf q d)
        let (c3, counts) := countTree D counts (d + 1) (syms.push (.pop0 d q)) rest
          (a &&& ((w.mm d 2 &&& w.mm q 2) ||| (w.mm d 3 &&& w.mm q 3))) c2'
        let (c4, counts) := countTree D counts (d + 1) (syms.push (.pop1 d q)) rest
          (a &&& ((w.mm d 2 &&& w.mm q 3) ||| (w.mm d 3 &&& w.mm q 2))) c2'
        (1 + c1 + c2 + c3 + c4, counts)
  (cnt, if d ≤ DMAX then counts.insert syms cnt else counts)

structure EmSt where
  lines : Array String := #[]
  counter : Nat := 0

partial def emitNode (n leafNodes : Nat) (counts : Std.HashMap (Array Sym) Nat) (syms : Array Sym) (stack : List Nat)
    (d : Nat) (s : EmSt) : String × EmSt :=
  let name := s!"part{s.counter}"
  let s := { s with counter := s.counter + 1 }
  let expr := maskExpr syms; let cexpr := certExpr syms
  let st := "[" ++ ", ".intercalate (stack.map toString) ++ "]"
  let cnt := counts[syms]!
  let path := if syms.isEmpty then "ε" else "/".intercalate (syms.toList.map Sym.tag)
  if cnt ≤ leafNodes || d == DMAX || d == n then
    (name, { s with lines := s.lines.push (s!"set_option maxHeartbeats 0 in\n/-- Subtree below `{path}` ({cnt} nodes). -/\n" ++
      s!"theorem {name} : walk {n - d} {d} {st} ({expr}) ({cexpr}) = true := by\n  decide +kernel\n") })
  else
    let (k1, s) := emitNode n leafNodes counts (syms.push (.skip d)) stack (d + 1) s
    let (k2, s) := emitNode n leafNodes counts (syms.push (.push d)) (d :: stack) (d + 1) s
    let (kids, s) := match stack with
      | [] => (#[k1, k2], s)
      | q :: rest =>
        let (k3, s) := emitNode n leafNodes counts (syms.push (.pop0 d q)) rest (d + 1) s
        let (k4, s) := emitNode n leafNodes counts (syms.push (.pop1 d q)) rest (d + 1) s
        (#[k1, k2, k3, k4], s)
    (name, { s with lines := s.lines.push (s!"/-- Glues the subtrees below `{path}`. -/\n" ++
      s!"theorem {name} : walk {n - d} {d} {st} ({expr}) ({cexpr}) = true := by\n" ++
      "  rw [walk]\n" ++
      s!"  rw [ite_eq_right (by decide : ¬((Nat.land ({expr}) ({cexpr}) == 0) = true))]\n" ++
      s!"  rw [{", ".intercalate kids.toList}]\n" ++ "  rfl\n") })

def pad3 (i : Nat) : String := let s := toString i; String.ofList (List.replicate (3 - s.length) '0') ++ s

/-- the mask module (gen_maskc_jobs.emit) -/
def maskText (idx : Nat) (D : D) : String := Id.run do
  let n := D.n; let w := D.w; let N := w.N
  let (total, counts) := countTree D {} 0 #[] [] ((1 <<< N) - 1) w.certmask
  let leafNodes := max 200 (min LEAF_NODES_MAX (LEAF_BYTES / (4 * (N / 8 + 1))))
  let (root, s) := emitNode n leafNodes counts #[] [] 0 {}
  let parts := "\n".intercalate s.lines.toList
  let rows := "\n".intercalate ([1, 2, 3].map fun c =>
    s!"/-- The traces with colour `c{c}` at each position. -/\ndef col{c} : Nat → Nat\n" ++
    "\n".intercalate ((List.range n).map fun p => s!"  | {p} => {Mlit (w.mm p c)}") ++ "\n  | _ => 0\n")
  let okrows := "\n".intercalate ((List.range (n - 1)).map fun q =>
    s!"/-- The certified traces the chords `({q}, p)` settle. -/\ndef ok{q} : Nat → Nat\n" ++
    "\n".intercalate ((List.range' (q + 1) (n - q - 1)).map fun p => s!"  | {p} => {Mlit D.okS[q * n + p]!}") ++ "\n  | _ => 0\n")
  let okmatch := "\n".intercalate ((List.range (n - 1)).map fun q => s!"  | {q} => ok{q} p")
  let pairs := ", ".intercalate ((List.range (w.maxr + 1)).map fun r => s!"({Mlit w.exact[r]!}, {Mlit w.lower[r]!})")
  let cfg := s!"Cfg{pad3 idx}"
  return s!"/-
Chord-aware mask certificate for configuration {idx} (ring {n}).

{N} traces in the universe: the {popcount w.certmask} the certificate is
responsible for, plus the witnesses the walk needs.  The walk carries a mask
over them and the certified set still to justify; a closed chord removes what
it settles, and the leaf test asks whether a witness ranks below the lowest
rank present.  {total} nodes, in {s.counter} declarations.

Generated by `scripts/gen_maskc_jobs.py`.
-/
import FourColor.MaskRank
import FourColor.Bulk.Lit
set_option Elab.async false

namespace FourColor
namespace {cfg}

def n : Nat := {n}
def width : Nat := {N}

{rows}
def certMask : Nat := {Mlit w.certmask}
/-- `(traces of exactly rank r, witnesses below rank r)`, lowest rank first. -/
def rankPairs : RankPairs := [{pairs}]

{okrows}
/-- The mask of colour `c` at position `p`. -/
def m (p c : Nat) : Nat :=
  match c with
  | 1 => col1 p
  | 2 => col2 p
  | 3 => col3 p
  | _ => 0

/-- The certified traces the chord `(q, p)` settles. -/
def okf (q p : Nat) : Nat :=
  match q with
{okmatch}
  | _ => 0

@[inline] def leafOk (c a : Nat) : Bool :=
  let A := Nat.land a c
  A == 0 || firstRank rankPairs A a

def walk : Nat → Nat → List Nat → Nat → Nat → Bool
  | 0,        _, stack, a, c => !stack.isEmpty || leafOk c a
  | fuel + 1, p, stack, a, c =>
    if Nat.land a c == 0 then true else
      walk fuel (p+1) stack (Nat.land a (m p 1)) c
      &&
      walk fuel (p+1) (p :: stack) (Nat.land a (Nat.lor (m p 2) (m p 3))) c
      &&
      (match stack with
       | [] => true
       | q :: rest =>
         walk fuel (p+1) rest
           (Nat.land a (Nat.lor (Nat.land (m p 2) (m q 2)) (Nat.land (m p 3) (m q 3))))
           (Nat.xor c (Nat.land c (okf q p)))
         &&
         walk fuel (p+1) rest
           (Nat.land a (Nat.lor (Nat.land (m p 2) (m q 3)) (Nat.land (m p 3) (m q 2))))
           (Nat.xor c (Nat.land c (okf q p))))

def full : Nat := Nat.shiftLeft 1 width - 1

{parts}
/-- **Every chromogram reached by a certified trace, that no chord settles, has
a witness below the lowest rank present.** -/
theorem covered : walk n 0 [] full certMask = true := {root}

end {cfg}
end FourColor
"

/-! ### gen_hybt_lowmem.py: the hybrid module(s) -/
def PAIR_GROUP : Nat := 8
def FREE_CHUNK : Nat := 1000
def E_CHUNK : Nat := 500
def SPLIT_ENTRIES : Nat := 3000

def bitLen (x : Nat) : Nat := if x == 0 then 0 else Nat.log2 x + 1

def packedIdx (js : Array Nat) : String := Id.run do
  return s!"unpackIdx ({Mlit (packFields js 18)}) {js.size}"

def chunksOf {α} (xs : Array α) (k : Nat) : Array (Array α) := Id.run do
  let mut out := #[]
  let mut i := 0
  while i < xs.size do out := out.push (xs.extract i (i + k)); i := i + k
  return out

def hybModule (name : String) (imports : List String) (doc : String) (body : Array String) : String :=
  "\n".intercalate (imports.map ("import " ++ ·)) ++ "\n\n/-!\n" ++ doc ++ "-/\n\n" ++
  "set_option Elab.async false\nset_option maxRecDepth 100000\n\n" ++
  s!"namespace FourColor\nnamespace Bulk\nnamespace {name}\n\nopen FourColor.Masks\n\n" ++
  "\n".intercalate body.toList ++ s!"\nend {name}\nend Bulk\nend FourColor\n"

/-- gen_hybt_lowmem.emit: list of (module name, text). `okGroup`/`okParts`/`rpParts` as the env knobs. -/
def hybFiles (idx : Nat) (D : D) (split : Option Bool := none) (okGroup : Nat := 8) (okParts : Nat := 3)
    (rpParts : Nat := 1) (lowmem : Bool := true) : Array (String × String) := Id.run do
  let n := D.n; let m := D.m; let w := D.w; let N := w.N; let P := D.P
  let SEP := ",\n  "; let SEP2 := "\n  "
  let N3 := 3 ^ m
  let Rch := (Array.range 7).map fun b => GenBulk.planeChunks N3 fun i => !P.good[i]! && (P.rank[i]! >>> b) % 2 == 1
  let Cch := (Array.range 4).map fun b => GenBulk.planeChunks N3 fun i => (P.choice[i]! >>> b) % 2 == 1
  let Rp := (Array.range D.nplanes).map fun b => GenBulk.planeChunks N3 fun i => (D.valR[i]! >>> b) % 2 == 1
  let nlev := w.maxr + 1
  let EL : Array (Array (Nat × Nat)) := (Array.range nlev).map fun r =>
    ((Array.range D.es.size).filter (D.elev[·]! == r)).map fun i => (i, D.ebig[i]!)
  let pairs : Array (Nat × Nat) := Id.run do
    let mut ps := #[]
    for q in [0:n] do
      for p in [0:q] do ps := ps.push (p, q)
    return ps
  let Tp := packFields (w.univ.map (bigIndex · m)) 32
  let Lbits := max 1 (bitLen (N - 1))
  let npieces := (N + 8191) / 8192
  let nE := D.es.size
  let split := split.getD (nE ≥ SPLIT_ENTRIES)
  let hyb := s!"Hyb{pad3 idx}"; let cfg := s!"Cfg{pad3 idx}"
  let wlRows := ",\n".intercalate ((List.range nlev).map fun r =>
    let parts := w.wl[r]!.toList.map fun (pk, mk) =>
      s!"(EdgePerm.{PERM_NAMES[pk]!}, {packedIdx ((Array.range N).filter fun j => (mk >>> j) % 2 == 1)})"
    s!"  ({Mlit w.exact[r]!}, [{", ".intercalate parts}])")
  let settled := fun (q p : Nat) => (Array.range nE).filter fun j => (D.okS[q * n + p]! >>> j) % 2 == 1
  -- data
  let mut defs : Array String := #[]
  defs := defs.push s!"/-- The configuration. -/
def cf : Config := theConfigs[{idx}]!

/-- The number of stored digits. -/
def dm : ℕ := {m}

def R : List ℕ := [
  {SEP.intercalate (Rch.toList.map GenBulk.lit)}]

/-- Witness planes: the least rank among the six colour permutations of each trace. -/
def H : List ℕ := minPerm dm R

def C : List ℕ := [
  {SEP.intercalate (Cch.toList.map GenBulk.lit)}]

theorem hcf : cprsize cf.prog = dm + 1 := by decide +kernel

theorem hH : H = minPerm dm R := rfl

/-! ### The residual walk -/

/-- The small universe's masks. -/
def ms : Masks := ⟨{cfg}.n, {cfg}.width, fun p c => {cfg}.m p (colourCode c)⟩

/-- The free witnesses of the residual certificate. -/
def goodMask : ℕ := {Mlit w.goodmask}

/-- The witness levels: at level `r`, for each permutation, the witnesses (by index)
whose image under it is an entry of level `r`. -/
def wlL : List (ℕ × List (EdgePerm × List ℕ)) := [
{wlRows}
]

/-- The witness levels as masks. -/
def wl : List (ℕ × List (EdgePerm × ℕ)) := wlOf ms wlL

/-- Lane `j` of the table: the bulk index of trace `j`, thirty-two bits each. -/
def T : ℕ := {Mlit Tp}

/-- `2^L` bounds the universe. -/
def L : ℕ := {Lbits}

/-- The table in pieces. -/
def P : List ℕ := lanePieces T {npieces}

theorem hlen : ms.len = dm + 1 := by decide

theorem walk_eq : ∀ fuel p stack a c,
    {cfg}.walk fuel p stack a c =
      ms.walkCF {cfg}.okf {cfg}.rankPairs fuel p stack a c := by
  intro fuel
  induction fuel with
  | zero => intro p stack a c; rfl
  | succ fuel ih => intro p stack a c; simp only [{cfg}.walk, Masks.walkCF, ih]; rfl

theorem hwalk : ms.walkC {cfg}.okf {cfg}.rankPairs
    (List.range ms.len) [] ms.full {cfg}.certMask = true := by
  have hf : ms.full = {cfg}.full := full_eq_shiftLeft ms
  change ms.walkC {cfg}.okf {cfg}.rankPairs
    (List.range {cfg}.n) [] ms.full {cfg}.certMask = true
  rw [hf, List.range_eq_range', ← ms.walkCF_eq]
  exact (walk_eq {cfg}.n 0 [] {cfg}.full {cfg}.certMask).symm.trans
    {cfg}.covered

/-! ### The entries, by level -/
"
  let mut chunkNames : Array String := #[]
  let mut eflat : Array (Nat × Nat) := #[]
  for r in [0:nlev] do
    let ch := chunksOf EL[r]! E_CHUNK
    let mut names := #[]
    for k in [0:ch.size] do
      let c := ch[k]!
      let packed := packFields (c.map fun (j, big) => (big <<< 18) ||| j) 40
      defs := defs.push s!"/-- Level {r}, entries {k * E_CHUNK} to {k * E_CHUNK + c.size - 1}, packed. -/
def E_{r}_{k} : List (ℕ × ℕ) := unpackE ({Mlit packed}) {c.size}
"
      names := names.push s!"E_{r}_{k}"
      eflat := eflat ++ c.reverse
    chunkNames := chunkNames ++ names
    defs := defs.push s!"/-- The entries of level {r}. -/
def E_{r} : List (ℕ × ℕ) := {if names.isEmpty then "[]" else " ++ ".intercalate names.toList}
"
  let kp := N3 / 65536 + 1
  let rpDefs := String.join ((List.range kp).map fun c =>
    let rp := (eflat.filter fun (_, big) => big / 65536 == c).map fun (_, big) => big % 65536
    s!"
/-- Residual piece {c}: the offsets of the entries whose bulk index lies in piece {c}. -/
def RP_{c} : List ℕ := {packedIdx rp.reverse}
") ++ s!"
/-- The residual pieces, as data. -/
def RP : List (List ℕ) := [{", ".intercalate ((List.range kp).map (s!"RP_{·}"))}]
"
  defs := defs.push s!"/-- The entries, by level. -/
def EL : List (List (ℕ × ℕ)) := [{", ".intercalate ((List.range nlev).map (s!"E_{·}"))}]

/-- All entries. -/
def E : List (ℕ × ℕ) := EL.flatten
{if lowmem then rpDefs else ""}
/-! ### The residual rank planes -/

def R' : List ℕ := [
  {SEP.intercalate (Rp.toList.map GenBulk.lit)}]

/-- The residual witness planes. -/
def H' : List ℕ := minPerm dm R'

theorem hH' : H' = minPerm dm R' := rfl

theorem htop : wl.length + 1 < rankTop R' := by decide +kernel

/-! ### What each chord settles -/
"
  for (q, p) in pairs do
    defs := defs.push s!"/-- The entries chord `({q}, {p})` settles. -/
def S_{q}_{p} : List ℕ := {packedIdx (settled q p)}
"
  let smatch := "\n".intercalate ((List.range (n - 1)).map fun q =>
    s!"  | {q} => match p with\n" ++ "\n".intercalate ((List.range' (q + 1) (n - q - 1)).map fun p => s!"    | {p} => S_{q}_{p}") ++
    "\n    | _ => []")
  defs := defs.push s!"/-- The settled entries of every chord. -/
def Sf (q p : ℕ) : List ℕ :=
  match q with
{smatch}
  | _ => []
"
  -- bulk checks
  let pl := fun (g : Array (Nat × Nat)) => ", ".intercalate (g.toList.map fun (a, b) => s!"({a}, {b})")
  let mut chkBulk : Array String := #["theorem hgood : goodCheck dm R cf.prog = true := by decide +kernel

theorem hchoice : choiceCheck dm R C = true := by decide +kernel
"]
  let groups := chunksOf pairs PAIR_GROUP
  for g in [0:groups.size] do
    let grp := groups[g]!
    chkBulk := chkBulk.push s!"/-- Pair checks {grp[0]!} to {grp.back!}. -/
theorem pairs_{g} : [{pl grp}].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel
"
  chkBulk := chkBulk.push s!"/-- All {pairs.size} pair checks, assembled without recomputation. -/
theorem hpairs : allPairs dm R H C = true := by
  rw [allPairs, show pairList dm = {" ++ ".intercalate (groups.toList.map fun g => "[" ++ pl g ++ "]")} from by decide]
  simp only [List.all_append, Bool.and_true, Bool.true_and,
    {", ".intercalate ((List.range groups.size).map (s!"pairs_{·}"))}]
"
  -- table, entries, contract
  let rwRP := if lowmem then "rw [hRP]; " else ""
  let mut chkTab : Array String := #[s!"theorem hT : T = packIdx ms dm L := by decide +kernel

theorem hlast : lastAll ms dm = true := by decide +kernel

theorem hchk : ms.consistentCheck = true := by decide +kernel

theorem hrps : {cfg}.rankPairs = buildRank goodMask wl := by decide +kernel

theorem hlwchk : {cfg}.rankPairs.all (fun q => q.2 &&& ms.full == q.2) = true := by
  decide +kernel
"]
  let nch := (N + FREE_CHUNK - 1) / FREE_CHUNK
  for k in [0:nch] do
    chkTab := chkTab.push s!"theorem hfree_{k} : freeCheckT ms dm P (knownMask dm R) goodMask ({k} * {FREE_CHUNK}) {FREE_CHUNK} = true := by
  decide +kernel
"
  let cases := SEP2.intercalate ((List.range nch).map fun k => s!"| {k}, _ => exact hfree_{k}")
  chkTab := chkTab.push s!"theorem hfree : ∀ k, k < {nch} →
    freeCheckT ms dm P (knownMask dm R) goodMask (k * {FREE_CHUNK}) {FREE_CHUNK} = true := by
  intro k hk
  match k, hk with
  {cases}
  | k + {nch}, h => exact absurd h (by omega)
"
  for c in chunkNames do
    chkTab := chkTab.push s!"theorem h{c} : resCheckT ms {cfg}.certMask P {c} = true := by decide +kernel
"
  chkTab := chkTab.push s!"theorem hE : resCheckT ms {cfg}.certMask P E = true := by
  simp only [E, EL, List.flatten_cons, List.flatten_nil, List.append_nil,
    {", ".intercalate ((List.range nlev).map (s!"E_{·}"))}, resCheckT_append, resCheckT_nil,
    {", ".intercalate (chunkNames.toList.map ("h" ++ ·))}, Bool.and_true]

theorem hU : {cfg}.certMask = levelUnion wl := by decide +kernel

theorem hzero : (zeroMask dm R' &&& ((2 ^ 3 ^ dm - 1) ^^^ knownMask dm R)) == 0 := by
  decide +kernel

theorem hnz : (nonZero dm R' &&&
    ((2 ^ 3 ^ dm - 1) ^^^ buildMask (resPieces E (pieceCount dm)))) == 0 := by
  {rwRP}decide +kernel

theorem hctr : contractCheckH cf dm R (buildMask (resPieces E (pieceCount dm))) = true := by
  {rwRP}decide +kernel
"
  let chkRp := (Array.range kp).map fun c => s!"theorem hRP_{c} : (resPieces E (pieceCount dm)).getD {c} [] = RP.getD {c} [] := by
  decide +kernel
"
  let rcases := "\n    ".intercalate ((List.range kp).map fun c => s!"| {c}, _ => exact hRP_{c}")
  let chkRpFinal := s!"theorem hRP : resPieces E (pieceCount dm) = RP :=
  list_eq_of_getD [] _ _ {kp} ((length_resPieces E _).trans (by decide)) rfl (by
    intro c hc
    match c, hc with
    {rcases}
    | c + {kp}, h => exact absurd h (by omega))
"
  let mut chkLev : Array String := #[]
  for r in [0:nlev] do
    chkLev := chkLev.push s!"theorem hlev_{r} : levelCheck ms dm R' wl EL {r} = true := by decide +kernel
"
  let lcases := SEP2.intercalate ((List.range nlev).map fun r => s!"| {r}, _ => exact hlev_{r}")
  chkLev := chkLev.push s!"theorem hlev : ∀ r, r < wl.length → levelCheck ms dm R' wl EL r = true := by
  intro r hr
  rw [show wl.length = {nlev} from rfl] at hr
  match r, hr with
  {lcases}
  | r + {nlev}, h => exact absurd h (by omega)
"
  for r in [0:nlev] do
    chkLev := chkLev.push s!"theorem hwit_{r} : witCheckL ms dm P wlL EL {r} = true := by decide +kernel
"
  let wcases := SEP2.intercalate ((List.range nlev).map fun r => s!"| {r}, _ => exact hwit_{r}")
  chkLev := chkLev.push s!"theorem hwitB : ∀ r, r < wl.length → witCheckL ms dm P wlL EL r = true := by
  intro r hr
  rw [show wl.length = {nlev} from rfl] at hr
  match r, hr with
  {wcases}
  | r + {nlev}, h => exact absurd h (by omega)
"
  let okgroups := chunksOf pairs okGroup
  let chkOk := (Array.range okgroups.size).map fun g =>
    let grp := okgroups[g]!
    s!"/-- Settling checks for chords {grp[0]!} to {grp.back!}. -/
theorem hok_{g} : [{pl grp}].all
    (fun qp => okCheckT ms dm P {cfg}.certMask ({cfg}.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel
"
  let final := s!"theorem hok : allOkT ms dm P {cfg}.certMask {cfg}.okf Sf R' H' = true := by
  rw [allOkT, show pairList dm = {" ++ ".intercalate (okgroups.toList.map fun g => "[" ++ pl g ++ "]")} from by decide]
  simp only [List.all_append, Bool.and_true, Bool.true_and,
    {", ".intercalate ((List.range okgroups.size).map (s!"hok_{·}"))}]

/-- **Configuration {idx + 1} is C-reducible.** -/
theorem reducible : ReducibleInRange {idx} ({idx} + 1) theConfigs :=
  reducible_range_one
    (cfReducible_of_hybridT cf dm hcf R H C (by rw [hH, length_minPerm]) (by decide) hH hgood hchoice hpairs
      ms hlen hchk {cfg}.certMask goodMask wl {cfg}.rankPairs hrps hlwchk
      {cfg}.okf hwalk
      L (by decide) (by decide) (by decide) T hT {npieces} (by decide) P rfl hlast
      {FREE_CHUNK} {nch} (by decide) (by decide) hfree EL rfl E rfl hE hU R' H' hH' htop hlev
      wlL rfl hwitB hzero hnz Sf hok hctr)
"
  let baseImports := (if lowmem then ["FourColor.Bulk.LowMem"] else []) ++ ["FourColor.Bulk.HybridT", "FourColor.Bulk.Lit", s!"FourColor.Mask.{cfg}",
    "FourColor.Configurations"]
  let summary := s!"Ring size {n}.  The bulk certificate settles all but a residue of the contract
colourings; the residue is certified by the chord-aware mask walk of
`FourColor.Mask.{cfg}` over a universe of {N} traces, {nE} of
them entries in {nlev} levels, whose free witnesses the bulk certificate knows.
Generated by `scripts/gen_hybt_jobs.py`.
"
  let wr := fun (nm : String) (imps : List String) (doc : String) (body : Array String) => (nm, hybModule hyb imps doc body)
  if !split then
    return #[wr hyb baseImports (s!"# Configuration {idx + 1} is C-reducible\n\n" ++ summary)
      (defs ++ chkBulk ++ (if lowmem then chkRp ++ #[chkRpFinal] else #[]) ++ chkTab ++ chkLev ++ chkOk ++ #[final])]
  let dmod := s!"FourColor.Bulk.Cfg.{hyb}D"
  let strided := fun (xs : Array String) (k i : Nat) => (Array.range xs.size).filter (· % k == i) |>.map (xs[·]!)
  let mut out := #[]
  out := out.push (wr s!"{hyb}D" baseImports (s!"# Configuration {idx + 1}: the certificate data\n\n" ++ summary ++
    "This module holds the data; the checks are in the sibling modules.\n") defs)
  out := out.push (wr s!"{hyb}A" [dmod] s!"# Configuration {idx + 1}: the bulk pair checks\n\n" chkBulk)
  if !lowmem then
    -- gen_hybt_jobs.py (no residual pieces): D, A, B (on D), C, K1..K{okParts}, assembly
    out := out.push (wr s!"{hyb}B" [dmod] s!"# Configuration {idx + 1}: the table, the entries and the contract\n\n" chkTab)
    out := out.push (wr s!"{hyb}C" [dmod] s!"# Configuration {idx + 1}: the levels and the witnesses\n\n" chkLev)
    for i in [0:okParts] do
      out := out.push (wr s!"{hyb}K{i + 1}" [dmod] s!"# Configuration {idx + 1}: chord settling, part {i + 1}\n\n" (strided chkOk okParts i))
    out := out.push (wr hyb ((["A", "B", "C"] ++ (List.range okParts).map (s!"K{· + 1}")).map (s!"FourColor.Bulk.Cfg.{hyb}{·}"))
      (s!"# Configuration {idx + 1} is C-reducible\n\n" ++ summary ++
       s!"The checks are spread over the `{hyb}A`..`{hyb}K{okParts}` modules so that\n" ++
       "they build in parallel; this module assembles them.\n") #[final])
    return out
  let mut pmods := []
  for i in [0:rpParts] do
    let nm := if rpParts > 1 then s!"{hyb}P{i + 1}" else s!"{hyb}P"
    out := out.push (wr nm [dmod] s!"# Configuration {idx + 1}: the residual pieces\n\n" (strided chkRp rpParts i))
    pmods := pmods ++ [s!"FourColor.Bulk.Cfg.{nm}"]
  out := out.push (wr s!"{hyb}Q" pmods s!"# Configuration {idx + 1}: the residual pieces, assembled\n\n" #[chkRpFinal])
  out := out.push (wr s!"{hyb}B" [s!"FourColor.Bulk.Cfg.{hyb}Q"] s!"# Configuration {idx + 1}: the table, the entries and the contract\n\n" chkTab)
  out := out.push (wr s!"{hyb}C" [dmod] s!"# Configuration {idx + 1}: the levels and the witnesses\n\n" chkLev)
  for i in [0:okParts] do
    out := out.push (wr s!"{hyb}K{i + 1}" [dmod] s!"# Configuration {idx + 1}: chord settling, part {i + 1}\n\n" (strided chkOk okParts i))
  out := out.push (wr hyb ((["A", "B", "C"] ++ (List.range okParts).map (s!"K{· + 1}")).map (s!"FourColor.Bulk.Cfg.{hyb}{·}"))
    (s!"# Configuration {idx + 1} is C-reducible\n\n" ++ summary ++
     s!"The checks are spread over the `{hyb}A`..`{hyb}K{okParts}` modules so that\n" ++
     "they build in parallel; this module assembles them.\n") #[final])
  return out

/-- The whole chain for one configuration: planes (planes.c), residual certificate (residual.c),
mask module (gen_maskc_jobs) and hybrid module(s) (gen_hybt_lowmem), port names (`Cfg{idx}`/`Hyb{idx}`). -/
def chain (cf : Cfg) (idx : Nat) (split : Option Bool := none) (okGroup : Nat := 8) (lowmem : Bool := true)
    (ctrCfg : Option Cfg := none) (okParts : Nat := 3) :
    Except String (String × Array (String × String)) := do
  let n := (cprsize cf.prog).toNat
  let m := n - 1
  let good := cpcolorStored cf.prog
  let ctr := match contractProg (ctrCfg.getD cf) with | some c => cpcolorStored c | none => {}
  let P := planes n good ctr
  let idxOf := fun (l : List Nat) => Id.run do
    let mut v := 0; let mut pw := 1
    for x in l.take m do v := v + (x - 1) * pw; pw := pw * 3
    return v
  let cert ← GenResidual.residual n (good.toArray.map idxOf) (ctr.toArray.map idxOf)
  let D ← buildAll n P cert
  return (maskText idx D, hybFiles idx D split okGroup (okParts := okParts) (lowmem := lowmem))

/-- 616 (Lean632) names: `Cfg000`→`{X}Mask`, `Hyb000`→`{X}Hyb`, config `cf{X}`, coclosure form (adapt_hyb). -/
def adapt616 (X : String) (idx : Nat) (lowmem : Bool := true) (maskTxt : String) (hyb : Array (String × String))
    (docRename : Bool := true) :
    String × Array (String × String) := Id.run do
  let cfg := s!"Cfg{pad3 idx}"; let hy := s!"Hyb{pad3 idx}"
  let mask := maskTxt.replace s!"namespace {cfg}" s!"namespace {X}Mask" |>.replace s!"end {cfg}" s!"end {X}Mask"
  let fin := s!"/-- **Configuration {idx + 1} is C-reducible.** -/
theorem reducible : ReducibleInRange {idx} ({idx} + 1) theConfigs :=
  reducible_range_one
    (cfReducible_of_hybridT cf dm hcf"
  let fin' := s!"/-- **The coclosure half of C-reducibility for {X}.** -/
theorem coclosure (hcfg : ConfigProg cf.prog) : CfCoclosure cf :=
    (cfCoclosure_of_hybridT cf hcfg dm hcf"
  let out := hyb.map fun (nm, t) =>
    let t := t.replace "import FourColor.Bulk.LowMem\n" (if lowmem then "import FourColor.Lean632.LowMem\n" else "")
      |>.replace s!"import FourColor.Mask.{cfg}\nimport FourColor.Configurations\n"
          s!"import FourColor.Lean632.{X}Mask\nimport FourColor.Lean632.Config{X}\nimport FourColor.Lean632.HybridLift\n"
      |>.replace s!"# Configuration {idx + 1} is C-reducible" s!"# Configuration {X}: the hybrid colouring certificate"
      |>.replace s!"`FourColor.Mask.{cfg}`" s!"`Lean632.{X}Mask`"
      |>.replace s!"FourColor.Bulk.Cfg.{hy}" s!"FourColor.Lean632.{X}Hyb"
      |>.replace hy s!"{X}Hyb" |>.replace s!"{cfg}." s!"{X}Mask."
      |>.replace s!"theConfigs[{idx}]!" s!"cf{X}"
      |>.replace "contractCheckH cf" "contractCheckHLift cf"
      |>.replace fin fin'
    -- the shipped ZHyb kept the port names in its assembly doc line
    let t := if docRename then t else t.replace s!"`{X}HybA`..`{X}HybK" s!"`{hy}A`..`{hy}K"
    (nm.replace hy s!"{X}Hyb", t)
  return (mask, out)

/-- 616 (Lean632) bulk certificate names: `Cfg000`→`Cfg{X}`, config `cf{X}`, lift contract, coclosure form. -/
def adaptBulk616 (X : String) (t : String) : String :=
  let fin := "/-- **Configuration 1 is C-reducible.** -/
theorem reducible : ReducibleInRange 0 (0 + 1) theConfigs :=
  reducible_range_one
    (cfReducible_of_bulkChecks cf m hcf R H C (by rw [hH, length_minPerm]) (by decide) hH hgood hchoice hpairs hctr)"
  let fin' := s!"/-- The contract half of {X}'s C-reducibility. -/
theorem coclosure (hcfg : ConfigProg cf.prog) : CfCoclosure cf :=
  cfCoclosure_of_bulkChecks cf hcfg m hcf R H C (by rw [hH, length_minPerm]) (by decide) hH
    hgood hchoice hpairs hctr"
  t.replace "import FourColor.Configurations\n" s!"import FourColor.Lean632.Config{X}\nimport FourColor.Lean632.BulkLift\n"
    |>.replace "# Configuration 1 is C-reducible" s!"# Configuration {X}: the colouring certificate"
    |>.replace "namespace Cfg000" s!"namespace Cfg{X}" |>.replace "end Cfg000" s!"end Cfg{X}"
    |>.replace "def cf : Config := theConfigs[0]!" s!"def cf : Config := cf{X}"
    |>.replace "theorem hctr : contractCheck cf m R" "theorem hctr : contractCheckLift cf m R"
    |>.replace fin fin'

/-- Bulk chord certificate of a flip-then-contract reducer (planes of `cf` with the contract
traces of `cff`); `cfLine`/`cffLine` are the two definitions' right-hand sides as text. -/
def chordBulk (name : String) (cf cff : Cfg) (cfLit cffLit : String) (extraBlank : Bool := false) : String :=
  let n := (cprsize cf.prog).toNat
  let good := cpcolorStored cf.prog
  let ctr := match contractProg cff with | some c => cpcolorStored c | none => {}
  let P := planes n good ctr
  let txt := GenBulk.body 0 P
  let txt := txt.replace "def cf : Config := theConfigs[0]!"
      s!"def cf : Config := {cfLit}\n\n/-- The flipped configuration with its contract. -/\ndef cff : Config := {cffLit}"
    |>.replace "theorem hctr : contractCheck cf m R = true := by decide +kernel" "theorem hchk : chordCheck cff m R = true := by decide +kernel"
  let txt := (txt.splitOn "/-- **Configuration 1 is C-reducible.** -/")[0]!
  s!"import FourColor.Bulk.Lit
import FourColor.Genred.FlipBulk

/-!
# {name}: bulk chord certificate

Ring size {n}.  Rank/choice planes from the port's closure engine (tools/planes.c) on the
colourings of `cf` with the contract traces of `cff`; generated by gen_chord_cert.py.  Every
declaration below is one kernel computation.
-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor.Bulk.Chord{name}

" ++ txt ++ "\n" ++ (if extraBlank then "\n" else "") ++ s!"/-- Every known trace of {name} is in the Kempe co-closure. -/
theorem known : ∀ j, j < 3 ^ m → (knownMask m R).testBit j = true →
    KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1)) (traceOf m j) :=
  known_coclosure cf m hcf R H C (by rw [hH, length_minPerm]) (by decide) hH hgood hchoice hpairs

end FourColor.Bulk.Chord{name}\n"

/-- adapt_chord_hyb.py: hybrid chord certificate (mask + hybrid modules) -/
def chordHyb (name : String) (cf cff : Cfg) (cfLit cffLit : String) : Except String (String × String) := do
  let (mt, hy) ← chain cf 0 (split := some false) (ctrCfg := some cff) (lowmem := false)
  let mask := mt.replace "namespace Cfg000" s!"namespace Chord{name}Mask" |>.replace "end Cfg000" s!"end Chord{name}Mask"
  let s := hy[0]!.2
  let s := s.replace "import FourColor.Configurations\n" ""
    |>.replace "import FourColor.Mask.Cfg000" s!"import FourColor.Genred.Chord{name}Mask\nimport FourColor.Genred.FlipHybrid"
    |>.replace "Cfg000." s!"Chord{name}Mask."
    |>.replace "namespace Hyb000" s!"namespace Chord{name}" |>.replace "end Hyb000" s!"end Chord{name}"
    |>.replace "def cf : Config := theConfigs[0]!"
      s!"def cf : Config := {cfLit}\n\n/-- The flipped configuration with its contract. -/\ndef cff : Config := {cffLit}"
    |>.replace "# Configuration 1 is C-reducible" s!"# {name}: hybrid chord certificate (port generators, adapted by adapt_chord_hyb.py)"
    |>.replace "theorem hctr : contractCheckH cf dm R (buildMask (resPieces E (pieceCount dm))) = true := by"
      "theorem hchkK : chordCheckK cff dm (knownMask dm R ||| permClose dm (buildMask (resPieces E (pieceCount dm)))) = true := by"
  let parts := s.splitOn "/-- **Configuration 1 is C-reducible.** -/"
  if parts.length != 2 then throw "chordHyb: final theorem not found"
  let tail := "(cfReducible_of_hybridT cf dm" ++ ((parts[1]!.splitOn "(cfReducible_of_hybridT cf dm").drop 1 |> "(cfReducible_of_hybridT cf dm".intercalate)
  let tail := (tail.replace "(cfReducible_of_hybridT cf dm" "hybridT_known cf dm").replace " hok hctr)" " hok"
  let s := parts[0]! ++ s!"/-- **Every certified trace of {name} (bulk known or residual) is in the Kempe co-closure.** -/\ntheorem known : ∀ j, j < 3 ^ dm →\n    (knownMask dm R ||| permClose dm (buildMask (resPieces E (pieceCount dm)))).testBit j = true →\n    KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1)) (traceOf dm j) :=\n  " ++ tail
  return (mask, s)

end GenHyb
