module

public import Std.Data.HashMap
public import Std.Data.HashSet

public section

/-!
# The Kempe table of one ring

`table` computes for every trace of a ring in how many Kempe steps it leads to a trace that extends to the wheel (its *level*), up to turns of the ring and
renamings. Then it follows some given traces down to traces that extend, and keeps the rows it met. Nothing here is trusted.

A trace of length `R` without `0` is a number: its letters but the last are the digits in base 3, less one. The last letter follows from the others.
-/

namespace KempeSearch

/-- a wheel as seen from its ring: `tags` of the ring places after the first (`true` at the middle place of a hexagon). If `pin`, the hub has the color of
the first place. Letter `i` of the turned trace number `k` is letter `syms[k][i]`. -/
structure Ring where
  tags : Array Bool
  pin : Bool
  syms : Array (Array Nat)

/-- the ring of `n` hexagons, with its turns by whole hexagons (`2 j`) and these read backwards (`2 j + 1`) -/
def Ring.hexagons (n : Nat) : Ring where
  tags := (Array.range (2 * n - 1)).map (· % 2 == 0)
  pin := false
  syms := (Array.range (2 * n)).map fun k => (Array.range (2 * n)).map fun i => ((if k % 2 == 1 then 2 * n - 1 - i else i) + 2 * (k / 2)) % (2 * n)
/-- a wheel with a pinned hub -/
def Ring.pinned (tags : Array Bool) : Ring := ⟨tags, true, #[Array.range (tags.size + 1)]⟩

/-- a list of traces -/
abbrev Need := Array (Array Nat)

namespace Table

abbrev I := UInt32

/-- noncrossing matchings of `q` points, as flattened pairs -/
partial def mats (q : Nat) : Array (Array Nat) := go 0 [] #[] #[]
where go (k : Nat) (st : List Nat) (cur : Array Nat) (out : Array (Array Nat)) : Array (Array Nat) :=
  if st.length > q - k then out else if k = q then out.push cur else
    let out := match st with | [] => out | a :: st => go (k + 1) st (cur.push a |>.push k) out
    go (k + 1) (k :: st) cur out

structure C where
  g : Ring
  R : Nat
  p3 : Array Nat
  ms : Array (Array (Array Nat))
  mb : Array ByteArray
  /-- `wt[k R + q]`: the weight of the letter at `q` in the turned trace `k` -/
  wt : Array Nat

def mk (g : Ring) : C :=
  let R := g.tags.size + 1; let p3 := (Array.range (R + 1)).map (3 ^ ·)
  let ms := (Array.range (R + 1)).map fun q => if q % 2 = 0 then mats q else #[]
  { g, R, p3, ms, mb := ms.map fun l => ⟨(l.flatMap id).map (·.toUInt8)⟩,
    wt := Id.run do
      let mut w := Array.replicate (g.syms.size * R) 0
      for k in [0:g.syms.size] do for i in [0:R - 1] do w := w.set! (k * R + g.syms[k]![i]!) p3[i]!
      return w }

/-- the letters of a trace -/
def dec (c : C) (x : Nat) : Array Nat := Id.run do
  let mut d := Array.mkEmpty c.R; let mut x := x; let mut s := 0
  for _ in [0:c.R - 1] do
    let e := x % 3 + 1
    d := d.push e; s := s ^^^ e; x := x / 3
  return d.push s
def enc (c : C) (d : Array Nat) : Nat := Id.run do
  let mut x := 0
  for i in [1:c.R] do x := x * 3 + d[c.R - 1 - i]! - 1
  return x

def bit : Array Nat := #[1, 2, 4, 8]
def off : Array Nat := #[14, 13, 11, 7]
/-- the colors that each neighbor may have if the hub has the color `h`, as sets; none if one of them is empty -/
def free (c : C) (d : Array Nat) (h : Nat) : Array Nat := Id.run do
  let mut L := Array.mkEmpty c.R; let mut k := 0; let mut m := off[h]! &&& off[0]!
  for i in [0:c.R] do
    k := k ^^^ d[i]!; m := m &&& off[k]!
    if m = 0 then return #[]
    unless i + 1 < c.R && c.g.tags[i]! do L := L.push m; m := off[h]! &&& off[k]!
  return L
/-- the sets of colors from which the rest can be colored, back from the last neighbor, if the first one has the color `f` -/
def ext (c : C) (d : Array Nat) : Bool := Id.run do
  for h in [0:if c.g.pin then 1 else 4] do
    let L := free c d h
    if L.isEmpty then continue
    for f in [1:4] do
      if L[0]! &&& bit[f]! = 0 then continue
      let mut S := bit[f]!
      for i in [1:L.size] do
        S := if S = 1 || S = 2 || S = 4 || S = 8 then L[i]! &&& (15 ^^^ S) else L[i]!
        if S = 0 then break
      if S &&& off[f]! ≠ 0 then return true
  return false

/-- one coloring of the neighbors after the first two -/
partial def color (L : Array Nat) (f : Nat) (i p : Nat) (acc : List Nat) : Option (List Nat) :=
  if i = L.size then (if p ≠ f then some acc.reverse else none) else
    (List.range 4).findSome? fun g => if L[i]! &&& bit[g]! ≠ 0 && g ≠ p then color L f (i + 1) g (g :: acc) else none
/-- the colors of the hub and the neighbors, as digits in base 4 -/
def wit (c : C) (d : Array Nat) : Option Nat :=
  (List.range (if c.g.pin then 1 else 4)).findSome? fun h =>
    let L := free c d h
    if L.isEmpty then none else [1, 2, 3].findSome? fun f => if L[0]! &&& bit[f]! = 0 then none else
      (color L f 1 f []).map fun l => (h :: f :: l).foldr (fun x a => x + 4 * a) 0

/-- can the flips of the first `k / 2` arcs of the matching at `off` lead from `x` to a level below `r`? -/
partial def anyS (lev : ByteArray) (r : UInt8) (w : Array I) (m : ByteArray) (off k : Nat) (x : I) : Bool :=
  if k = 0 then lev.get! x.toNat < r
  else anyS lev r w m off (k - 2) x || anyS lev r w m off (k - 2) (x + w[(m.get! (off + k - 1)).toNat]! + w[(m.get! (off + k - 2)).toNat]!)

/-- flips of the letters different from `s`, as index changes -/
def flips (c : C) (d : Array Nat) (s : Nat) : Array I := Id.run do
  let mut w := #[]
  for i in [0:c.R] do
    let e := d[i]!
    if e ≠ s then w := w.push (if i < c.R - 1 then (UInt32.ofNat ((e ^^^ s) * c.p3[i]!)) - UInt32.ofNat (e * c.p3[i]!) else 0)
  return w
/-- first matching from number `j` on that no answer below `r` fits; `9999` = none left, the skip letter works -/
partial def scanM (lev : ByteArray) (r : UInt8) (w : Array I) (m : ByteArray) (x : I) (j : Nat) : Nat :=
  if j * w.size ≥ m.size then 9999 else if anyS lev r w m (j * w.size) w.size x then scanM lev r w m x (j + 1) else j
def winF (c : C) (lev : ByteArray) (r : UInt8) (x : Nat) (d : Array Nat) (s j : Nat) : Nat :=
  let w := flips c d s
  if w.size % 2 = 1 then 0 else if w.size = 0 then (if lev.get! x < r then 9999 else 0) else scanM lev r w c.mb[w.size]! (UInt32.ofNat x) j
def win (c : C) (lev : ByteArray) (r : UInt8) (x : Nat) (d : Array Nat) (s : Nat) : Bool := winF c lev r x d s 0 = 9999
/-- one trace: the matchings where the three skip letters fail, packed; a matching once passed stays passed -/
def step (c : C) (lev : ByteArray) (r : UInt8) (x j : Nat) : Nat :=
  let d := dec c x
  let a := winF c lev r x d 1 (j % 10000)
  if a = 9999 then 0 else
  let b := winF c lev r x d 2 (j / 10000 % 10000)
  if b = 9999 then 0 else
  let e := winF c lev r x d 3 (j / 100000000)
  if e = 9999 then 0 else a + 10000 * b + 100000000 * e + 1000000000000
def steps (c : C) (lev : ByteArray) (r : UInt8) (xs js : Array Nat) (a b : Nat) : Array Nat := Id.run do
  let mut out := Array.mkEmpty (b - a)
  for i in [a:b] do out := out.push (step c lev r xs[i]! (js[i]! % 1000000000000))
  return out

/-- the weights of the three letters in one turned trace, for its six renamings -/
@[inline] def six (c : C) (d : Array Nat) (k : Nat) : Nat × Nat × Nat := Id.run do
  let mut a := 0; let mut b := 0; let mut e := 0
  for q in [0:c.R] do
    let w := c.wt[k * c.R + q]!; let l := d[q]!
    if l = 1 then a := a + w else if l = 2 then b := b + w else e := e + w
  return (a, b, e)
def images (c : C) (d : Array Nat) : Array Nat := Id.run do
  let mut out := Array.mkEmpty (6 * c.g.syms.size)
  for k in [0:c.g.syms.size] do
    let (a, b, e) := six c d k
    out := out.push (b + 2 * e) |>.push (e + 2 * b) |>.push (a + 2 * e) |>.push (a + 2 * b) |>.push (b + 2 * a) |>.push (e + 2 * a)
  return out
def isMin (c : C) (d : Array Nat) (x : Nat) : Bool := Id.run do
  for k in [0:c.g.syms.size] do
    let (a, b, e) := six c d k
    if b + 2 * e < x || e + 2 * b < x || a + 2 * e < x || a + 2 * b < x || b + 2 * a < x || e + 2 * a < x then return false
  return true

/-- the traces that extend, and the smallest images of the others -/
def scan (c : C) (a b : Nat) : Array Nat × Array Nat := Id.run do
  let mut good := #[]; let mut bad := #[]
  for x in [a:b] do
    if x ≥ c.p3[c.R - 2]! then break
    let d := dec c x
    if d[c.R - 1]! = 0 then continue
    let mut i := c.R - 2
    while i > 0 && d[i]! = 1 do i := i - 1
    if d[i]! = 3 then continue
    if ext c d then good := good.push x else if isMin c d x then bad := bad.push x
  return (good, bad)

def pmap {α β} [Inhabited β] (l : Array α) (f : α → β) : Array β := (l.map fun a => Task.spawn fun _ => f a).map Task.get

/-- the levels known at the start: `0` if the trace extends, else `254` -/
def level0 (c : C) : ByteArray × Array Nat := Id.run do
  let N := c.p3[c.R - 1]!; let K := 256
  let parts := pmap (Array.range K) fun i => scan c (N / 3 * i / K) (N / 3 * (i + 1) / K)
  let mut lev := ByteArray.mk (Array.replicate N 254); let mut bad := #[]
  for (g, b) in parts do
    for x in g do
      let (a, b, e) := six c (dec c x) 0
      for y in [b + 2 * e, e + 2 * b, a + 2 * e, a + 2 * b, b + 2 * a, e + 2 * a] do lev := lev.set! y 0
    bad := bad ++ b
  return (lev, bad)

/-- the next levels, until all traces in `need` have one -/
partial def rounds (c : C) (need : Array Nat) (r : Nat) (lev : ByteArray) (bad fs : Array Nat) : Except String ByteArray := do
  if need.all fun x => lev.get! x < 254 then return lev
  let K := 256; let n := bad.size
  let res := pmap (Array.range K) fun i => steps c lev r.toUInt8 bad fs (n * i / K) (n * (i + 1) / K)
  let mut lev := lev; let mut left := Array.mkEmpty n; let mut fl := Array.mkEmpty n; let mut i := 0
  for l in res do
    for f in l do
      let x := bad[i]!
      if f = 0 then
        for y in images c (dec c x) do lev := lev.set! y r.toUInt8
      else left := left.push x; fl := fl.push f
      i := i + 1
  if n = left.size then throw s!"round {r}: no more traces are won, {n} are left"
  rounds c need (r + 1) lev left fl

def rep (c : C) (x : Nat) : Nat := (images c (dec c x)).foldl min x

partial def allS (w : Array I) (m : Array Nat) (k : Nat) (x : I) (out : Array I) : Array I :=
  if k = 0 then out.push x else allS w m (k - 2) (x + w[m[k - 1]!]! + w[m[k - 2]!]!) (allS w m (k - 2) x out)

/-- a row: its trace, the letter that the exchange leaves alone, the answers, and how many matchings there are -/
structure Row where
  x : Nat
  s : Nat
  as : Array Nat
  words : Nat
  deriving Inhabited

/-- the row of `x`, and the new traces it needs -/
def row (c : C) (lev : ByteArray) (seen : Std.HashSet Nat) (x : Nat) : Except String (Row × Array Nat) := do
  let d := dec c x; let r := lev.get! x
  let mut best : Option (Nat × Nat × Array Nat × Array (Array I)) := none
  for s in [1, 2, 3] do
    if !win c lev r x d s then continue
    let w := flips c d s
    let opts := (c.ms[w.size]!).map fun m => allS w m m.size (UInt32.ofNat x) #[]
    let mut nr : Std.HashSet Nat := {}; let mut new : Array Nat := #[]; let mut cost := 0; let mut hard := #[]
    for o in opts do
      if o.any fun y => lev.get! y.toNat = 0 then continue
      let o := (o.filter fun y => lev.get! y.toNat < r).map fun y => (rep c y.toNat, (lev.get! y.toNat).toNat)
      if o.any fun (y, _) => seen.contains y then continue
      hard := hard.push o
    -- traces that are the only choice first, then the lowest level
    for o in hard.qsort (fun a b => a.size < b.size) do
      if o.any fun (y, _) => nr.contains y then continue
      let (y, l) := o.foldl (fun (a : Nat × Nat) b => if b.2 < a.2 then b else a) (0, 999)
      nr := nr.insert y; new := new.push y; cost := cost + l * l * l
    if (best.map fun b => decide (cost < b.1)).getD true then best := some (cost, s, new, opts)
  let some (_, s, new, opts) := best | throw "a row fails"
  let nr := new.foldl (·.insert ·) (∅ : Std.HashSet Nat)
  -- few answers that cover all matchings
  let usable := fun (y : I) => let l := lev.get! y.toNat; l = 0 || (l < r && (let q := rep c y.toNat; seen.contains q || nr.contains q))
  let mut count : Std.HashMap I Nat := {}
  for o in opts do for y in o do if lev.get! y.toNat < r then count := count.insert y (count.getD y 0 + 1)
  let mut us : Std.HashSet I := {}
  for (y, _) in count do if usable y then us := us.insert y
  let mut ch : Std.HashSet I := {}; let mut as := #[]
  for o in opts.qsort (fun a b => a.size < b.size) do
    if o.any ch.contains then continue
    let (y, _) := o.foldl (fun (a : I × Nat) y => if us.contains y then (let k := count.getD y 0; if k > a.2 then (y, k) else a) else a) (0, 0)
    ch := ch.insert y; as := as.push y.toNat
  return (⟨x, s, as, opts.size⟩, new)

/-- all rows, the highest level first -/
def closure (c : C) (lev : ByteArray) (need : Array Nat) : Except String (Array Row) := do
  let top := need.foldl (fun a x => max a (lev.get! x).toNat) 0
  let mut at_ : Array (Array Nat) := Array.replicate (top + 1) #[]; let mut seen : Std.HashSet Nat := {}
  for x in need do
    let x := rep c x
    unless seen.contains x do seen := seen.insert x; at_ := at_.modify (lev.get! x).toNat (·.push x)
  let mut out := #[]
  for i in [0:top] do
    for x in at_[top - i]! do
      let (w, new) ← row c lev seen x
      out := out.push w
      for y in new do unless seen.contains y do seen := seen.insert y; at_ := at_.modify (lev.get! y).toNat (·.push y)
  return out

end Table

inductive TAns
  | ext (w : Nat)
  | row (j k g : Nat)

/-- a row as the kernel reads it: the trace, the columns of the answers, the answers -/
structure TRow where
  t : Nat
  cols : Array (Nat × Nat)
  as : Array TAns
  words : Nat
  deriving Inhabited

open Table in
/-- the table for the traces `need` that do not extend. The colors of each row are renamed so that its exchange leaves `1` alone. -/
def table (g : Ring) (need : Array (Array Nat)) : Except String (Array TRow) := do
  let c := mk g
  let (lev, bad) := level0 c
  let need := need.map (enc c)
  let lev ← rounds c need 1 lev bad (Array.replicate bad.size 1000000000000)
  let rs ← closure c lev (need.filter fun x => lev.get! x ≠ 0)
  let sw := fun (s e : Nat) => if e = s then 1 else if e = 1 then s else e
  let perms : Array (Array Nat) := #[#[0,1,2,3], #[0,1,3,2], #[0,2,1,3], #[0,2,3,1], #[0,3,1,2], #[0,3,2,1]]
  let ts := rs.map fun r => (dec c r.x).map (sw r.s)
  let mut ix : Std.HashMap Nat Nat := {}
  for i in [0:rs.size] do ix := ix.insert rs[i]!.x i
  let mut out := #[]
  for i in [0:rs.size] do
    let r := rs[i]!; let ds := r.as.map fun y => (dec c y).map (sw r.s)
    let mut as := #[]
    for a in [0:ds.size] do
      let d := ds[a]!
      if lev.get! r.as[a]! = 0 then
        let some w := wit c d | throw "a trace of level 0 does not extend"
        as := as.push (.ext w)
      else
        let some j := ix[rep c r.as[a]!]? | throw "an answer is no row"
        let u := ts[j]!
        let some (k, g) := (List.range g.syms.size).findSome? fun k => (List.range 6).findSome? fun p =>
          if (List.range c.R).all fun q => perms[p]![u[g.syms[k]![q]!]!]! = d[q]! then some (k, p) else none | throw "an answer is no image of its row"
        as := as.push (.row j k g)
    let cols := (Array.range c.R).map fun q => ds.zipIdx.foldl (fun (lo, hi) (d, i) => (lo + d[q]! % 2 * 2 ^ i, hi + d[q]! / 2 * 2 ^ i)) (0, 0)
    out := out.push ⟨ts[i]!.foldr (fun e x => e + 4 * x) 0, cols, as, r.words⟩
  return out

open Table in
/-- colors of the wheel for the traces of `need` that extend, without repetitions -/
def wits (g : Ring) (need : Array (Array Nat)) : Array Nat :=
  let c := mk g
  need.foldl (fun a d => match wit c d with | some w => if a.contains w then a else a.push w | none => a) #[]

/-! ### The four rings -/

/-- a ring and the traces from which its table starts -/
structure Job where
  ring : Ring
  need : Need

/-- the trace of a ring word -/
def sums (w : Array Nat) : Array Nat := (Array.range w.size).map fun i => w[i]! ^^^ w[(i + 1) % w.size]!

/-- the wheel 6 5 6 5 6 5 with the ring words `0 e f 0 a 0 b 0 d`; `e`, `a` and the third `0` are middle places -/
def job113 : Job where
  ring := .pinned #[true, false, false, true, false, false, true, false]
  need := Id.run do
    let mut o := #[]
    for e in [1:4] do for f in [1:4] do for a in [1:4] do for b in [1:4] do for d in [1:4] do if e != f then o := o.push (sums #[0, e, f, 0, a, 0, b, 0, d])
    return o
/-- the wheel 6 5 5 5 6 5 6 5 with the ring words `0 e f 0 l 0 a 0 b 0 d` -/
def job313 : Job where
  ring := .pinned #[true, false, false, false, false, true, false, false, true, false]
  need := Id.run do
    let mut o := #[]
    for e in [1:4] do for f in [1:4] do for l in [1:4] do for a in [1:4] do for b in [1:4] do for d in [1:4] do
      if e != f then o := o.push (sums #[0, e, f, 0, l, 0, a, 0, b, 0, d])
    return o
/-- `n` hexagons, with the ring word `0 1 0 1 …` -/
def jobHex (n : Nat) : Job := ⟨.hexagons n, #[Array.replicate (2 * n) 1]⟩
def job7 : Job := jobHex 7
def job9 : Job := jobHex 9

end KempeSearch
