module


@[expose] public section

/-!
# Finding the data of a hub check

Compiled search, not part of the proof: the kernel checks everything found here again. For one hub degree it finds the
table of bounds for a spoke and its two neighbors, the placements that are needed, and the cost of each range of
spoke classes. Only core Lean, so that it can be precompiled.
-/
namespace Tool

/-- a pattern code and the number of the placement it comes from -/
structure Item where
  K : Nat
  id : Nat
deriving Inhabited

partial def pop (x : Nat) (acc : Nat := 0) : Nat :=
  if x == 0 then acc else
    let w : UInt64 := x.toUInt64
    let w : UInt64 := w - ((w >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64))
    let w : UInt64 := (w &&& (0x3333333333333333 : UInt64)) + ((w >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64))
    let w : UInt64 := (w + (w >>> (4 : UInt64))) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
    pop (x >>> 64) (acc + ((w * (0x0101010101010101 : UInt64)) >>> (56 : UInt64)).toNat)

/-- a partial word: `d` settled losses, `s` open patterns, `q` = sort key -/
structure Sta where
  d : Nat
  s : Nat
  q : Nat
deriving Inhabited

structure Out where
  used : Array Bool
  /-- about how long the kernel will take -/
  work : Nat := 0
  bad : Array Nat := #[]

/-- mark one of the placements `l`, an old one if possible -/
def mark (o : Out) (l : List Nat) : Out :=
  if l.any (fun i => o.used[i]!) then o else match l with
    | [] => o
    | i :: _ => { o with used := o.used.set! i true }

def bitsOf (x : Nat) : List Nat := Id.run do
  let mut x := x; let mut r := []
  while x != 0 do
    let b := x.log2
    r := b :: r; x := x ^^^ (1 <<< b)
  return r

/-- the largest `#P - #G` over all words without a placement, letters in the order `ord`; words that cannot exceed `T` are
dropped. `none`: every word is dropped, or there is more than `lim` work -/
def dom (P G C : Array Item) (ord : Array Nat) (T : Option Int) (out : Out) (lim : Nat := 2 ^ 60) : Option Int × Out := Id.run do
  let mut out := out
  let ps := P.filter (·.K != 0); let gs := G.filter (·.K != 0)
  let z : Int := (P.size - ps.size : Nat) - (G.size - gs.size : Nat)
  let zero := (C.filter (·.K == 0)).toList.map (·.id)
  if !zero.isEmpty then return (none, mark out zero)
  let mut M : Int := ps.size + z - T.getD (-100000)
  if M ≤ 0 then return (none, out)
  let mut rel := 0
  for u in ord do
    if (ps.any (fun i => (i.K >>> (5 * u)) &&& 31 != 0)) || gs.any (fun i => (i.K >>> (5 * u)) &&& 31 != 0) then
      rel := rel ||| (31 <<< (5 * u))
  let mut cs : Array Item := #[]
  for i in C do
    if i.K &&& rel == i.K && !cs.any (fun j => j.K == i.K) then cs := cs.push i
  let all := ps ++ gs ++ cs
  let p := ps.size
  let isp := (1 <<< p) - 1
  let cfg := ((1 <<< cs.size) - 1) <<< (p + gs.size)
  -- last letter of every item
  let mut lst := Array.replicate ord.size 0
  let mut km : Array (Array Nat) := Array.replicate ord.size (Array.replicate 5 0)
  for i in [0:all.size] do
    let K := all[i]!.K
    let mut l := 0
    for o in [0:ord.size] do
      let c := (K >>> (5 * ord[o]!)) &&& 31
      if c != 0 then
        l := o
        for a in [0:5] do
          if (c >>> a) &&& 1 == 1 then km := km.modify o (fun r => r.modify a (fun m => m ||| (1 <<< i)))
    lst := lst.modify l (fun m => m ||| (1 <<< i))
  let mut L : Array Sta := #[⟨0, ((1 <<< all.size) - 1) ^^^ isp, 0⟩]
  for o in [0:ord.size] do
    if L.isEmpty || out.work > lim then break
    if km[o]!.all (· == 0) then continue
    let ls := lst[o]!
    let ks := km[o]!.toList.eraseDups
    let mut N : Array Sta := #[]
    for x in L do
      for k in ks do
        let kp := k &&& isp
        let kn := k ^^^ kp
        let s := (x.s ^^^ (x.s &&& kn)) ||| kp
        let e := s &&& ls
        let dead := e &&& cfg
        if dead != 0 then
          if !(bitsOf dead).any (fun b => out.used[all[b]!.id]!) then
            out := mark out ((bitsOf dead).map (fun b => all[b]!.id))
          continue
        let d := x.d + pop e
        let s := s ^^^ e
        if (d + pop (s &&& isp) : Int) ≥ M then continue
        N := N.push ⟨d, s, d + pop s⟩
    let mut R : Array Sta := #[]
    let mut cmp := 0
    for x in N.qsort (fun a b => a.q < b.q) do
      cmp := cmp + R.size
      if !R.any (fun y => y.d ≤ x.d && y.s &&& x.s == y.s) then R := R.push x
    out := { out with work := out.work + 100 * ks.length * L.size + cmp * all.size / 64 }
    L := R
  if L.isEmpty || out.work > lim then return (none, out)
  let best := L.foldl (fun b x => max b ((p : Int) + z - x.d)) (-100000)
  return (some best, out)

/-- the hub: degree, receiving and sending codes around spoke 1, one code per placement -/
structure Hub where
  n : Nat
  P : Array Nat
  G : Array Nat
  C : Array Nat

/-- rotate a code by `r` spokes -/
def rot (n r K : Nat) : Nat :=
  let w := 5 * n
  let rb (w s x : Nat) : Nat := ((x <<< s) % 2 ^ w) ||| (x >>> (w - s))
  rb w (5 * r) (K % 2 ^ w) ||| (rb w (5 * r) ((K >>> w) % 2 ^ w) <<< w) ||| (rb (3 * w) (15 * r) (K >>> (2 * w)) <<< (2 * w))

def Hub.turns (h : Hub) (A : Array Nat) : Array Item :=
  (Array.range h.n).flatMap (fun r => (Array.range A.size).map (fun i => ⟨rot h.n r A[i]!, i⟩))

/-- the letters near spoke 1 first -/
def Hub.nearOrd (h : Hub) : Array Nat := Id.run do
  let n := h.n
  let mut o : Array Nat := #[]
  let is := (Array.range n).qsort (fun a b =>
    let k := fun (i : Nat) => (min ((i + n - 1) % n) ((1 + n - i) % n)) * n + i
    k a < k b)
  for i in is do
    for u in [i, n + i, n + (i + n - 1) % n, 2 * n + 3 * i, 2 * n + 3 * i + 1, 2 * n + 3 * i + 2] do
      if u ≥ 3 && !o.contains u then o := o.push u
  return o

/-- the bounds for a spoke of class `b` between neighbors of classes `a`, `c`: entry `25 a + 5 b + c` -/
def Hub.table (h : Hub) (out : Out) : Array Nat × Out := Id.run do
  let mut out := out
  let mut F := #[]
  let C := h.turns h.C
  let item (l : Array Nat) := l.map (fun K => (⟨K, 0⟩ : Item))
  let P := item h.P; let G := item h.G
  let ord := h.nearOrd
  for t in [0:125] do
    let ok (i : Item) : Bool := !(i.K.testBit (t / 25)) && !(i.K.testBit (5 + t / 5 % 5)) && !(i.K.testBit (10 + t % 5))
    let cut (l : Array Item) := (l.filter ok).map (fun i => { i with K := (i.K >>> 15) <<< 15 })
    let (b, o) := dom (cut P) (cut G) (cut C) ord none out
    out := o
    F := F.push (b.getD 0).toNat
  return (F, out)

/-- the orders to choose from: the last spoke, then the letters behind the spokes, from any of them on -/
def Hub.ords (n : Nat) : Array (Array Nat) := (Array.range n).map fun r =>
  #[n - 1] ++ (Array.range n).flatMap (fun i => let i := (i + r) % n; #[2 * n + 3 * i, 2 * n + 3 * i + 1, 2 * n + 3 * i + 2, n + i])

structure Env where
  n : Nat
  T : Int
  D : Nat
  F : Array Nat
  p : Nat
  ords : Array (Array Nat)

structure Leaf where
  P : Array Item
  G : Array Item
  C : Array Item

/-- what the walk has found: the cost and the best order for every key, and the counts still to do for the present key -/
structure St where
  out : Out
  cost : Array Nat
  ord : Array Nat
  last : Nat := 0
  todo : Array Leaf := #[]

/-- the best order for all counts of one key -/
def St.settle (e : Env) (key : Nat) (st : St) : St := Id.run do
  if st.todo.isEmpty then return st
  let mut st := st
  let mut best : Option (Nat × Out × Bool) := none
  for q in [0:e.ords.size] do
    let r := (st.last + q) % e.ords.size
    let lim := match best with | none => 2 ^ 60 | some b => b.2.1.work
    let mut out := { st.out with work := 0 }
    let mut bad := false
    for l in st.todo do
      if out.work < lim then
        let (b, o) := dom l.P l.G l.C e.ords[r]! (some e.T) out lim
        out := o; bad := bad || b.isSome
    if out.work < lim then best := some (r, out, bad)
  let some (r, out, bad) := best | return st
  let out := if bad then { out with bad := out.bad.push key } else out
  return { st with out := out, cost := st.cost.modify key (· + out.work + 100 * st.todo.size), ord := st.ord.set! key r, last := r, todo := #[] }

/-- all maximal sequences of spoke classes whose bounds allow more than `T` -/
partial def walk (e : Env) (i : Nat) (sp : Array Nat) (acc : Int) (P G C : Array Item) (st : St) : St := Id.run do
  let n := e.n
  let mut st := st
  let bound (a b c : Nat) : Int := e.F[25 * a + 5 * b + c]!
  let key := fun (sp : Array Nat) => (Array.range e.p).foldl (fun x q => 5 * x + sp.getD q 0) 0
  if i == n - 1 then
    let op := (List.range 5).any (fun x => decide (acc + bound sp[n - 3]! sp[n - 2]! x + bound sp[n - 2]! x sp[0]! +
      bound x sp[0]! sp[1]! > e.T))
    return if op then { st with todo := st.todo.push ⟨P, G, C⟩ } else st
  for c in [0:5] do
    let sp' := sp.push c
    let smaller := (List.range i).any (fun j => Id.run do
      for q in [0:i - j] do
        let a := sp'[j + 1 + q]!; let b := sp'[q]!
        if a > b then return true
        if a < b then return false
      return false)
    if smaller then continue
    let acc' := if i ≥ 2 then acc + bound sp[i - 2]! sp[i - 1]! c else acc
    if acc' + e.D * (n - (i - 1)) ≤ e.T then continue
    let ok (x : Item) : Bool := !x.K.testBit (5 * i + c)
    let cut (l : Array Item) := (l.filter ok).map (fun x => { x with K := (x.K >>> (5 * i + 5)) <<< (5 * i + 5) })
    let C' := cut C
    if i + 1 ≥ e.p then st := { st with cost := st.cost.modify (key sp') (fun x => x + 4 * (P.size + G.size + C.size)) }
    let dead := (C'.filter (·.K == 0)).toList.map (·.id)
    if !dead.isEmpty then st := { st with out := mark st.out dead }; continue
    st := walk e (i + 1) sp' acc' (cut P) (cut G) C' st
    if i + 1 == e.p then st := st.settle e (key sp')
  return st

structure Found where
  F : Array Nat
  D : Nat
  used : Array Nat
  cost : Array Nat
  ord : Nat
  bad : Array Nat

/-- everything for one hub; `p` classes name a range -/
def Hub.find (h : Hub) (p : Nat) : Found :=
  let n := h.n
  let (F, out) := h.table { used := Array.replicate h.C.size false }
  let D := F.foldl max 0
  let e : Env := { n := n, T := 10 * (n : Int) - 60, D := D, F := F, p := p, ords := Hub.ords n }
  let G := (h.turns (h.G)).map (fun i => { i with id := 0 })
  let st := walk e 0 #[] 0 (h.turns h.P) G (h.turns h.C) { out := out, cost := Array.replicate (5 ^ p) 0, ord := Array.replicate (5 ^ p) 0 }
  { F := F, D := D, used := (Array.range h.C.size).filter (fun i => st.out.used[i]!), cost := st.cost,
    ord := st.ord.foldr (fun r x => 16 * x + r) 0, bad := st.out.bad }

/-- cut the ranges into `k` parts of about equal cost -/
def cuts (cost : Array Nat) (k : Nat) : Array Nat := Id.run do
  let tot := cost.foldl (· + ·) 0
  let mut r := #[0]; let mut acc := 0
  for i in [0:cost.size] do
    if r.size < k && acc * k ≥ tot * r.size && acc > 0 && r.back! < i then r := r.push i
    acc := acc + cost[i]!
  while r.size < k do r := r.push cost.size
  return r.push cost.size
end Tool
