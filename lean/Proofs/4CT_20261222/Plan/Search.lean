module

public import Plan.Contract

public section

/-!
# The search for a contraction

A contraction makes the two countries at the ends of some edges one. It proves a configuration reducible if none of the colorings that it leaves
has a word on the ring that is still live after the Kempe rounds. In other words: no coloring of the countries, in which exactly the contracted
edges have the same color on both sides, has a live word.

`contraction` tries all sets of edges, small ones first. Each time a set fails, one coloring shows why, and all colorings with the same colors
on the ring are looked at: every set of edges that one of them leaves without a change of color fails too, and is not tried later. Few sets are
ever tested in full. The sets that are known to fail are bits of a table: the set `e₁ < … < e_k` has the number `Σ C(e_i, i)`. Compiled search, not part of the proof: the kernel checks the contraction that comes out.
-/
namespace Plan
open Tool

/-- A configuration for the search. Its countries are `0, …, n - 1`, those of the ring first. -/
structure Net where
  r : Nat
  n : Nat
  /-- the edges with an inner end, smaller country first -/
  E : Array (Nat × Nat)
  /-- for every country the edges to smaller ones, as (country, edge) -/
  A : Array (Array (Nat × Nat))
  /-- the binomials `C(e, i)` for `i ≤ 8`, at `9 * e + i` -/
  bin : Array Nat
  /-- the live words: bit `w % 8` of byte `w / 8` -/
  live : ByteArray

/-- the set of live words as bytes -/
def bytes (N X : Nat) : ByteArray := Id.run do
  let mut o := ByteArray.emptyWithCapacity (N / 8 + 512)
  for b in [0:N / 4096 + 1] do
    let x := (X >>> (4096 * b)) &&& (2 ^ 4096 - 1)
    for i in [0:512] do o := o.push ((x >>> (8 * i)) &&& 255).toUInt8
  return o

def Net.of (c : RConf) (live : Nat) : Net := Id.run do
  let mut E := #[]; let mut A := Array.replicate c.n #[]
  for v in [c.r:c.n] do
    for u in c.adj[v + 1]! do
      if u ≤ v then A := A.modify v (·.push (u - 1, E.size)); E := E.push (u - 1, v)
  let mut bin := #[1, 0, 0, 0, 0, 0, 0, 0, 0]
  for e in [1:E.size + 1] do
    for i in [0:9] do bin := bin.push (bin[9 * (e - 1) + i]! + if i == 0 then 0 else bin[9 * (e - 1) + i - 1]!)
  return ⟨c.r, c.n, E, A, bin, bytes (3 ^ (c.r - 1)) live⟩

/-- Is the word of a coloring live? The word starts at the edge between the first and the last country of the ring and runs backwards. -/
def Net.isLive (G : Net) (c : ByteArray) : Bool := Id.run do
  let mut w := 0; let mut p := 1; let mut a := c.get! 0
  for q in [0:G.r - 1] do
    let b := c.get! (G.r - 1 - q)
    w := w + ((a ^^^ b).toNat - 1) * p; p := 3 * p; a := b
  return (G.live.get! (w / 8)).toNat.testBit (w % 8)

partial def find (p : Array Nat) (a : Nat) : Nat := let b := p[a]!; if b == a then a else find p b

/-- The parts that the edges in `X` make, if they are trees and no other edge has both ends in one part. -/
def Net.parts (G : Net) (X : UInt64) : Option (Array Nat) := Id.run do
  let mut p := Array.range G.n
  for i in [0:G.E.size] do
    if (X >>> i.toUInt64) &&& 1 == 1 then
      let (u, v) := G.E[i]!; let a := find p u; let b := find p v
      if a == b then return none
      p := p.set! (max a b) (min a b)
  let q := p.mapIdx fun i _ => find p i
  for i in [0:G.E.size] do
    if (X >>> i.toUInt64) &&& 1 == 0 then
      let (u, v) := G.E[i]!
      if q[u]! == q[v]! then return none
  for i in [0:G.r] do if q[i]! == q[(i + 1) % G.r]! then return none
  return some q

/-- does a country of `l` have the color `x`? -/
partial def meets (c : ByteArray) (x : UInt8) (l : Array Nat) (i : Nat) : Bool :=
  if h : i < l.size then c.get! l[i] == x || meets c x l (i + 1) else false

/-- Colors the parts in the order `ord`, part `i` unlike those in `B[i]`, until the word is live. `m` is the number of colors used. -/
partial def Net.color (G : Net) (ord : Array Nat) (B : Array (Array Nat)) (rep : Array Nat) (i : Nat) (m : UInt8) (c : ByteArray) :
    Bool × ByteArray :=
  if i < ord.size then go 0 c
  else
    let f := rep.foldl (fun (o : ByteArray) v => o.push (c.get! v)) (ByteArray.emptyWithCapacity G.n)
    if G.isLive f then (true, f) else (false, c)
where
  go (x : UInt8) (c : ByteArray) : Bool × ByteArray :=
    if x < 4 && x ≤ m then
      if meets c x B[i]! 0 then go (x + 1) c
      else
        let (b, c) := G.color ord B rep (i + 1) (if x == m then m + 1 else m) (c.set! ord[i]! x)
        if b then (true, c) else go (x + 1) c
    else (false, c)

/-- a coloring with a live word in which the countries of each part have one color, and neighboring parts different ones -/
def Net.witness (G : Net) (rep : Array Nat) : Option ByteArray := Id.run do
  let mut N : Array (Array Nat) := Array.replicate G.n #[]
  for (u, v) in G.E ++ (Array.range G.r).map fun i => (i, (i + 1) % G.r) do
    let a := rep[u]!; let b := rep[v]!
    if a != b then
      unless N[a]!.contains b do N := (N.modify a (·.push b)).modify b (·.push a)
  -- next comes always the part with the most neighbors among those before it
  let mut ord := #[]; let mut B := #[]
  let k := (Array.range G.n).foldl (fun s v => if rep[v]! == v then s + 1 else s) 0
  for _ in [0:k] do
    let mut best := G.n; let mut top := 0
    for v in [0:G.n] do
      if rep[v]! == v && !ord.contains v then
        let s := 1 + 100 * (N[v]!.foldl (fun s w => if ord.contains w then s + 1 else s) 0) + N[v]!.size
        if s > top then best := v; top := s
    B := B.push (N[best]!.filter ord.contains); ord := ord.push best
  let (b, c) := G.color ord B rep 0 0 (ByteArray.mk (Array.replicate G.n 0))
  return if b then some c else none

/-- the edges from a country to smaller ones of the color `x`: how many more are allowed after them, and the number of the set with them. `d` is
the size of a full set. -/
partial def same (bin : Array Nat) (d : Nat) (c : ByteArray) (x : UInt8) (l : Array (Nat × Nat)) (i k s : Nat) : Option (Nat × Nat) :=
  if h : i < l.size then
    let (u, e) := l[i]
    if c.get! u == x then (if k == 0 then none else same bin d c x l (i + 1) (k - 1) (s + bin[9 * e + (d + 1 - k)]!)) else same bin d c x l (i + 1) k s
  else some (k, s)

def bit (D : ByteArray) (s : Nat) : Bool := (D.get! (s / 8) >>> (s % 8).toUInt8) &&& 1 == 1
def setBit (D : ByteArray) (s : Nat) : ByteArray := D.set! (s / 8) (D.get! (s / 8) ||| (1 <<< (s % 8).toUInt8))

/-- For the colors that `c` gives the ring: marks all sets of `d` edges that some coloring leaves without a change of color. `k` is how many are
still to come. -/
partial def Net.spoil (G : Net) (d v k s : Nat) (c D : ByteArray) : ByteArray × ByteArray :=
  if v < G.n then go 0 c D else (c, if k == 0 then setBit D s else D)
where
  go (x : UInt8) (c D : ByteArray) : ByteArray × ByteArray :=
    if x < 4 then
      match same G.bin d c x G.A[v]! 0 k s with
      | some (k', s') => let (c, D) := G.spoil d (v + 1) k' s' (c.set! v x) D; go (x + 1) c D
      | none => go (x + 1) c D
    else (c, D)

/-- Tries the sets with `k` more edges, numbered from `e` on, beside those in `X`, the set with number `s`. `D` marks the sets known to fail. -/
partial def Net.sets (G : Net) (ok : List (Nat × Nat) → Bool) (d e k : Nat) (X : UInt64) (s : Nat) (D : ByteArray) :
    Option (List (Nat × Nat)) × ByteArray :=
  if e + k ≤ G.E.size then
    let Y := X ||| (1 <<< e.toUInt64); let t := s + G.bin[9 * e + (d + 1 - k)]!
    let (r, D) : Option (List (Nat × Nat)) × ByteArray :=
      if k == 1 && bit D t then (none, D) else match G.parts Y with
      | none => (none, D)
      | some p =>
        if k == 1 then match G.witness p with
          | some c => (none, (G.spoil d G.r d 0 c D).2)
          | none =>
            let l := (List.range G.E.size).filterMap fun i =>
              if (Y >>> i.toUInt64) &&& 1 == 1 then let (u, v) := G.E[i]!; some (u + 1, v + 1) else none
            (if ok l then some l else none, D)
        else G.sets ok d (e + 1) (k - 1) Y t D
    if r.isSome then (r, D) else G.sets ok d (e + 1) k X s D
  else (none, D)

/-- The first contraction with at most `most ≤ 8` edges that leaves no live word and has all side conditions; edges are pairs of countries of the table. -/
def contraction (c : RConf) (live most : Nat) : Option (List (Nat × Nat)) := Id.run do
  let G := Net.of c live; let C := Cf.of (conf c)
  let ok (X : List (Nat × Nat)) : Bool :=
    (match cert C X with | .ok _ => true | .error _ => false) && (qplan c.r (merged c X)).any (·.W ≤ 16)
  for k in [1:most + 1] do
    let D := ByteArray.mk (Array.replicate (G.bin[9 * G.E.size + k]! / 8 + 1) 0)
    if let (some X, _) := G.sets ok k 0 k 0 0 D then return some X
  return none

end Plan
