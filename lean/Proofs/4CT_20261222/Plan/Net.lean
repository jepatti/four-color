module

public import Init

@[expose] public section

/-!
# The network from product to stacked coordinates

Compiled search, not part of the proof: the kernel checks the network. Only core Lean, so that it can be precompiled.
-/
namespace Plan

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def popcount (x : Nat) : Nat := Id.run do
  let mut c := 0; let mut y := x
  while y > 0 do c := c + y % 2; y := y / 2
  return c

/-- offsets of the blocks and the stacked position of every word -/
def layout (k : Nat) : Array Nat × Array Nat := Id.run do
  let n := k - 1
  let mut off := Array.replicate (n + 1) 0
  let mut o := 0
  for j in [0:n+1] do off := off.set! j o; o := o + choose n j * 2 ^ j
  -- rank of each mask within its popcount class (masks in increasing order)
  let mut cnt := Array.replicate (n + 1) 0
  let mut rank := Array.replicate (2 ^ n) 0
  for mask in [0:2^n] do
    let c := popcount mask
    rank := rank.set! mask cnt[c]!; cnt := cnt.set! c (cnt[c]! + 1)
  let ch := (Array.range (n + 1)).map (choose n)
  let N3 := 3 ^ n
  let mut perm := Array.replicate N3 0
  for i in [0:N3] do
    let mut x := i; let mut pm := 0; let mut y := 0; let mut t := 0
    for q in [0:n] do
      let dg := x % 3; x := x / 3
      if dg != 0 then pm := pm ||| (1 <<< q); y := y ||| ((dg - 1) <<< t); t := t + 1
    perm := perm.set! i (off[t]! + y * ch[t]! + rank[pm]!)
  return (off, perm)

/-- A bit array (one byte per bit) as a Nat, by a balanced tree of shifts. -/
partial def bitsToNat (b : ByteArray) : Nat :=
  let rec go (lo hi : Nat) : Nat :=
    if hi - lo ≤ 64 then Id.run do
      let mut x := 0
      for i in [lo:hi] do
        if b[hi - 1 - (i - lo)]! != 0 then x := 2 * x + 1 else x := 2 * x
      return x
    else
      let mid := lo + (hi - lo) / 2
      go lo mid ||| (go mid hi <<< (mid - lo))
  go 0 b.size

structure BState where
  stages : Array ByteArray

/-- Benes network: stages `(d, M)` that route input `i` to output `perm[i]` -/
partial def benes (perm : Array Nat) (nbits : Nat) : List (Nat × Nat) := Id.run do
  let N := 1 <<< nbits
  let mut full := (List.range N).toArray
  for i in [0:perm.size] do full := full.set! i perm[i]!
  let nst := 2 * nbits - 1
  let stages0 : Array ByteArray := Array.replicate nst (ByteArray.mk (Array.replicate N 0))
  let rec rec_ (p : Array Nat) (base lvl : Nat) (st : Array ByteArray) : Array ByteArray := Id.run do
    let L := p.size
    let mut st := st
    if L == 2 then
      if p[0]! == 1 then st := st.modify lvl (·.set! base 1)
      return st
    let h := L / 2
    let mut inv := Array.replicate L 0
    for i in [0:L] do inv := inv.set! p[i]! i
    let mut sub : Array Nat := Array.replicate L 2   -- 2 = unset
    for s0 in [0:h] do
      if sub[s0]! != 2 then continue
      let mut i := s0; let mut s := 0
      let mut go := true
      while go && sub[i]! == 2 do
        sub := sub.set! i s
        let i2 := if i < h then i + h else i - h
        sub := sub.set! i2 (1 - s)
        let o2 := p[i2]!
        let o3 := if o2 < h then o2 + h else o2 - h
        let j := inv[o3]!
        i := j; s := 1 - sub[i2]!
        if sub[i]! != 2 then go := false
    let mut up := Array.replicate h 0
    let mut lo := Array.replicate h 0
    for i in [0:L] do
      if sub[i]! == 0 then up := up.set! (i % h) (p[i]! % h)
      else lo := lo.set! (i % h) (p[i]! % h)
    let last := 2 * nbits - 2 - lvl
    for q in [0:h] do
      if sub[q]! == 1 then st := st.modify lvl (·.set! (base + q) 1)
      if sub[inv[q]!]! == 1 then st := st.modify last (·.set! (base + q) 1)
    st := rec_ up base (lvl + 1) st
    st := rec_ lo (base + h) (lvl + 1) st
    return st
  let st := rec_ full 0 0 stages0
  return (List.range nst).map fun l =>
    (if l < nbits then 1 <<< (nbits - 1 - l) else 1 <<< (l - nbits + 1), bitsToNat st[l]!)

def bitLength (x : Nat) : Nat := Id.run do
  let mut c := 0; let mut y := x
  while y > 0 do c := c + 1; y := y / 2
  return c

/-- The network of ring size `k` -/
def netK (k : Nat) : List (Nat × Nat) :=
  let (_, perm) := layout k
  benes perm (bitLength (3 ^ (k - 1) - 1))

end Plan
