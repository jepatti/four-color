module

public import MoreSearch

public section

/-!
# A search that ranks the classes first

`MoreSearch` guesses the order of the classes from single words of one member, and corrects the guess where it was wrong. For some halves this takes hours.
Here the member is so large that its words show every set of colors on the pentagons of the run, and a class gets its rank only when
one split repairs all its words at once. That takes longer at the start, and then the search hardly ever goes wrong.
No theorem depends on what it says.
-/

namespace Search

/-- `n` bits, all 0 -/
def noBits (n : Nat) : ByteArray := (n / 8 + 1).fold (fun _ _ b => b.push 0) (ByteArray.emptyWithCapacity (n / 8 + 1))

@[inline] def bit (b : ByteArray) (x : UInt32) : Bool := (b.get! (x >>> 3).toNat >>> (x &&& 7).toUInt8) &&& 1 == 1

@[inline] def setBit (b : ByteArray) (x : UInt32) : ByteArray :=
  let i := (x >>> 3).toNat
  b.set! i (b.get! i ||| ((1 : UInt8) <<< (x &&& 7).toUInt8))

/-- whether all words `x + (a sum of some of ds)` are marked in `bad` -/
partial def allBad (bad : ByteArray) (ds : Array UInt32) (x : UInt32) (i : Nat) : Bool :=
  if h : i < ds.size then allBad bad ds x (i + 1) && allBad bad ds (x + ds[i]) (i + 1) else bit bad x

/-- mark these words -/
partial def mark (ds : Array UInt32) (x : UInt32) (i : Nat) (m : ByteArray) : ByteArray :=
  if h : i < ds.size then mark ds (x + ds[i]) (i + 1) (mark ds x (i + 1) m) else setBit m x

/-- `failOnce` with arrays of its own, for one of two words that differ by the colors 2 and 3 -/
def markOnce (R N : Nat) (mat : Array (Array (Array (Nat × Nat)))) (bad : ByteArray) (masks : Array Nat) : ByteArray := Id.run do
  let pw : Array Nat := (Array.range R).map fun i => if i + 1 == R then 0 else 3 ^ i
  let mut mk := noBits N
  for q in masks do
    let ps := (Array.range R).filter fun i => !q.testBit i
    let k := ps.size
    if k % 2 == 1 then continue
    let ones := (R - k) % 2
    let sgs := (Array.range (2 ^ (k / 2))).filter fun sg => ((List.range (k / 2)).filter (sg.testBit ·)).length % 2 == ones
    for M in mat[k / 2]! do
      let uv := M.map fun (a, b) => (pw[ps[a]!]!, pw[ps[b]!]!)
      for sg in sgs do
        let mut x : Nat := 0
        let mut ds : Array UInt32 := #[]
        for h : i in [0:uv.size] do
          let (u, v) := uv[i]
          if sg.testBit i then x := x + u + 2 * v; ds := ds.push (u.toUInt32 - v.toUInt32)
          else x := x + u + v; ds := ds.push (u + v).toUInt32
        -- to change every chain is to swap the colors 2 and 3
        ds := ds.pop
        if allBad bad ds x.toUInt32 0 then mk := mark ds x.toUInt32 0 mk
  return mk

/-- The words that extend, as numbers, one after the other. -/
partial def goodInto (G : NFA Unit) (R : Nat) (f : ByteArray → Nat → ByteArray) (S : Array Nat) (c i x pw : Nat) (out : ByteArray) : ByteArray := Id.run do
  if i == R then return if S.any (G.acc[·]!) then f out x else out
  let mut out := out
  for d in [0:4] do
    if d != c then
      let T := sortN (S.foldl (fun a q => ((G.tr[q]!)[d]!).foldl (fun a t => if a.contains t then a else a.push t) a) #[])
      unless T.isEmpty do out := goodInto G R f T d (i + 1) (x + ((c ^^^ d) - 1) * pw) (3 * pw) out
  return out

/-- The greatest rank of the words of a class; when the ring is too small for all its colors, of the words that are there. -/
def rankOf (H : Hint) (h : Nat) (k : Key) : Nat := Id.run do
  let nx := h + 1
  let c0 := k.2[h]!
  let ys := (List.range 4).filter fun c => k.1[c]! > 0
  let mut loops : Array (List Nat) := #[[]]
  for _ in [0:H.m] do loops := loops.flatMap fun l => (ys.map fun y => l ++ [y, c0]).toArray
  let most := loops.foldl (fun m l => max m (ys.filter (l.contains ·)).length) 0
  return (loops.filter fun l => (ys.filter (l.contains ·)).length == most).foldl (fun m l => max m (H.word (k.2.take nx ++ l ++ k.2.drop nx).toArray)) 0

/-- **Which classes can be repaired, at one ring size.** A class gets a rank when one split works for all its words, landing in words that extend
or in words of classes with a rank. -/
def ranksC (F : Search.Frame) (G : NFA Unit) (R : Nat) (goals : Array Key) (log : String → IO Unit) (NW : Nat := workers) : IO Hint := do
  let t0 ← IO.monoMsNow
  let m := (R - 1 - F.hd - F.TL) / 2
  let N := 3 ^ (R - 1)
  let pw := (Array.range (R - 1)).map (3 ^ ·)
  let perm := fun (g : Array Nat) (x : Nat) => Id.run do
    let mut x := x; let mut y := 0
    for i in [0:R - 1] do y := y + g[x % 3]! * pw[i]!; x := x / 3
    return y
  let gs := #[#[0, 1, 2], #[0, 2, 1], #[1, 0, 2], #[1, 2, 0], #[2, 0, 1], #[2, 1, 0]]
  let mut rk : ByteArray := N.fold (fun _ _ b => b.push 255) (ByteArray.emptyWithCapacity N)
  let st := sortN (G.start.foldl (fun a q => ((G.tr[q]!)[0]!).foldl (fun a t => if a.contains t then a else a.push t) a) #[])
  rk := goodInto G R (fun b x => gs.foldl (fun b g => b.set! (perm g x) 0) b) st 0 1 0 1 rk
  -- the classes and their words
  let num := fun (w : List Nat) => (w.zip w.tail).foldl (fun (x, p) (a, b) => (x + ((a ^^^ b) - 1) * p, 3 * p)) (0, 1) |>.1
  let words := fun (n : Nat) (c0 : Nat) => n.fold (fun _ _ (l : Array (List Nat)) => l.flatMap fun w => ((List.range 4).filter (· != w.headD c0)).toArray.map (· :: w)) #[[]]
  let pre := ((words F.hd 0).map fun w => 0 :: w.reverse).filter fun w => F.hd == 0 || w[1]! == 1
  let tls := fun (c : Nat) => ((words F.TL c).map (·.reverse)).filter fun w => w.getLast? != some 0
  let mut loops : Array (List Nat) := #[[]]
  for _ in [0:m] do loops := loops.flatMap fun l => #[0, 1, 2, 3].map (· :: l)
  let lps := loops
  let mut cls : Array (Array Nat) := #[]
  for p in pre do
    let h := p.getLast?.getD 0
    let sets := (Array.range 16).filterMap fun b => if b == 0 || b.testBit h then none else
      let ls := lps.filter fun l => l.all (b.testBit ·) && (List.range 4).all fun c => !b.testBit c || l.contains c
      if ls.isEmpty then none else some (ls.map fun l => p ++ l.flatMap (fun y => [y, h]))
    for t in tls h do for s in sets do cls := cls.push (s.map fun w => num (w ++ t))
  cls := cls.filter fun c => c.any fun x => rk.get! x != 0
  log s!"ring {R}: {cls.size} classes, {(← IO.monoMsNow) - t0} ms"
  let mat := (Array.range (R / 2 + 1)).map fun h => ncm 0 (2 * h)
  let masks := Array.range (2 ^ R)
  for rnd in [1:60] do
    let now := rk
    let bad : ByteArray := N.fold (fun i _ b => if now.get! i == 255 then setBit b i.toUInt32 else b) (noBits N)
    let fs ← parMap NW ((Array.range NW).map fun i => masks.filter fun q => (q * 2654435761 % 4294967296 / 65536) % NW == i) fun ms => markOnce R N mat bad ms
    let op := cls
    let up ← parMap NW ((Array.range 64).map fun i => op.extract (i * op.size / 64) ((i + 1) * op.size / 64)) fun cs => cs.map fun c =>
      #[#[0, 1, 2], #[1, 0, 2], #[2, 1, 0]].any fun g => c.all fun x => now.get! x == 0 || (let y := perm g x; let z := perm #[0, 2, 1] y; fs.all fun f => !bit f y.toUInt32 && !bit f z.toUInt32)
    let up := up.flatten
    let mut left := #[]
    for (c, w) in op.zip up do
      if !w then left := left.push c; continue
      for x in c do
        if rk.get! x != 0 then
          for g in gs do rk := rk.set! (perm g x) rnd.toUInt8
    log s!"  round {rnd}: {op.size - left.size} classes, {left.size} open, {(← IO.monoMsNow) - t0} ms"
    if left.size == op.size then break
    let H : Hint := ⟨R, m, rk⟩
    if goals.all fun k => rankOf H F.hd k != 255 then break
    cls := left
  return ⟨R, m, rk⟩

/-- `bigPlan` with these ranks -/
def rankedPlan (F : Frame) (size : Nat) (log : String → IO Unit) : IO Plan := do
  let A := F.ext
  let G := forget A
  let all := F.goals
  let ins ← parMap workers all (inside F.form G)
  let goals := (all.zip ins).filterMap fun (k, b) => if b then none else some k
  log s!"{all.size} classes of ring words, {goals.size} not among the words that extend"
  let R := (List.range (size + 1)).foldl (fun a k => if k ≥ F.l + 4 && (k - F.l - 4) % 2 == F.s % 2 then k else a) 0
  let H ← ranksC F G R goals log
  log s!"goals by rank {(List.range 60).map fun i => (goals.filter fun k => rankOf H F.hd k == i).size}, never {(goals.filter fun k => rankOf H F.hd k == 255).size}"
  let lost := goals.filter fun k => rankOf H F.hd k == 255
  if !lost.isEmpty then throw (IO.userError s!"{lost.size} classes of words never win: the contraction is not enough")
  let mut W := cutJoints (← searchDown F.form F.TL (traceNfa G).tn goals (rankOf H F.hd) log)
  let mut K := kbuild (cls F.form) (W.map (·.w))
  repeat
    let used := (K.lab.filterMap fun l => if l ≥ 0 then some l.toNat else none).foldl (·.insert ·) ({} : Std.HashSet Nat)
    if used.size == W.size then break
    let W0 := W
    W := (Array.range W.size).filterMap fun i => if used.contains i then some W0[i]! else none
    K := kbuild (cls F.form) (W.map (·.w))
  return ⟨F, G, A.names, F.words, W, K⟩

end Search
