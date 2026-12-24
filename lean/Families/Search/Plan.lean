module

public import Search.Frame

public section

/-!
# The search for the classes of one half of a family
-/

namespace Search

/-! ### Ranks at one fixed size
The Kempe closure at one short member gives every class a rank there.  It is only a hint that keeps the search small: an
open class first asks for landing classes of lower rank. -/

structure Hint where
  R : Nat                  -- ring size of the member
  m : Nat                  -- pairs `y H` in its frame word after the exact letters
  rank : ByteArray

/-- the noncrossing perfect matchings of `a, a + 1, .., a + k - 1` -/
partial def ncm (a k : Nat) : Array (Array (Nat × Nat)) := Id.run do
  if k == 0 then return #[#[]]
  let mut out := #[]
  for i in [0:k / 2] do
    let j := 2 * i + 1
    let A := ncm (a + 1) (j - 1)
    let B := ncm (a + j + 1) (k - j - 1)
    for x in A do for y in B do out := out.push (#[(a, a + j)] ++ x ++ y)
  return out

/-- are all words `x`, `x + d₁`, `x + d₂`, .. of a chain pattern without a rank? -/
partial def allOpen (bad : ByteArray) (x : Nat) (ds : Array Int) (i : Nat) : Bool :=
  if i == ds.size then bad.get! x == 1 else allOpen bad x ds (i + 1) && allOpen bad ((x : Int) + ds[i]!).toNat ds (i + 1)

partial def markAll (m : ByteArray) (x : Nat) (ds : Array Int) (i : Nat) : ByteArray :=
  if i == ds.size then m.set! x 1 else markAll (markAll m x ds (i + 1)) ((x : Int) + ds[i]!).toNat ds (i + 1)

/-- One round at ring size `R`, for the places where letter 1 sits given by `masks`: mark the words for which some pattern of
two-colored chains leads only to words without a rank.  Words are numbers in base 3, the last letter is implied. -/
def failOnce (R : Nat) (mat : Array (Array (Array (Nat × Nat)))) (bad : ByteArray) (masks : Array Nat) : ByteArray := Id.run do
  let pw : Array Nat := (Array.range R).map fun i => if i + 1 == R then 0 else 3 ^ i
  let mut mk := ByteArray.mk (Array.replicate bad.size 0)
  for q in masks do
    let ps := (Array.range R).filter fun i => !q.testBit i
    let k := ps.size
    if k % 2 == 1 then continue
    let ones := (R - k) % 2
    for M in mat[k / 2]! do
      for sg in [0:2 ^ (k / 2)] do
        -- the letters add up to 0: as many unequal pairs as letters 1, mod 2
        if ((List.range (k / 2)).filter (sg.testBit ·)).length % 2 != ones then continue
        let mut x : Nat := 0
        let mut ds : Array Int := #[]
        for ((a, b), i) in M.zipIdx do
          let u : Nat := pw[ps[a]!]!; let v : Nat := pw[ps[b]!]!
          if sg.testBit i then x := x + u + 2 * v; ds := ds.push (Int.ofNat u - Int.ofNat v)
          else x := x + u + v; ds := ds.push (Int.ofNat (u + v))
        if allOpen bad x ds 0 then mk := markAll mk x ds 0
  return mk

/-- the rank of every word at ring size `R`, from the extension words: 0 = extends, 255 = never -/
def ranksAt (R : Nat) (good : Array Nat) (NW : Nat := workers) : IO ByteArray := do
  let m := R - 1
  let N := 3 ^ m
  let pw := (Array.range m).map (3 ^ ·)
  let perm := fun (g : Array Nat) (x : Nat) => Id.run do
    let mut x := x; let mut y := 0
    for i in [0:m] do y := y + g[x % 3]! * pw[i]!; x := x / 3
    return y
  let mut rk := ByteArray.mk (Array.replicate N 255)
  for x in good do
    for g in #[#[0, 1, 2], #[0, 2, 1], #[1, 0, 2], #[1, 2, 0], #[2, 0, 1], #[2, 1, 0]] do rk := rk.set! (perm g x) 0
  let mat := (Array.range (R / 2 + 1)).map fun h => ncm 0 (2 * h)
  let masks := Array.range (2 ^ R)
  for rnd in [1:60] do
    let bad := ByteArray.mk (rk.data.map fun r => if r == 255 then 1 else 0)
    let parts := (Array.range (4 * NW)).map fun i => masks.filter fun q => (q * 7919) % (4 * NW) == i
    let fs ← parMap NW parts fun ms => failOnce R mat bad ms
    let mut f := fs[0]!
    f := ByteArray.mk ((Array.range N).map fun i => if fs.any (·.get! i == 1) then 1 else 0)
    let ff := f; let r0 := rk
    -- a word gets a rank as soon as one letter, sent to 1, is not marked
    let up ← parMap NW ((Array.range 64).map fun i => (i * N / 64, (i + 1) * N / 64)) fun (a, b) => Id.run do
      let mut out := #[]
      for x in [a:b] do
        if r0.get! x == 255 then
          -- improper words (last letter 0) stay out
          let mut y := x; let mut s := 0
          for _ in [0:m] do s := s ^^^ (y % 3 + 1); y := y / 3
          if s != 0 && #[#[0, 1, 2], #[1, 0, 2], #[2, 1, 0]].any fun g => ff.get! (perm g x) == 0 then out := out.push x
      return out
    let mut n := 0
    for u in up do for x in u do rk := rk.set! x rnd.toUInt8; n := n + 1
    if n == 0 then break
  return rk

/-- rank of a frame word -/
def Hint.word (H : Hint) (w : Array Nat) : Nat := Id.run do
  let mut ix := 0
  let mut pw := 1
  for i in [0:H.R - 1] do
    ix := ix + ((w[i]! ^^^ w[i + 1]!) - 1) * pw
    pw := pw * 3
  return H.rank[ix]!.toNat

/-- greatest rank of the words of a class (of the parts of it that are short enough); 0: none -/
def Hint.cls (H : Hint) (h : Nat) (k : Key) : Nat := Id.run do
  let nx := h + 1
  let c0 := k.2[h]!
  let ys := (List.range 4).filter fun c => k.1[c]! > 0
  let mut loops : Array (List Nat) := #[[]]
  for _ in [0:H.m] do loops := loops.flatMap fun l => (ys.map fun y => l ++ [y, c0]).toArray
  let rk := fun (l : List Nat) => H.word (k.2.take nx ++ l ++ k.2.drop nx).toArray
  -- a word of the class uses every run color; when the ring is too small for that, take the best case instead
  let full := loops.filter fun l => ys.all fun y => l.contains y
  if full.isEmpty then return loops.foldl (fun m l => min m (rk l)) 254
  return full.foldl (fun m l => max m (rk l)) 0

/-- the search: which classes win, in which round and with which split -/
structure Srch where
  won : Std.HashMap Key (Nat × Nat)
  base : Std.HashMap Nat TN               -- pattern ↦ the extension words that agree with it
  byPat : Std.HashMap Nat (Array (Key × Nat))   -- pattern ↦ the won classes with a split of that pattern

def tgtP (F : Form) (base : TN) (ks : Array (Key × Nat)) : TN :=
  if ks.isEmpty then base else reduceTN (unionTN base (classTN F ks))

/-- Rounds driven by demand: the goals first; a class enters the search only when an open class could land in it. -/
def search (F : Form) (TL : Nat) (G : TN) (goals : Array Key) (rank : Key → Nat) (log : String → IO Unit) (NW : Nat := workers) : IO Srch := do
  let mut won : Std.HashMap Key (Nat × Nat) := {}
  let mut seen : Std.HashSet Key := goals.foldl (·.insert ·) {}
  let mut op := goals                     -- in the search, not won yet
  let mut base : Std.HashMap Nat TN := {}
  let mut byPat : Std.HashMap Nat (Array (Key × Nat)) := {}
  let mut fresh : Std.HashSet Nat := {}   -- patterns with a new win in the last round
  let mut isNew : Std.HashSet Key := seen -- classes not tried yet
  let mut asked : Std.HashMap Nat Nat := {}   -- pattern ↦ the classes below this rank are all in the search
  let mut rks : Std.HashMap Key Nat := {}
  let mut slack := 0                      -- raised when the hint keeps out too much
  let mut hot : Std.HashSet Key := {}     -- the classes that use the slack: the open goals and what they lead to
  for rnd in [0:90] do
    let t0 ← IO.monoMsNow
    let fr := fresh; let nw := isNew
    let jobs := op.filterMap fun k =>
      let ps := [0, 1, 2].filterMap fun sp => let p := pattern F.h k sp; if nw.contains k || fr.contains p then some (sp, p) else none
      if ps.isEmpty then none else some (k, ps)
    let ps := (jobs.foldl (fun (a : Std.HashSet Nat) j => j.2.foldl (fun a x => a.insert x.2) a) {}).toArray
    let bs := base
    let nb ← parMap NW (ps.filter (!bs.contains ·)) fun p => (p, patPart F TL G p)
    for (p, b) in nb do base := base.insert p b
    let bs := base; let bp := byPat
    let tg ← parMap NW ps fun p => (p, tgtP F (bs.getD p default) (bp.getD p #[]))
    let tm : Std.HashMap Nat TN := tg.foldl (fun m (p, t) => m.insert p t) {}
    let t1 ← IO.monoMsNow
    let res ← parMap NW jobs fun (k, ps) => (ps.find? fun (sp, p) => winP (srcP F k sp) (tm.getD p default)).map (·.1)
    fresh := {}
    let mut n := 0
    for ((k, _), r) in jobs.zip res do if let some sp := r then
      won := won.insert k (rnd, sp); n := n + 1
      for s in [0, 1, 2] do
        let p := pattern F.h k s
        byPat := byPat.insert p ((byPat.getD p #[]).push (k, s)); fresh := fresh.insert p
    let wn := won
    let left := (goals.filter (!wn.contains ·)).size
    op := op.filter (!wn.contains ·)
    log s!"round {rnd}: {seen.size} classes in the search, tried {jobs.size}, won {n}, open {op.size}, open goals {left}, {ps.size} targets ({t1 - t0} ms), steps {(← IO.monoMsNow) - t1} ms"
    if left == 0 then return ⟨won, base, byPat⟩
    -- the open classes ask for the classes of lower rank that they could land in
    let mut new := #[]
    repeat
      let mut want : Std.HashMap Nat (Key × Nat × Nat) := {}
      for k in op do
        let r := (match rks[k]? with | some r => r | none => rank k) + (if hot.contains k then slack else 0)
        for sp in [0, 1, 2] do
          let p := pattern F.h k sp
          if r > asked.getD p 0 && r > (want.getD p (k, 0, 0)).2.2 then want := want.insert p (k, sp, r)
      let ws := want.toArray
      for b in [0:(ws.size + 31) / 32] do
        let part := ws.extract (32 * b) (32 * b + 32)
        let rk0 := rks
        let cs : Array (Array (Key × Nat)) ← parMap NW part fun ((_, k, sp, _) : Nat × Key × Nat × Nat) =>
          (cands F.h k sp).map fun ((q, _) : Key × Nat) => (q, match rk0[q]? with | some u => u | none => rank q)
        for ((p, _, _, r), c) in part.zip cs do
          asked := asked.insert p r
          for (q, u) in c do
            if !rks.contains q then rks := rks.insert q u
            if u < r && !seen.contains q then seen := seen.insert q; new := new.push q
      if slack > 0 then hot := new.foldl (·.insert ·) hot
      if !new.isEmpty || n > 0 then break
      -- stuck: the open classes that the hot ones could land in get the slack too; when there are none, more slack
      let ops : Std.HashSet Key := op.foldl (·.insert ·) {}
      let og := goals.filter (ops.contains ·)
      let hs := (op.filter (hot.contains ·))
      let h0 := hot; let sl := slack; let rk0 := rks
      let gr ← parMap NW hs fun k => Id.run do
        let r := (match rk0[k]? with | some r => r | none => rank k) + sl
        let mut a : Array Key := #[]
        for sp in [0, 1, 2] do for (q, _) in cands F.h k sp do
          if ops.contains q && !h0.contains q && (match rk0[q]? with | some u => u | none => 0) < r then a := a.push q
        return a
      let mut g := 0
      for a in gr do for q in a do if !hot.contains q then hot := hot.insert q; g := g + 1
      if g == 0 then
        slack := slack + 1
        hot := og.foldl (·.insert ·) hot
      log s!"  slack {slack} for {hot.size} classes; open goals {((og.extract 0 6).map kname).toList}"
      if slack > 9 then throw (IO.userError s!"{left} goals never win")
    isNew := new.foldl (·.insert ·) {}
    op := op ++ new
  throw (IO.userError "too many rounds")

/-- drop parts of `cur`, halves first, while the step stays a WIN -/
def shrink {α} (ok : Array α → Bool) (cur : Array α) : Array α := Id.run do
  let mut cur := cur
  let mut sz := (cur.size + 1) / 2
  repeat
    let mut i := 0
    while i < cur.size do
      let rest := cur.extract 0 i ++ cur.extract (i + sz) cur.size
      if ok rest then cur := rest else i := i + sz
    if sz ≤ 1 then break
    sz := (sz + 1) / 2
  return cur

/-- the needed classes, each with its split and the landing classes it keeps -/
def needed (F : Form) (goals : Array Key) (S : Srch) (log : String → IO Unit) (NW : Nat := workers) :
    IO (Array (Key × Nat × Array Key)) := do
  let mut need : Std.HashSet Key := goals.foldl (·.insert ·) {}
  let mut out := #[]
  let rk := fun k => (S.won.getD k (0, 0)).1
  let top := goals.foldl (fun m k => max m (rk k)) 0
  for d in [0:top + 1] do
    let lv := top - d
    let t0 ← IO.monoMsNow
    let ks := (need.toArray.filter fun k => rk k == lv).qsort fun a b => kname a < kname b
    let mut i := 0
    while i < ks.size do
      let nd := need
      let part := ks.extract i (i + 2 * NW)
      let new ← parMap NW part fun k => Id.run do
        let sp := (S.won.getD k (0, 0)).2
        let p := pattern F.h k sp
        let W := srcP F k sp
        let b0 := S.base.getD p default
        if winP W b0 then return #[]
        let low := (S.byPat.getD p #[]).filter fun q => rk q.1 < lv
        let (a, b) := low.partition fun q => nd.contains q.1
        -- classes needed anyway come last, so the new ones are dropped first
        let ok := fun xs => winP W (tgtP F b0 xs)
        let b := if ok a then #[] else shrink (fun b => ok (a ++ b)) b
        return b ++ shrink (fun a => ok (a ++ b)) a
      for (k, xs) in part.zip new do
        let ls := (xs.map (·.1)).foldl (fun a x => if a.contains x then a else a.push x) #[]
        out := out.push (k, (S.won.getD k (0, 0)).2, ls)
        for x in ls do need := need.insert x
      i := i + 2 * NW
    log s!"level {lv}: {ks.size} classes, needed so far {need.size}, {(← IO.monoMsNow) - t0} ms"
  return out

/-- the extension words of ring size `R`, by the number of their color sums (in base 3, the last one left out) -/
def goodAt (G : NFA Unit) (R : Nat) : Array Nat := Id.run do
  let next := fun (S : Array Nat) (d : Nat) => sortN (S.foldl (fun a q => ((G.tr[q]!)[d]!).foldl (fun a t => if a.contains t then a else a.push t) a) #[])
  let mut cur : Array (Array Nat × Nat × Nat) := #[(next G.start 0, 0, 0)]
  let mut pw := 1
  for _ in [0:R - 1] do
    let mut nx := #[]
    for (S, c, x) in cur do for d in [0:4] do
      if d != c then
        let T := next S d
        unless T.isEmpty do nx := nx.push (T, d, x + ((c ^^^ d) - 1) * pw)
    cur := nx
    pw := 3 * pw
  return cur.filterMap fun (S, _, x) => if S.any (G.acc[·]!) then some x else none

def hintAt (F : Frame) (G : NFA Unit) (R : Nat) : IO Hint := return ⟨R, (R - 1 - F.hd - F.TL) / 2, ← ranksAt R (goodAt G R)⟩

/-- a step for all classes of one level and one split, with the lower classes it lands in -/
structure Joint where
  w : Win
  lands : Array Win
deriving Inhabited

/-- all that is needed to write down the proof of one half -/
structure Plan where
  F : Frame
  G : NFA Unit
  labels : Array (List Nat)
  V : NFA Nat
  W : Array Joint
  K : KA

def cls (F : Form) (ws : Array Win) (canonical : Bool) : NFA Unit := forget (classNfa F (ws.flatMap (·.keys)) canonical)

/-- levels again, now from the kept landings alone, and one step for each level and split -/
def joints (xs : Array (Key × Nat × Array Key)) : Array Joint := Id.run do
  let mut lv : Std.HashMap Key Nat := {}
  for (k, _, ls) in xs.reverse do lv := lv.insert k (ls.foldl (fun m q => max m (lv.getD q 0 + 1)) 0)
  let mut g : Std.HashMap (Nat × Nat) (Array Key × Std.HashSet Key) := {}
  for (k, sp, ls) in xs do
    let key := (lv.getD k 0, sp)
    let (ks, s) := g.getD key (#[], {})
    g := g.insert key (ks.push k, ls.foldl (·.insert ·) s)
  let sortK := fun (ks : Array Key) => ks.qsort fun a b => kname a < kname b
  let gs := g.toArray.qsort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)
  return gs.map fun ((lv, sp), ks, s) => ⟨⟨s!"L{lv}s{sp}", sortK ks, lv, sp, 1⟩, if s.isEmpty then #[] else #[⟨s!"T{lv}s{sp}", sortK s.toArray, 0, 0, 1⟩]⟩

/-- **The search for one half.** `size` bounds the ring size of the member that gives the hint. -/
def plan (F : Frame) (size : Nat) (log : String → IO Unit) : IO Plan := do
  let A := F.ext
  let G := forget A
  let all := F.goals
  let ins ← parMap workers all (inside F.form G)
  let goals := (all.zip ins).filterMap fun (k, b) => if b then none else some k
  log s!"{all.size} classes of ring words, {goals.size} not among the words that extend"
  let R := (List.range (size + 1)).foldl (fun a k => if k ≥ F.l + 4 && (k - F.l - 4) % 2 == F.s % 2 then k else a) 0
  let H ← hintAt F G R
  let S ← search F.form F.TL (traceNfa G).tn goals (H.cls F.hd) log
  let mut W := joints (← needed F.form goals S log)
  let mut K := kbuild (cls F.form) (W.map (·.w))
  repeat
    let used := (K.lab.filterMap fun l => if l ≥ 0 then some l.toNat else none).foldl (·.insert ·) ({} : Std.HashSet Nat)
    if used.size == W.size then break
    let W0 := W
    W := (Array.range W.size).filterMap fun i => if used.contains i then some W0[i]! else none
    K := kbuild (cls F.form) (W.map (·.w))
  return ⟨F, G, A.names, F.words, W, K⟩

end Search
