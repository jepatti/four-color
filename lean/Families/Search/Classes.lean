module

public import Search.Step

public section

/-!
# Classes of ring words
-/

namespace Search

/-- a class of ring words: which colors its loop uses (0 or 1 for each color), and its exact letters, hub color and tail -/
abbrev Key := List Nat × List Nat

def PM : Array (Array Nat) := #[#[0,1,2,3], #[0,1,3,2], #[0,2,1,3], #[0,2,3,1], #[0,3,1,2], #[0,3,2,1]]
structure Win where
  key : String
  keys : Array Key
  level : Nat
  split : Nat
  cap : Nat := 1
deriving Inhabited

/-! ### The minimal deterministic automaton of all class words; its output is the class (the lowest level wins) -/
structure KA where
  n : Nat
  tr : Array (Array Int)
  lab : Array Int

def kbuild (cls : Array Win → Bool → NFA Unit) (W : Array Win) : KA := Id.run do
  let comps := W.map fun w => cls #[w] true
  let V := union comps
  let lab := fun (q : Nat) => let (k, i) := V.names[q]!; if comps[k]!.acc[i]! then some k else none
  let key := fun (S : Array Nat) => S.qsort (· < ·)
  let s0 := key (V.start.foldl (fun a x => if a.contains x then a else a.push x) #[])
  let mut ids : Std.HashMap (Array Nat) Nat := ({} : Std.HashMap (Array Nat) Nat).insert s0 0
  let mut order := #[s0]; let mut tr : Array (Array Int) := #[]; let mut i := 0
  while i < order.size do
    let S := order[i]!; let mut row := #[]
    for c in [0:4] do
      let mut T : Array Nat := #[]
      for s in S do for j in (V.tr[s]!)[c]! do unless T.contains j do T := T.push j
      if T.isEmpty then row := row.push (-1) else
        let T2 := key T
        match ids[T2]? with
        | some k => row := row.push (k : Int)
        | none => ids := ids.insert T2 order.size; row := row.push (order.size : Int); order := order.push T2
    tr := tr.push row; i := i + 1
  let n := order.size
  let out : Array Int := order.map fun S =>
    let ks := S.filterMap lab
    if ks.isEmpty then -1 else
      (ks.foldl (fun b k => if W[k]!.level < W[b]!.level || (W[k]!.level == W[b]!.level && k < b) then k else b) ks[0]! : Nat)
  let mut c0 : Std.HashMap Int Nat := {}
  let mut cls : Array Nat := #[]
  for o in out do
    match c0[o]? with
    | some v => cls := cls.push v
    | none => c0 := c0.insert o c0.size; cls := cls.push (c0.size - 1)
  repeat
    let mut sig : Std.HashMap (List Int) Nat := {}; let mut nw := #[]
    for s in [0:n] do
      let k : List Int := (cls[s]! : Int) :: (tr[s]!).toList.map fun (t : Int) => if t ≥ 0 then (cls[t.toNat]! : Int) else -1
      match sig[k]? with
      | some v => nw := nw.push v
      | none => sig := sig.insert k sig.size; nw := nw.push (sig.size - 1)
    let done := sig.size == (cls.foldl (fun (a : Std.HashSet Nat) x => a.insert x) {}).size
    cls := nw
    if done then break
  let mut rep : Std.HashMap Nat Nat := {}
  for s in [0:n] do unless rep.contains cls[s]! do rep := rep.insert cls[s]! s
  let mut num : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert cls[0]! 0
  let mut q := #[cls[0]!]; let mut j := 0
  while j < q.size do
    let c := q[j]!; j := j + 1
    for t in tr[rep[c]!]! do
      if t ≥ 0 && !num.contains cls[t.toNat]! then num := num.insert cls[t.toNat]! num.size; q := q.push cls[t.toNat]!
  let m := num.size
  let mut ktr : Array (Array Int) := Array.replicate m #[]
  let mut klab : Array Int := Array.replicate m (-1)
  for (c, k) in num.toArray do
    ktr := ktr.set! k ((tr[rep[c]!]!).map fun (t : Int) => if t ≥ 0 then (num[cls[t.toNat]!]! : Int) else -1)
    klab := klab.set! k out[rep[c]!]!
  return ⟨m, ktr, klab⟩

/-- state of the class automaton: phase, names given so far, exact letters, run colors seen, run letters (capped), tail read -/
structure CSt where
  ph : Nat             -- 0 exact letters, 1 at a merged corner, 2 at a run letter, 3 tail, 4 accepted
  mp : List Nat
  ex : List Nat
  sg : List Nat
  n : Nat
  tl : List Nat
deriving BEq, Hashable, Inhabited

/-- Class words `x₁ y₁ … H (y H)^m T` in names of first appearance.  A key is (run colors of the loop, exact letters ++ [H] ++
tail), with `h` exact letters.  The loop has at least two letters, or one after exact letters. -/
def minL (h : Nat) : Nat := if h == 0 then 2 else 1

/-- The form of the class words: the number `h` of exact letters before the loop, and whether the number of letters in the loop must be
odd (1) or even (2); 0 leaves it free. The letters are counted up to 2, or up to 3 when it matters whether their number is odd. -/
structure Form where
  h : Nat
  par : Nat := 0
deriving Inhabited

namespace Form
def next (s : Form) (n : Nat) : Nat := if n < 2 then n + 1 else if s.par == 0 then 2 else 5 - n
def stop (s : Form) (n : Nat) : Bool := n ≥ minL s.h && (s.par == 0 || n % 2 == s.par % 2)
def counts (s : Form) : List Nat := [1, 2, 3].filter fun n => s.stop n && (n < 3 || s.par != 0)
end Form

def classNfa (F : Form) (keys : Array Key) (canonical : Bool := true) : NFA CSt := Id.run do
  let nx := F.h + 1
  let mut pre : Std.HashSet (List Nat) := {}
  let mut sigs : Std.HashSet (List Nat × List Nat) := {}
  let mut keyS : Std.HashSet Key := {}
  let TL := (keys.getD 0 ([], [])).2.length - nx
  for (sg, t) in keys do
    keyS := keyS.insert (sg, t)
    sigs := sigs.insert (sg, t.take nx)
    for i in [0:t.length + 1] do pre := pre.insert (t.take i)
  let pre' := pre; let sigs' := sigs; let keys' := keyS
  let step := fun (s : CSt) (c : Nat) => Id.run do
    let (x, mp) := match s.mp.idxOf? c with
      | some x => (x, s.mp)
      | none => (s.mp.length, s.mp ++ [c])
    if s.mp.idxOf? c == none && canonical && c != x then return #[]
    let H := s.ex.getLastD 0
    match s.ph with
    | 0 =>
      let ex := s.ex ++ [x]
      if !pre'.contains ex then return #[]
      return #[⟨if ex.length == nx then 1 else 0, mp, ex, [0, 0, 0, 0], 0, []⟩]
    | 1 =>
      if x == H then return #[]
      let mut out := #[⟨2, mp, s.ex, s.sg.set x 1, F.next s.n, []⟩]
      if F.stop s.n && sigs'.contains (s.sg, s.ex) && pre'.contains (s.ex ++ [x]) then out := out.push ⟨3, mp, s.ex, s.sg, 0, [x]⟩
      return out
    | 2 => return if x == H then #[⟨1, mp, s.ex, s.sg, s.n, []⟩] else #[]
    | 3 =>
      let t := s.tl ++ [x]
      if !pre'.contains (s.ex ++ t) then return #[]
      if t.length == TL then return if keys'.contains (s.sg, s.ex ++ t) then #[⟨4, [], [], [], 0, []⟩] else #[]
      return #[⟨3, mp, s.ex, s.sg, 0, t⟩]
    | _ => return #[]
  return NFA.build #[⟨0, [], [], [], 0, []⟩] step (·.ph == 4)

def kname (k : Key) : String :=
  String.join (k.1.map toString) ++ "|" ++ String.ofList (k.2.map fun x => "abcd".toList[x]!)

def perms3 (xs : List Nat) : List (List Nat) := match xs with
  | [a, b] => [[a, b], [b, a]]
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | _ => [xs]

/-- the names of first appearance for actual colors: exact letters `ex` (the last one is `H`), run colors `ys`, tail `t`; one
key for every order in which the new run colors can appear; with the new name of color `e`, less 1 (= its split) -/
def canon (ex ys t : List Nat) (e : Nat) : List (Key × Nat) :=
  let hd := ex.eraseDups
  (perms3 (ys.filter (!hd.contains ·))).map fun p =>
    let mp := t.foldl (fun mp c => if mp.contains c then mp else mp ++ [c]) (hd ++ p)
    let mp := mp ++ (List.range 4).filter (!mp.contains ·)
    let nm := fun c => (mp.idxOf? c).getD 9
    -- names act linearly only when color 0 is named 0, which holds as the first letter is 0
    (((List.range 4).map fun x => if ys.any (nm · == x) then 1 else 0, (ex ++ t).map nm), nm e - 1)

/-- the classes a step on `k` with split `sp` can land in, each with the split that leads back -/
def cands (h : Nat) (k : Key) (sp : Nat) : Array (Key × Nat) := Id.run do
  let e := sp + 1
  let nx := h + 1
  let co := fun c => min c (c ^^^ e)
  let L := k.2.length
  let Y := (List.range 4).filter (k.1[·]! > 0)
  let coY := fun (ys : List Nat) => (List.range 4).map fun c => ys.any (co · == c)
  let mut ts : Array (List Nat) := #[[]]
  for i in [0:L] do
    let c := k.2[i]!
    ts := ts.flatMap fun t => ((if i == 0 then [0] else [c, c ^^^ e]).filter fun x => t.getLast? != some x
      && (i + 1 != L || x != 0)).toArray.map (t ++ [·])
  let mut out : Std.HashSet (Key × Nat) := {}
  for m in [1:16] do
    let ys := (List.range 4).filter fun c => m.testBit c
    if coY ys != coY Y then continue
    for t in ts do
      if ys.contains t[nx - 1]! then continue
      for q in canon (t.take nx) ys (t.drop nx) e do out := out.insert q
  return out.toArray

def clsN (F : Form) (ks : Array Key) : NFA Nat := minimise (forget (classNfa F ks true))

/-- is every word of class `k` a word of `G`? -/
def inside (F : Form) (G : NFA Unit) (k : Key) : Bool := Id.run do
  let C := classNfa F #[k] true
  let mut seen : Std.HashSet (Nat × Array Nat) := {}
  let mut todo := C.start.map fun x => (x, sortN G.start)
  while !todo.isEmpty do
    let (x, S) := todo.back!
    todo := todo.pop
    if seen.contains (x, S) then continue
    seen := seen.insert (x, S)
    if C.acc[x]! && !S.any (G.acc[·]!) then return false
    for c in [0:4] do
      let nx := (C.tr[x]!)[c]!
      if nx.isEmpty then continue
      let S2 := sortN ((S.flatMap fun g => (G.tr[g]!)[c]!).foldl (fun a x => if a.contains x then a else a.push x) #[])
      for y in nx do todo := todo.push (y, S2)
  return true

/-! ### Skip patterns
Rename colors so that the skipped letter is 1.  Then all that a step on a class can reach is fixed by its skip pattern:
does the run use letter 1, does it use another letter, and at which places of the tail (and its two ends) sits a 1. -/

/-- `(loop letter with step 1?) + 2 (another loop letter?) + 4 (bits of the steps at the exact letters, tail, end)` -/
def pattern (h : Nat) (k : Key) (sp : Nat) : Nat := Id.run do
  let e := sp + 1
  let H := k.2[h]!
  let mut r := (if k.1[H ^^^ e]! > 0 then 1 else 0) + (if (List.range 4).any fun c => c != H && c != H ^^^ e && k.1[c]! > 0 then 2 else 0)
  let mut last := 0
  let mut b := 4
  for c in k.2.drop 1 ++ [0] do
    if last ^^^ c == e then r := r + b
    last := c; b := 2 * b
  return r

def edgesTN (t : TN) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  for i in [0:t.n] do for e in [1:4] do for j in t.tr[i]![e]! do out := out.push (i, e, j)
  return out

/-- the states on a path from start to end only -/
def trimTN (t : TN) : TN := Id.run do
  let mut m := ByteArray.mk (Array.replicate t.n 0)
  let mut st := #[t.fin]
  m := m.set! t.fin 1
  while !st.isEmpty do
    let x := st.back!; st := st.pop
    for (_, p) in t.rev[x]! do if m[p]! == 0 then m := m.set! p 1; st := st.push p
  for x in t.start do if m[x]! == 1 then m := m.set! x 2; st := st.push x
  while !st.isEmpty do
    let x := st.back!; st := st.pop
    for e in [1:4] do for y in t.tr[x]![e]! do if m[y]! == 1 then m := m.set! y 2; st := st.push y
  let ids := (Array.range t.n).filter fun i => m[i]! == 2 || i == t.fin
  let mut nm : Array Nat := Array.replicate t.n ids.size
  for (o, i) in ids.zipIdx do nm := nm.set! o i
  let ok := fun i => nm[i]! < ids.size
  return mkTN ids.size nm[t.fin]! ((t.start.filter ok).map (nm[·]!))
    ((edgesTN t).filterMap fun (a, e, b) => if ok a && ok b then some (nm[a]!, e, nm[b]!) else none)

def dedupN (xs : Array Nat) : Array Nat := (sortN xs).foldl (fun a x => if a.back? == some x then a else a.push x) #[]

/-- merge states with the same futures (or, `back`, the same pasts) -/
def quotTN (t : TN) (back : Bool) : TN := Id.run do
  let S : Std.HashSet Nat := t.start.foldl (·.insert ·) {}
  let mut cls := (Array.range t.n).map fun i => if i == t.fin then 2 else if back && S.contains i then 1 else 0
  let mut k := 0
  repeat
    let mut sig : Std.HashMap (Array Nat) Nat := {}
    let mut nc := Array.mkEmpty t.n
    for i in [0:t.n] do
      let mut xs := #[]
      if back then for (e, p) in t.rev[i]! do xs := xs.push (4 * cls[p]! + e)
      else for e in [1:4] do for q in t.tr[i]![e]! do xs := xs.push (4 * cls[q]! + e)
      let key := (dedupN xs).push cls[i]!
      match sig[key]? with
      | some c => nc := nc.push c
      | none => nc := nc.push sig.size; sig := sig.insert key sig.size
    cls := nc
    if sig.size == k then break
    k := sig.size
  let c := cls
  let es := dedupN ((edgesTN t).map fun (a, e, b) => (c[a]! * k + c[b]!) * 4 + e)
  return mkTN k c[t.fin]! (dedupN (t.start.map (c[·]!))) (es.map fun x => (x / 4 / k, x % 4, x / 4 % k))

def reduceTN (t : TN) : TN := Id.run do
  let mut t := trimTN t
  repeat
    let u := quotTN (quotTN t false) true
    if u.n == t.n then return u
    t := u
  return t

/-- the part of `G` that agrees with the skip pattern `p` (skip letter 1); `h` exact pairs, tail length `TL` -/
def patPart (F : Form) (TL : Nat) (G : TN) (p : Nat) : TN := Id.run do
  let h := F.h
  -- pattern states: `i` after `i` steps of the exact part (`i ≤ 2h`); 40 + 3 j + (0 at H, 1 after a loop step 1, 2 after another
  -- one) with `j` loop letters done; 20 + i after `i ≥ 1` tail steps
  let last := 20 + TL + 1
  let H0 := 40
  let nx := fun (q : Nat) (skip : Bool) => Id.run do
    let bit := fun i => (p / 4).testBit i == skip
    if q < 20 && q < h then return if bit q then #[if q + 1 == h then H0 else q + 1] else #[]
    if q ≥ 20 && q < H0 then return if bit (h + q - 20) then #[q + 1] else #[]
    let j := (q - H0) / 3
    match (q - H0) % 3 with
    | 0 =>
      let mut out := if skip then (if p % 2 == 1 then #[q + 1] else #[]) else (if p / 2 % 2 == 1 then #[q + 2] else #[])
      if F.stop j && bit h then out := out.push 21
      return out
    | 1 => return if skip then #[H0 + 3 * F.next j] else #[]
    | _ => return if skip then #[] else #[H0 + 3 * F.next j]
  let W := 64
  let q0 := if h == 0 then H0 else 0
  let fin := G.fin * W + last
  let mut ids : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert fin 0
  let mut nm := #[fin]
  let mut start := #[]
  for s in G.start do ids := ids.insert (s * W + q0) nm.size; start := start.push nm.size; nm := nm.push (s * W + q0)
  let mut es := #[]
  let mut i := 0
  while i < nm.size do
    let x := nm[i]!
    for e in [1:4] do for g in G.tr[x / W]![e]! do for q in nx (x % W) (e == 1) do
      if (g == G.fin) != (q == last) then continue
      let y := g * W + q
      let j ← match ids[y]? with
        | some j => pure j
        | none => do ids := ids.insert y nm.size; nm := nm.push y; pure (nm.size - 1)
      es := es.push (i, e, j)
    i := i + 1
  return reduceTN (mkTN nm.size 0 start es)

/-- the traces of the classes `ks`, each with its split, under the two renamings that send the skipped letter
to 1 (`canon`: one of them); the run colors of a class first appear in the order 1, 2, 3 (before renaming) -/
def classTN (F : Form) (ks : Array (Key × Nat)) (canon : Bool := false) : TN := Id.run do
  let nx := F.h + 1
  let mut ids : Std.HashMap (Array Nat) Nat := {}
  let mut nm : Array (Array Nat) := #[#[9]]
  let mut es : Array (Nat × Nat × Nat) := #[]
  let mut start := #[]
  for (k, sp) in ks do
    let e := sp + 1
    let o := [1, 2, 3].filter (· != e)
    let mut pms := #[#[0, 0, 0, 0].set! e 1 |>.set! o[0]! 2 |>.set! o[1]! 3]
    if !canon then pms := pms.push (#[0, 0, 0, 0].set! e 1 |>.set! o[0]! 3 |>.set! o[1]! 2)
    for pm in pms do
      let ys := (List.range 4).filter fun c => k.1[c]! > 0
      let Y := ys.foldl (fun a c => a + 2 ^ pm[c]!) 0
      let ex := k.2.take nx
      let H := ex.getLastD 0
      -- the exact letters: a trie, over (run colors, renaming)
      let base : Array Nat := #[Y, pm[1]!, pm[2]!]
      let mut name := base.push 8
      let mut last := 0
      let mut cur := 0
      match ids[name]? with
      | some j => cur := j
      | none => ids := ids.insert name nm.size; cur := nm.size; start := start.push cur; nm := nm.push name
      for c in (ex.drop 1).map (pm[·]!) do
        name := name.push c
        match ids[name]? with
        | some j => cur := j
        | none => ids := ids.insert name nm.size; es := es.push (cur, last ^^^ c, nm.size); cur := nm.size; nm := nm.push name
        last := c
      -- loop states: `name`, 10, seen colors, letters (counted by `F.next`), present color
      let H' := pm[H]!
      let nb := name.size
      let r0 := name ++ #[10, 0, 0, H']
      if !ids.contains r0 then
        ids := ids.insert r0 cur
        let mut todo := #[r0]
        while !todo.isEmpty do
          let x := todo.back!; todo := todo.pop
          let i := ids[x]!
          let seen := x[nb + 1]!
          let mut nxs := #[]
          if x[nb + 3]! != H' then nxs := #[(x[nb + 3]! ^^^ H', x.set! (nb + 3) H')]
          else for c in ys do
            let c' := pm[c]!
            -- colors not in the exact letters first appear in the order 1, 2, 3
            if (List.range c).any fun d => !ex.contains d && seen / 2 ^ pm[d]! % 2 == 0 then
              if !ex.contains c && seen / 2 ^ c' % 2 == 0 then continue
            nxs := nxs.push (H' ^^^ c', ((x.set! (nb + 1) (seen ||| 2 ^ c')).set! (nb + 2) (F.next x[nb + 2]!)).set! (nb + 3) c')
          for (l, y) in nxs do
            match ids[y]? with
            | some j => es := es.push (i, l, j)
            | none => ids := ids.insert y nm.size; es := es.push (i, l, nm.size); nm := nm.push y; todo := todo.push y
      -- the tail: a trie from the loop states with all run colors and enough letters
      name := name.push 7
      last := H'
      let mut curs := F.counts.filterMap fun n => ids[(name.set! nb 10) ++ #[Y, n, H']]?
      for c in (k.2.drop nx).map (pm[·]!) do
        name := name.push c
        match ids[name]? with
        | some j => curs := [j]
        | none =>
          ids := ids.insert name nm.size
          for a in curs do es := es.push (a, last ^^^ c, nm.size)
          curs := [nm.size]; nm := nm.push name
        last := c
      for a in curs do es := es.push (a, last, 0)
  let n := nm.size
  let es2 := dedupN (es.map fun (a, e, b) => (a * n + b) * 4 + e)
  return reduceTN (mkTN n 0 start (es2.map fun x => (x / 4 / n, x % 4, x / 4 % n)))

def unionTN (a b : TN) : TN :=
  let f := fun x => if x == b.fin then a.fin else a.n + x
  mkTN (a.n + b.n) a.fin (a.start ++ b.start.map f) (edgesTN a ++ (edgesTN b).map fun (x, e, y) => (f x, e, f y))

/-- the source words of a class, skipped letter renamed to 1 -/
def srcP (F : Form) (k : Key) (sp : Nat) : TN := classTN F #[(k, sp)] true

def winP (W T : TN) : Bool := T.start.size > 0 && (solve 1 W T (early := true)).isSome

end Search
