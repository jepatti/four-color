module

public import Search.Classes

public section

/-!
# One half of a family: its automata and the classes of its ring words
-/

namespace Search

/-- everything the search needs to know about one half of a family: the piece, the first contracted run pentagon `s`, the prefixes of
the ring words, how the faces of the piece relate (2 equal, 1 different, 0 free) and which pairs of them share an edge -/
structure Frame where
  a : Nat
  l : Nat
  t : Nat
  s : Nat
  /-- place of the first ring face of the hub's color, apart from the first letter -/
  J : Nat
  /-- number of exact letters that a class keeps before its loop -/
  hd : Nat
  pres : List (List Nat)
  rel : Array (Array Nat)
  pairs : List (Nat × Nat)
deriving Inhabited

namespace Frame
variable (F : Frame)

def form : Form := ⟨F.hd, 0⟩
def TL : Nat := F.l + 3 - F.a
def tailRing : List Nat := (List.range F.TL).map (· + 2)
def fst : Nat := if F.a == 1 then F.l + 4 else F.l + 5
def isL (x : Nat) : Bool := x ≤ F.l + 4

/-! ### The extension automaton -/

/-- the faces that are colored when the piece begins -/
def names0 : List Nat := [F.l + 6, F.l + 9, F.l + 8] ++ (if F.a == 1 then [F.l + 4] else []) ++ [1]

/-- one ring face of the piece: the inner faces colored with it, the pairs to compare, the faces that later steps look at -/
structure Step where
  x : Nat
  new : List Nat
  cons : List (Nat × Nat)
  live : List Nat
deriving Inhabited

/-- read the piece letter by letter, coloring inner faces when a letter first touches them -/
def script : List Step := Id.run do
  let nb := fun x => F.pairs.filterMap fun (a, b) => if a == x then some b else if b == x then some a else none
  let inner := (List.range (F.t + 1)).map (· + (F.l + 10))
  let ring := F.tailRing
  let mut done : List Nat := []
  let mut live := F.names0
  let mut out : Array Step := #[]
  for i in [0:ring.length] do
    let x := ring[i]!
    let d := done
    let new := inner.filter fun y => !d.contains y && (i + 1 == ring.length || (nb x).contains y)
    done := done ++ new
    let cur := x :: new
    let K := live ++ cur
    let cons := F.pairs.filter fun (a, b) => K.contains a && K.contains b && (cur.contains a || cur.contains b)
    let d := done
    let fut := ring.drop (i + 1) ++ inner.filter (!d.contains ·)
    live := K.filter fun y => (nb y).any fut.contains
    out := out.push ⟨x, new, cons, live⟩
  return out.toList

def vecs : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range 4).flatMap fun c => (vecs n).map (c :: ·)

/-- the automaton of the ring words that extend; a state is its label: a phase, then the colors that later letters still see -/
def ext : NFA (List Nat) :=
  let scr := F.script.toArray
  let tab := scr.map fun st => vecs st.new.length
  let step := fun (st : List Nat) (c : Nat) => Id.run do
    match st with
    | [0] =>
      let mut out := #[]
      for h in [0:4] do for f in [0:4] do if h != f && f != c then out := out.push [1, f, h, f, c]
      return out
    | 1 :: f :: h :: r =>
      if c == f then return #[]
      let mut out := #[]
      for g in [0:4] do if g != h && g != f && g != c then out := out.push (1 :: g :: h :: r)
      return out.push (2 :: f :: h :: r ++ [c])
    | ph :: vs =>
      let q := ph - 2
      if ph < 2 || q ≥ scr.size then return #[]
      let t := scr[q]!
      let ns := (if q == 0 then F.names0 else scr[q - 1]!.live) ++ t.x :: t.new
      let mut out := #[]
      for nv in tab[q]! do
        let a := ns.zip (vs ++ c :: nv)
        let v := fun y => (a.lookup y).getD 0
        if t.cons.all fun (x, y) => v x != v y then
          let r := (ph + 1) :: t.live.map v
          unless out.contains r do out := out.push r
      return out
    | _ => return #[]
  let start : Array (List Nat) := if F.a == 1 then #[[0]] else Id.run do
    let mut out := #[]
    for h in [0:4] do for f in [0:4] do if h != f then out := out.push [1, f, h, f]
    return out
  NFA.build start step (fun st => st.headD 0 == scr.size + 2)

/-! ### The words of the contracted member -/

/-- the order in which the piece is colored -/
def ord : List Nat := (F.script.foldl (fun out st => (st.x :: st.new).foldl (fun out x => if out.contains x then out else out.push x) out) #[F.l + 10]).toList

/-- for each face of `ord`: is it a letter, how it relates to the faces that still matter, and which of them matter afterwards -/
def steps : List (Bool × List Nat × List Bool) := Id.run do
  let mut seen := [F.l + 9, F.fst]
  let mut rest := F.ord
  let mut out := #[]
  for x in F.ord do
    rest := rest.drop 1
    let ks := seen.map (F.rel[x]![·]!)
    let rs := rest
    let kp := (x :: seen).map fun y => rs.any fun z => F.rel[z]![y]! != 0
    out := out.push (F.isL x, ks, kp)
    seen := ((x :: seen).zip kp).filterMap fun (y, k) => if k then some y else none
  return out.toList

def fits (ks vs : List Nat) (c : Nat) : Bool := (ks.zip vs).all fun (k, v) => if k == 2 then c == v else k != 1 || c != v

/-- the tails of the words with hub color `H` (the first letter is 0) -/
def tails (H : Nat) : Array (List Nat) := Id.run do
  let mut L : Std.HashSet (List Nat × List Nat) := ({} : Std.HashSet _).insert ([H, 0], [])
  for (rd, ks, kp) in F.steps do
    let mut M : Std.HashSet (List Nat × List Nat) := {}
    for (vs, w) in L do for c in [0:4] do
      if fits ks vs c then M := M.insert (((kp.zip (c :: vs)).filter (·.1)).map (·.2), if rd then w ++ [c] else w)
    L := M
  let out : Std.HashSet (List Nat) := L.fold (fun s x => s.insert x.2) {}
  return out.toArray

def hubs : List Nat := (F.pres.map (·[F.J]!)).eraseDups

/-- the words `prefix (y H)^m tail`, `m ≥ 1`, as a smallest automaton -/
def words : NFA Nat := Id.run do
  let mut pre : Std.HashMap Nat (Std.HashSet (List Nat)) := {}
  for H in F.hubs do
    let mut s : Std.HashSet (List Nat) := {}
    for t in F.tails H do for i in [0:F.TL + 1] do s := s.insert (t.take i)
    pre := pre.insert H s
  let pre' := pre
  let isT := fun H (t : List Nat) => (pre'.getD H {}).contains t
  -- states: 0 :: letters of the prefix; [1, H, i] with i = 1 after `y` (0: no loop yet); [2, H]; 3 :: H :: letters of the tail
  let step := fun (st : List Nat) (c : Nat) => match st with
    | 0 :: v =>
      let v := v ++ [c]
      if v.length == F.J + 1 then (if F.pres.contains v then #[[1, c, 0]] else #[]) else if F.pres.any (v.isPrefixOf ·) then #[0 :: v] else #[]
    | [1, H, 0] => if c != H then #[[1, H, 1]] else #[]
    | [1, H, _] => if c == H then #[[2, H]] else #[]
    | [2, H] => (if c != H then #[[1, H, 1]] else #[]) ++ (if isT H [c] then #[[3, H, c]] else #[])
    | 3 :: H :: t => if isT H (t ++ [c]) then #[3 :: H :: (t ++ [c])] else #[]
    | _ => #[]
  minimise (NFA.build #[[0]] step fun st => st.headD 0 == 3 && st.length == F.TL + 2)

/-- the classes of these words, each named by the order in which its colors appear -/
def goals : Array Key := Id.run do
  let mut out : Std.HashSet Key := {}
  for v in F.pres do
    let H := v[F.J]!
    let ys := (List.range 4).filter (· != H)
    let mut mids : Array (List Nat) := #[]
    let mut cur : Array (List Nat) := #[[]]
    for _ in [0:4] do
      cur := cur.flatMap fun m => (ys.map fun y => m ++ [y, H]).toArray
      mids := mids ++ cur
    -- the loops: letters after the exact ones
    let heads := mids.foldl (fun (s : Std.HashSet (List Nat × List Nat × List Nat)) m =>
      let w := v ++ m
      let loop := ((w.drop (F.hd + 1)).zipIdx.filter (·.2 % 2 == 0)).map (·.1)
      if loop.length < minL F.hd then s else
      let sg := (List.range 4).map fun c => if loop.contains c then 1 else 0
      s.insert (sg, w.take (F.hd + 1), w.eraseDups)) {}
    for t in F.tails H do for (sg, ex, od) in heads do
      let od := t.foldl (fun od c => if od.contains c then od else od ++ [c]) od
      let nm := fun c => (od.idxOf? c).getD 9
      let sg' := (List.range 4).map fun x => match od[x]? with | some c => sg[c]! | none => 0
      out := out.insert (sg', (ex ++ t).map nm)
  return out.toArray.qsort fun a b => kname a < kname b

/-- the layers of the check of the piece: the state and the colors of the faces that still matter, step by step -/
def layers (A : NFA Nat) : Array (Array (Nat × Array (List Nat))) := Id.run do
  let tr := fun (q c : Nat) => if q == 0 then 0 else ((A.tr[q]!)[c]!).getD 0 0
  let ser := fun (L : Std.HashMap Nat (Array (List Nat))) => L.toArray.qsort fun a b => a.1 < b.1
  let put := fun (M : Std.HashMap Nat (Array (List Nat))) (q : Nat) (w : List Nat) =>
    let D := M.getD q #[]
    if D.contains w then M else M.insert q (D.push w)
  let mut L : Std.HashMap Nat (Array (List Nat)) := {}
  for v in F.pres do
    let H := v[F.J]!
    let b1 := v.foldl (fun q c => ((A.tr[q]!)[c]!).getD 0 0) 0
    L := put L (tr (tr b1 (if H == 0 then 1 else 0)) H) [H, 0]
  let mut out := #[ser L]
  for (rd, ks, kp) in F.steps do
    let mut M : Std.HashMap Nat (Array (List Nat)) := {}
    for (q, vs) in ser L do for v in vs do for c in [0:4] do
      if fits ks v c then M := put M (if rd then tr q c else q) (((kp.zip (c :: v)).filter (·.1)).map (·.2))
    L := M
    out := out.push (ser L)
  return out

end Frame

end Search
