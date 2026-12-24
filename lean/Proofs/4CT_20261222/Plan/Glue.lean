module

public import Plan.Conf

@[expose] public section

/-!
# The order in which the triangles are glued

Compiled search, not part of the proof: the kernel checks every plan. Only core Lean, so that it can be precompiled.
-/
namespace Plan
open Tool

structure Merged where
  d : CData
  X : List (Nat × Nat)
  mu : Array Nat
  T : Array (List Nat)

/-- the triangles of a configuration, by their countries -/
def trisOf (d : CData) : Array (List Nat) :=
  ((Array.range d.m).filter fun y => y < d.nL[y]! && y < d.niL[y]!).map fun y => [y, d.niL[y]!, d.niL[d.niL[y]!]!].map (d.faceL[·]!)

/-- the configuration with the two countries of every pair of `X` made one -/
def mergedOf (d : CData) (X : List (Nat × Nat)) : Merged := Id.run do
  let mut par := (List.range d.nF).toArray
  let find (par : Array Nat) (a : Nat) : Nat := Id.run do
    let mut a := a; let mut fuel := par.size + 1
    while par[a]! != a && fuel > 0 do a := par[a]!; fuel := fuel - 1
    return a
  for (a, b) in X do
    let ra := find par a; let rb := find par b
    if ra != rb then par := par.set! (max ra rb) (min ra rb)
  let mu := (List.range d.nF).toArray.map (find par)
  let mut T : Array (List Nat) := #[]
  for t in trisOf d do
    let u := t.map (mu[·]!)
    if u[0]! != u[1]! && u[1]! != u[2]! && u[0]! != u[2]! then T := T.push u
  return { d, X, mu, T }

/-- the same for a line of a table: the two ends of every edge of `ct` made one country -/
def merged (c : RConf) (ct : List (Nat × Nat)) : Merged :=
  let d := conf c
  mergedOf d (ct.map fun (a, b) => (d.faceOf[a]!, d.faceOf[b]!))

/-- a new edge in place of `x`, and the two countries at the ends of `y` made one: the triangles, a dart of `x` and one of `y` (each such that
the country reached first is an inner one), and the two countries that the new edge joins -/
def exchanged (c : RConf) (x y : Nat × Nat) : Option (Merged × Nat × Nat × (Nat × Nat)) := do
  let d := conf c; let fid := d.faceOf
  let T := (tris c).map fun t => t.map fun v => fid[v]!
  let (a, b) := (fid[x.1]!, fid[x.2]!); let (e, f) := (fid[y.1]!, fid[y.2]!)
  let opp (a b : Nat) : Option Nat := (T.find? fun t => t.contains a && tnext t a == b).map (tprev · a)
  let p ← opp a b; let q ← opp b a; let u ← opp e f; let v ← opp f e
  let dart (a b : Nat) := (List.range d.m).find? fun z => d.eL[z]! != z && d.faceL[z]! == a && d.faceL[d.eL[z]!]! == b &&
    c.r ≤ d.faceL[d.nL[z]!]!
  let dx ← (dart a b).orElse fun _ => dart b a
  let dy ← (dart e f).orElse fun _ => dart f e
  let mu := (List.range d.nF).toArray.map fun w => if w == max u v then min u v else w
  let T := (T.filter fun t => !(t.contains a && t.contains b) && !(t.contains e && t.contains f)) ++ #[[p, a, q], [q, b, p]]
  return ({ d, X := [], mu, T := T.map fun t => t.map (mu[·]!) }, dx, dy, (mu[d.faceL[d.nL[dx]!]!]!, mu[d.faceL[d.nL[d.eL[dx]!]!]!]!))

def insertSorted (xs : List Nat) (a : Nat) : List Nat :=
  (a :: xs).mergeSort (· ≤ ·)

/-- First bijection slot -> ring edge, slots in order, edges ascending . -/
partial def assignRec (tg : List (Nat × List Nat)) (usedq : List Nat) : Option (List (Nat × Nat)) :=
  match tg with
  | [] => some []
  | (s, qs) :: rest =>
    qs.findSome? fun q =>
      if usedq.contains q then none
      else (assignRec rest (q :: usedq)).map ((s, q) :: ·)

inductive QOp where
  | Y (p p2 x : Nat)
  | H (p p2 : Nat)
  | P (p2 p3 u x : Nat)
  | X (p p2 x : Nat)
deriving Inhabited, BEq

structure QSteps where
  ops : Array QOp   -- after the init op
  cyc : Array Nat
  slot : Array Nat
  xs : Array Nat
  mx : Nat
deriving Inhabited

/-- Y/H growth, pinch attach when stuck, then the pendant ops. -/
def qsteps (T : Array (List Nat)) (start : Nat) (pops : List (Nat × Nat)) : Option QSteps := Id.run do
  let t0 := T[start]!
  let mut cyc : Array Nat := #[t0[0]!, t0[1]!, t0[2]!]
  let mut slot : Array Nat := #[0, 1, 2]
  let mut free : List Nat := (List.range 60).drop 3
  let mut used : Array Nat := #[start]
  let mut ops : Array QOp := #[]
  let mut xs : Array Nat := #[t0[0]!, t0[1]!, t0[2]!]
  let mut mx := 3
  let mut fuel := 10000
  while used.size < T.size && fuel > 0 do
    fuel := fuel - 1
    let L := cyc.size
    let mut best : Option (Nat × Nat × Nat × Nat × Nat) := none
    for i in [0:L] do
      let u := cyc[i]!; let v := cyc[(i+1) % L]!
      for t in T.toList.filter (fun t => t.contains v && tnext t v == u) do
        let ti := (List.range T.size).filter (fun q => T[q]! == t && !used.contains q)
        if ti.isEmpty then continue
        let x := (t.filter fun w => w != u && w != v)[0]!
        let cand :=
          if x == cyc[(i+2) % L]! then (0, 0, i, ti[0]!, x)
          else if x == cyc[(i + L - 1) % L]! then (0, 0, (i + L - 1) % L, ti[0]!, x)
          else if cyc.contains x then (2, 1, i, ti[0]!, x)
          else (1, 1, i, ti[0]!, x)
        match best with
        | none => best := some cand
        | some b => if cand.1 < b.1 then best := some cand
    match best with
    | none =>
      -- pinch attach: an unused triangle with a vertex u on the boundary
      let mut att : Option (Nat × Nat) := none
      for k in [0:T.size] do
        if att.isSome then break
        if used.contains k then continue
        let t := T[k]!
        for u in t do
          if att.isSome then break
          if !cyc.contains u then continue
          for x in t do
            if x == u || cyc.contains x then continue
            att := some (u, x); break
      match att with
      | none => return none
      | some (u, x) =>
        let i := (cyc.findIdx? (· == u)).get!
        let p2 := free[0]!; let p3 := free[1]!; free := free.drop 2
        cyc := (cyc.insertIdx! (i+1) x).insertIdx! (i+2) u
        slot := (slot.insertIdx! i p2).insertIdx! (i+1) p3
        ops := ops.push (.P p2 p3 u x); mx := max mx (max (p2+1) (p3+1))
    | some (_, kind, i, ti, x) =>
      used := used.push ti
      if kind == 1 then
        let p := slot[i]!; let p2 := free.head!; free := free.tail
        cyc := cyc.insertIdx! (i+1) x; slot := slot.insertIdx! (i+1) p2
        ops := ops.push (.Y p p2 x); xs := xs.push x
      else
        let j := (i+1) % L
        let p := slot[i]!; let p2 := slot[j]!
        cyc := cyc.eraseIdx! j; slot := slot.eraseIdx! j
        free := insertSorted free p2
        ops := ops.push (.H p p2)
      mx := max mx (slot.foldl max 0 + 1)
  for (u, x) in pops do
    let i := (cyc.findIdx? (· == u)).get!
    let p2 := free[0]!; let p3 := free[1]!; free := free.drop 2
    cyc := (cyc.insertIdx! (i+1) x).insertIdx! (i+2) u
    slot := (slot.insertIdx! i p2).insertIdx! (i+1) p3
    ops := ops.push (.P p2 p3 u x); mx := max mx (max (p2+1) (p3+1))
  return some { ops, cyc, slot, xs, mx }

/-- the same operation with the slots `a` and `b` exchanged -/
def QOp.rename (a b : Nat) (o : QOp) : QOp :=
  let g (s : Nat) := if s == a then b else if s == b then a else s
  match o with
  | .Y p q x => .Y (g p) (g q) x
  | .H p q => .H (g p) (g q)
  | .P p q u x => .P (g p) (g q) u x
  | .X p q x => .X (g p) (g q) x

/-- a new country and the triangle that uses it next, in one step: this needs no slot more -/
def corners (slot : Array Nat) : List QOp → List QOp × Array Nat
  | .Y p q x :: .H a b :: l =>
    if a == q then let (l, s) := corners slot l; (.X p b x :: l.map (·.rename q b), s.map fun t => if t == q then b else if t == b then q else t)
    else if b == p then let (l, s) := corners slot l; (.X a p x :: l.map (·.rename q p), s.map fun t => if t == q then p else if t == p then q else t)
    else let (l, s) := corners slot (.H a b :: l); (.Y p q x :: l, s)
  | o :: l => let (l, s) := corners slot l; (o :: l, s)
  | [] => ([], slot)
termination_by l => l.length

structure QPlan where
  W : Nat
  ops : Array QOp
  xs : Array Nat
  sw : List (Nat × Nat)

/-- the slots in use after a list of steps, and for each step how many slots its numbers span -/
def spans (live : List Nat) (ops : List QOp) : List Nat × List Nat :=
  let top (l : List Nat) := l.foldl max 0 + 1
  let (live, ws) := ops.foldl (fun (live, ws) o => match o with
    | .Y _ p2 _ => let l := p2 :: live; (l, top l :: ws)
    | .H _ p2 => (live.erase p2, top live :: ws)
    | .P p2 p3 _ _ => let l := p2 :: p3 :: live; (l, top l :: ws)
    | .X .. => (live, top live :: ws)) (live, [])
  (live, ws.reverse)

/-- how long the numbers of a plan are, in all -/
def QSteps.cost (q : QSteps) : Nat := (spans [0, 1, 2] q.ops.toList).2.foldl (fun a w => a + 3 ^ w) 0

/-- the same gluing with `corners` -/
def QSteps.short (q : QSteps) : QSteps :=
  let (l, s) := corners q.slot q.ops.toList
  { q with ops := l.toArray, slot := s, mx := (spans [0, 1, 2] l).2.foldl max 3 }

/-- more slots than this make numbers that Lean's kernel refuses -/
def maxSlots : Nat := 15

/-- the plan with the shortest numbers; `short` allows the steps of `corners`, which the check of a contraction does not know -/
def qplanWith (short : Bool) (k : Nat) (M : Merged) : Option QPlan := Id.run do
  let mu := M.mu
  let fs := M.T.toList.flatten
  let pend := (List.range k).filter fun q => !fs.contains mu[q]!
  let pops := pend.map fun q => (mu[(q + k - 1) % k]!, mu[q]!)
  let mut best : Option (Nat × QSteps × List (Nat × Nat)) := none
  for s in [0:M.T.size] do
    match (qsteps M.T s pops).map fun r => if short then r.short else r with
    | none => pure ()
    | some r =>
      let L := r.cyc.size
      if L != k || r.mx > maxSlots then continue
      let mut tg : List (Nat × List Nat) := []
      let mut ok := true
      for i in [0:L] do
        let f1 := r.cyc[i]!; let f2 := r.cyc[(i+1) % L]!
        let hit := (List.range k).filter fun q =>
          let e := (mu[q]!, mu[(q+1) % k]!); e == (f1, f2) || e == (f2, f1)
        if hit.isEmpty then ok := false; break
        tg := tg ++ [(r.slot[i]!, hit)]
      if !ok then continue
      match assignRec tg [] with
      | none => pure ()
      | some asg =>
        match best with
        | none => best := some (r.cost, r, asg)
        | some (b, _, _) => if r.cost < b then best := some (r.cost, r, asg)
  match best with
  | none => return none
  | some (_, r, asg) =>
    let W := r.mx
    let mut cur := (List.range W).toArray
    let mut sw : Array (Nat × Nat) := #[]
    -- first empty the slots from `k` on, which shortens the numbers
    for s in ((List.range W).drop k).reverse do
      if asg.any (·.1 == s) then
        if let some d := (List.range k).find? fun d => !asg.any (·.1 == cur[d]!) then
          sw := sw.push (s, d)
          let a := cur[s]!; let b := cur[d]!
          cur := (cur.set! s b).set! d a
    for t in [0:k] do
      let src := (asg.find? (·.2 == t)).get!.1
      let at_ := (cur.findIdx? (· == src)).get!
      if at_ != t then
        sw := sw.push (at_, t)
        let a := cur[at_]!; let b := cur[t]!
        cur := (cur.set! at_ b).set! t a
    return some { W, ops := r.ops, xs := r.xs, sw := sw.toList }

def qplan (k : Nat) (M : Merged) : Option QPlan :=
  (qplanWith false k M).orElse fun _ => if M.X.isEmpty then qplanWith true k M else none

/-- how many slots the numbers of a list of exchanges span -/
def swSpans (live : List Nat) (sw : List (Nat × Nat)) : List Nat :=
  (sw.foldl (fun (live, ws) (p, q) =>
    (live.map fun s => if s == p then q else if s == q then p else s, (max (live.foldl max 0) (max p q) + 1) :: ws)) (live, [])).2.reverse

/-- Phase 0 ops and the pinch phases (pendants, run ops, new faces). -/
def qphases (ops : Array QOp) : List (Nat × Nat × Nat) × List (List (Nat × Nat × Nat × Nat) × List (Nat × Nat × Nat) × List Nat) := Id.run do
  let mut st0 := []
  let mut ph : Array (List (Nat × Nat × Nat × Nat) × List (Nat × Nat × Nat) × List Nat) := #[]
  for o in ops do
    match o with
    | .P p2 p3 u x =>
      if ph.isEmpty || !ph.back!.2.1.isEmpty then ph := ph.push ([], [], [])
      ph := ph.modify (ph.size - 1) fun (a, b, c) => (a ++ [(p2, p3, u, x)], b, c)
    | .Y p p2 x =>
      if ph.isEmpty then st0 := st0 ++ [(0, p, p2)]
      else ph := ph.modify (ph.size - 1) fun (a, b, c) => (a, b ++ [(0, p, p2)], c ++ [x])
    | .H p p2 =>
      if ph.isEmpty then st0 := st0 ++ [(1, p, p2)]
      else ph := ph.modify (ph.size - 1) fun (a, b, c) => (a, b ++ [(1, p, p2)], c)
    | .X p p2 x =>
      if ph.isEmpty then st0 := st0 ++ [(2, p, p2)]
      else ph := ph.modify (ph.size - 1) fun (a, b, c) => (a, b ++ [(2, p, p2)], c ++ [x])
  return (st0, ph.toList)

def pairLt (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
def sortDedup (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  (xs.mergeSort (fun a b => pairLt a b || a == b)).eraseDups

end Plan
