module

public import KempeSearch.Solve

public section

/-!
# Cutting a certificate to the parts it uses

The search returns all least relations. A smaller certificate: first, keep one relation for every composition, bracket and letter that must have
one, and prefer those that are kept already; then, from the accepting pairs backwards, keep only the entries of these relations that some kept entry
needs, with one middle state for each. At the end the target automaton is cut to the states that occur. Nothing here is trusted.
-/

namespace KempeSearch.Trim
open KempeSearch

structure Rl where
  rows : Array Nat              -- bit masks
  ne : Array Nat                -- nonempty rows
  js : Array (Array Nat)        -- entries of the nonempty rows (same order)
  deriving Inhabited

def mk (N : Nat) (codes : Array Nat) : Rl := Id.run do
  let mut rows := Array.replicate N 0; let mut ne := #[]; let mut js : Array (Array Nat) := #[]
  for c in codes do
    let i := c / N; let j := c % N
    if rows[i]! == 0 then ne := ne.push i; js := js.push #[]
    rows := rows.modify i (· ||| (1 <<< j)); js := js.modify (js.size - 1) (·.push j)
  return ⟨rows, ne, js⟩

def colsOf (N : Nat) (r : Rl) : Array Nat := Id.run do
  let mut c := Array.replicate N 0
  for z in [0:r.ne.size] do for j in r.js[z]! do c := c.modify j (· ||| (1 <<< r.ne[z]!))
  return c

def low (m : Nat) : Nat := Nat.log2 (m ^^^ (m &&& (m - 1)))

/-- the smaller certificate, and the states of the target in use -/
def trim (W G : Net) (cert : Solve.Cert) : IO (Solve.Cert × Array Nat) := do
  let s := 1
  let N := G.n; let M := W.n
  let rev := W.rev
  let br := #[1, 2, 3].filter (· ≠ s)
  let ty := fun (e : Nat) => (e - 1) % 3 + 1
  let oth := fun (e : Nat) => (if ty e == br[0]! then br[1]! else br[0]!) + 3 * ((e - 1) / 3)
  let ys := #[br[0]!, br[1]!, br[0]! + 3, br[1]! + 3]
  -- relations in use, renumbered
  let nr := cert.rels.size
  let mut isR := Array.replicate nr false; let mut aC : Std.HashMap Nat (Array Nat) := {}; let mut aA : Std.HashMap Nat (Array Nat) := {}
  for (at_, p, q, r) in cert.lines do
    isR := isR.set! r true
    if at_ then aA := aA.insert (p * M + q) ((aA.getD (p * M + q) #[]).push r) else aC := aC.insert (p * M + q) ((aC.getD (p * M + q) #[]).push r)
  let R : Array Rl := (Array.range nr).map fun r => if isR[r]! then mk N (Solve.unpackR cert.rels[r]!) else default
  let sz := (Array.range nr).map fun r => cert.rels[r]!.size / 4
  let L : Array Rl := (Array.range 7).map fun e => mk N (Id.run do
    let mut o := #[]
    for i in [0:N] do for j in (if e == 0 then #[] else G.tr[i]![e]!) do o := o.push (i * N + j)
    return o)
  let Lc := L.map (colsOf N)
  -- `t` below a union of products
  let row1 := fun (js : Array Nat) (B : Array Nat) => js.foldl (fun a j => a ||| B[j]!) 0
  let subComp := fun (t x y : Nat) => Id.run do
    let X := R[x]!.rows; let Y := R[y]!.rows; let T := R[t]!
    for i in T.ne do
      let r := T.rows[i]!; let mut need := r; let mut m := X[i]!
      while need != 0 && m != 0 do
        let j := low m; m := m &&& (m - 1); need := need ^^^ (need &&& Y[j]!)
      if need != 0 then return false
    return true
  -- memo tables of letter products: `L x ∘ R`
  let subBr := fun (t cx cy : Nat) (P1 P2 : Array Nat) => Id.run do
    let T := R[t]!
    for i in T.ne do
      let r := T.rows[i]!
      let a := row1 (bitsOf P1[i]!) L[cy]!.rows; let mut need := r ^^^ (r &&& a)
      if need != 0 then need := need ^^^ (need &&& row1 (bitsOf P2[i]!) L[oth cy]!.rows)
      if need != 0 then return false
    let _ := cx
    return true
  let subR := fun (t y : Nat) => t == y || (sz[t]! ≤ sz[y]! && R[t]!.ne.all fun i => R[t]!.rows[i]! &&& R[y]!.rows[i]! == R[t]!.rows[i]!)
  let rcC ← IO.mkRef ({} : Std.HashMap Nat (Array Nat)); let rcA ← IO.mkRef ({} : Std.HashMap Nat (Array Nat))   -- kept relations of a key
  let rtodo ← IO.mkRef (#[] : Array (Nat × Nat × Nat)); let roc ← IO.mkRef (Array.replicate nr 0)                  -- how often a relation was chosen
  let e0 : Array (Array (Nat × Nat × Nat × Nat)) := Array.replicate nr #[]
  let roC ← IO.mkRef e0; let roA ← IO.mkRef e0                                                                       -- why a relation holds: (kind, a, b, c)
  let rseen ← IO.mkRef ({} : Std.HashSet (Nat × Nat × Nat × Nat × Nat)); let rmemo ← IO.mkRef ({} : Std.HashMap (Nat × Nat × Nat) Bool)
  let test := fun (m : Nat × Nat × Nat) (f : Unit → Bool) => (do
    match (← rmemo.get)[m]? with
    | some b => return b
    | none => let b := f (); rmemo.modify (·.insert m b); return b : IO Bool)
  -- choose a relation at a key
  let choose := fun (kind key : Nat) (ob : Nat × Nat × Nat × Nat) (ok : Nat → Bool) (mk : Nat → Nat × Nat × Nat) => (do
    let have_ := (← (if kind == 1 then rcA else rcC).get).getD key #[]
    let all := (if kind == 1 then aA else aC).getD key #[]
    let mut got := nr
    for t in have_ do
      if ← test (mk t) (fun _ => ok t) then got := t; break
    if got == nr then
      let oc ← (all.filter fun t => !have_.contains t).mapM fun t => return ((← roc.get)[t]!, t)
      let cand := oc.qsort fun a b => a.1 > b.1 || (a.1 == b.1 && sz[a.2]! < sz[b.2]!)
      for (_, t) in cand do
        if ← test (mk t) (fun _ => ok t) then got := t; break
      if got == nr then throw (IO.userError s!"not closed: kind {kind} key {key / M} {key % M} {ob}")
      (if kind == 1 then rcA else rcC).modify (·.insert key (have_.push got))
      rtodo.modify (·.push (kind, key, got))
    roc.modify (·.modify got (· + 1))
    let z := (kind, got, ob.1, ob.2.1 * 65536 + ob.2.2.1, ob.2.2.2)
    unless (← rseen.get).contains z do
      rseen.modify (·.insert z)
      (if kind == 1 then roA else roC).modify (·.modify got (·.push ob)) : IO Unit)
  -- letters and empty brackets
  let idm := (Array.range N).map fun i => 1 <<< i
  let brks := fun (p1 p2 : Nat) (x : Nat) => (do   -- x = nr: identity
    if ys.all fun y => W.tr[p2]![y]!.isEmpty then return
    let X := if x == nr then idm else R[x]!.rows
    let mut P : Array (Array Nat) := Array.replicate 7 #[]
    for (e, p0) in rev[p1]! do
      if ty e == s then continue
      if P[e]!.isEmpty then P := P.set! e ((Array.range N).map fun i => row1 G.tr[i]![e]! X)
      if P[oth e]!.isEmpty then P := P.set! (oth e) ((Array.range N).map fun i => row1 G.tr[i]![oth e]! X)
      for y in ys do
        for p3 in W.tr[p2]![y]! do
          choose 1 (p0 * M + p3) (2, x, e, y) (fun t => subBr t e y P[e]! P[oth e]!) (fun t => (t, nr + 1 + x, e * 8 + y)) : IO Unit)
  for p in [0:M] do
    for e in #[s, s + 3] do
      for q in W.tr[p]![e]! do
        choose 1 (p * M + q) (3, e, 0, 0) (fun t => R[t]!.ne.all fun i => R[t]!.rows[i]! &&& L[e]!.rows[i]! == R[t]!.rows[i]!) (fun t => (t, 3 * nr + 9, e))
    brks p p nr
  let mut h := 0
  while h < (← rtodo.get).size do
    let (kind, key, r) := (← rtodo.get)[h]!; h := h + 1
    let p := key / M; let q := key % M
    if kind == 1 then
      choose 0 key (1, r, 0, 0) (fun t => subR t r) (fun t => (t, 2 * nr + 5 + r, 0))
      for p0 in [0:M] do
        for x in (← rcC.get).getD (p0 * M + p) #[] do
          choose 0 (p0 * M + q) (0, x, r, 0) (fun t => subComp t x r) (fun t => (t, x, r))
    else
      brks p q r
      for q2 in [0:M] do
        for y in (← rcA.get).getD (q * M + q2) #[] do
          choose 0 (p * M + q2) (0, r, y, 0) (fun t => subComp t r y) (fun t => (t, r, y))
  -- demand
  let todo ← rtodo.get; let cC ← rcC.get; let oC ← roC.get; let oA ← roA.get
  let mut kC := Array.replicate nr false; let mut kA := Array.replicate nr false
  for (kind, _, r) in todo do if kind == 1 then kA := kA.set! r true else kC := kC.set! r true
  let cols := (Array.range nr).map fun r => if kA[r]! then colsOf N R[r]! else #[]
  let z0 := Array.replicate N 0
  let mut dC := (Array.range nr).map fun r => if kC[r]! then z0 else #[]
  let mut dA := (Array.range nr).map fun r => if kA[r]! then z0 else #[]
  let mut dAc := dA
  let mut used := (1 <<< G.fin); let mut Q : Array (Nat × Nat × Nat × Nat) := #[]
  let mut gs := 0
  for p in W.start do
    for x in cC.getD (p * M + W.fin) #[] do
      let c := G.start.filter fun g => R[x]!.rows[g]!.testBit G.fin
      if c.isEmpty then throw (IO.userError "no accepting pair")
      let g := (c.find? fun g => gs.testBit g).getD c[0]!
      gs := gs ||| (1 <<< g); used := used ||| (1 <<< g)
      unless dC[x]![g]!.testBit G.fin do dC := dC.modify x (·.modify g (· ||| (1 <<< G.fin))); Q := Q.push (0, x, g, G.fin)
  let mut qh := 0
  while qh < Q.size do
    let (kind, t, i, k) := Q[qh]!; qh := qh + 1
    used := used ||| (1 <<< i) ||| (1 <<< k)
    for (kd, a, b, c) in (if kind == 1 then oA[t]! else oC[t]!) do
      if kd == 3 then continue
      if kd == 1 then
        unless dA[a]![i]!.testBit k do
          dA := dA.modify a (·.modify i (· ||| (1 <<< k))); dAc := dAc.modify a (·.modify k (· ||| (1 <<< i))); Q := Q.push (1, a, i, k)
        continue
      if kd == 0 then
        let m := R[a]!.rows[i]! &&& cols[b]![k]!
        let u := dC[a]![i]!; let v := dAc[b]![k]!
        let m1 := m &&& u &&& v
        if m1 != 0 then continue
        let m2 := m &&& used &&& (u ||| v)
        let m3 := if m2 != 0 then m2 else if m &&& used != 0 then m &&& used else m
        let j := low m3
        used := used ||| (1 <<< j)
        unless u.testBit j do dC := dC.modify a (·.modify i (· ||| (1 <<< j))); Q := Q.push (0, a, i, j)
        unless v.testBit j do dA := dA.modify b (·.modify j (· ||| (1 <<< k))); dAc := dAc.modify b (·.modify k (· ||| (1 <<< j))); Q := Q.push (1, b, j, k)
        continue
      -- bracket: letters `b`, `c` around `a`
      let mut best : Nat × Nat × Nat := (9, 0, 0)
      for (e, y) in #[(b, c), (oth b, oth c)] do
        let ck := Lc[y]![k]!
        for f in G.tr[i]![e]! do
          if best.1 == 0 then break
          if a == nr then
            if ck.testBit f then
              let w := if used.testBit f then 0 else 3
              if w < best.1 then best := (w, f, f)
          else
            let m := R[a]!.rows[f]! &&& ck
            if m == 0 then continue
            let d := m &&& dC[a]![f]!
            if d != 0 then best := (0, f, low d) else
              let fu := used.testBit f; let mu := m &&& used
              let w := if fu && mu != 0 then 1 else if fu || mu != 0 then 2 else 3
              if w < best.1 then best := (w, f, low (if mu != 0 then mu else m))
      if best.1 == 9 then throw (IO.userError "bracket lost")
      let (_, f, j) := best
      used := used ||| (1 <<< f) ||| (1 <<< j)
      if a != nr then
        unless dC[a]![f]!.testBit j do dC := dC.modify a (·.modify f (· ||| (1 <<< j))); Q := Q.push (0, a, f, j)
  -- the smaller certificate
  let us := bitsOf used; let us := us.qsort (· < ·); let n := us.size
  let mut ix := Array.replicate N 0
  for i in [0:n] do ix := ix.set! us[i]! i
  let mut rels : Array ByteArray := #[]; let mut im : Std.HashMap ByteArray Nat := {}; let mut nwC := Array.replicate nr 0; let mut nwA := Array.replicate nr 0; let mut ent := 0
  for r in [0:nr] do
    for kd in [0, 1] do
      let D := if kd == 1 then dA[r]! else dC[r]!
      if D.isEmpty then continue
      let mut l := #[]
      for i in us do if D[i]! != 0 then for k in (bitsOf D[i]!).qsort (· < ·) do l := l.push (ix[i]! * n + ix[k]!)
      let b := Solve.packR l
      let id ← match im[b]? with
        | some z => pure z
        | none => do let z := rels.size; im := im.insert b z; rels := rels.push b; ent := ent + l.size; pure z
      if kd == 1 then nwA := nwA.set! r id else nwC := nwC.set! r id
  let mut sn : Std.HashSet (Bool × Nat × Nat × Nat) := {}; let mut lines := #[]
  for (kind, key, r) in todo do
    let l := (kind == 1, key / M, key % M, if kind == 1 then nwA[r]! else nwC[r]!)
    unless sn.contains l do sn := sn.insert l; lines := lines.push l
  return (⟨rels, lines⟩, us)

end KempeSearch.Trim
