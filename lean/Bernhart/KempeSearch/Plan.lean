module

public import KempeSearch.Solve

public section

/-!
# From a certificate to the tables that the kernel checks

The checker (`Bernhart.CheckD`) wants each relation once, as one number, and for each composition and each bracket the relation below it together
with the middle states that prove it. `plan` chooses them, few and shared between compositions. Nothing here is trusted.
-/

namespace KempeSearch.Plan
open KempeSearch

/-- a relation as rows (bit masks), as one number, and its row / column sizes -/
structure Mat where
  rows : Array Nat
  num : Nat
  rp : Array Nat := #[]
  cp : Array Nat := #[]
  bs : Array (Array Nat) := #[]   -- entries of the rows
  cs : Array (Array Nat) := #[]   -- entries of the columns
  deriving Inhabited

def withPop (N : Nat) (rows : Array Nat) (num : Nat) : Mat := Id.run do
  let mut cs : Array (Array Nat) := Array.replicate N #[]; let mut bs := #[]
  let mut i := 0
  for m in rows do
    let b := if m == 0 then #[] else bitsOf m
    bs := bs.push b
    for k in b do cs := cs.modify k (·.push i)
    i := i + 1
  return ⟨rows, num, bs.map (·.size), cs.map (·.size), bs, cs⟩

partial def joinRows (N : Nat) (rows : Array Nat) (lo n : Nat) : Nat :=
  if n == 0 then 0 else if n == 1 then rows[lo]! else
    let h := n / 2; joinRows N rows lo h ||| (joinRows N rows (lo + h) (n - h) <<< (h * N))

def matOf (N : Nat) (codes : Array Nat) : Mat :=
  let rows := codes.foldl (fun r c => r.modify (c / N) (· ||| (1 <<< (c % N)))) (Array.replicate N 0)
  withPop N rows (joinRows N rows 0 N)

/-- rows only; products carry no number -/
def leM (a : Mat) (b : Array Nat) : Bool := Id.run do
  for x in a.rows, y in b do if x != 0 && x &&& y != x then return false
  return true

def mul (_ : Nat) (a b : Mat) : Array Nat :=
  a.bs.map fun l => l.foldl (fun acc k => acc ||| b.rows[k]!) 0

def uni (_ : Nat) (a b : Array Nat) : Array Nat := a.zipWith (· ||| ·) b

/-- cover of the entries `need` (rows, number) by the terms of few middle states; the chosen ones and what is left -/
def cover (X Y : Mat) (need0 : Array Nat) : Array Nat × Array Nat × Bool := Id.run do
  let mut need := need0; let mut ch : Array Nat := #[]; let mut ok := true
  for a in [0:need0.size] do
    let mut go := true
    while go do
      let r := need[a]!
      if r == 0 then break
      let mut bw := 0; let mut bk := 0
      for k in X.bs[a]! do
        let w := X.cp[k]! * Y.rp[k]!
        if w > bw && Y.rows[k]! &&& r != 0 then bw := w; bk := k
      if bw == 0 then ok := false; go := false
      else
        let y := Y.rows[bk]!; ch := ch.push bk
        for i in X.cs[bk]! do need := need.modify i fun m => if m == 0 then 0 else m ^^^ (m &&& y)
  if ch.size > 2 then
    -- drop the ones whose entries are all covered by other kept ones
    let mut K := ch.foldl (fun a k => a ||| (1 <<< k)) 0; let mut keep := #[]
    for k in ch do
      let K' := K ^^^ (1 <<< k); let y := Y.rows[k]!
      if X.cs[k]!.all fun i =>
          let r := need0[i]! &&& y
          r == 0 || (bitsOf (X.rows[i]! &&& K')).foldl (fun r j => if r == 0 then 0 else r ^^^ (r &&& Y.rows[j]!)) r == 0
        then K := K' else keep := keep.push k
    return (keep, need, !ok)
  return (ch, need, !ok)

abbrev Fact := Nat × Array Nat × Array Nat

structure Plan where
  N : Nat
  M : Nat
  R : Array Mat
  C : Array Nat
  RA : Array Mat
  A : Array Nat
  XS : Array Nat
  gm : Array Mat                                  -- letters col code: colour index + 4 * tag
  ab : Array (Array (Nat × Nat) × Array Nat × Array (Nat × Array Nat × Array Nat × Array Nat))
  rb : Array (Array (Array Nat) × Array (Array Fact))
  je : Array (Array Fact)
  js : Array (Array Nat)
  We : Array (Nat × Nat × Nat)
  Ws : Array Nat
  Wf : Nat
  Gs : Array Nat
  Gf : Nat
  gr : Array (Array (Array Nat × Array (Nat × Array Nat × Array Nat))) := #[]   -- compositions in groups with common middle states

def BC : Array Nat := #[2, 3, 6, 7]

def ox (c : Nat) : Nat := if c % 4 == 2 then c + 1 else c - 1

/-- `gz` compositions with the same second factor are checked together -/
def plan (W G : Net) (cert : Solve.Cert) (gz : Nat := 8) : Except String Plan := do
  let s := 1
  let N := G.n; let M := W.n
  let br := #[1, 2, 3].filter (· ≠ s)
  let ty := fun (e : Nat) => (e - 1) % 3 + 1
  let col : Nat → Nat := fun e => (if ty e == s then 1 else if ty e == br[0]! then 2 else 3) + 4 * ((e - 1) / 3)
  let mut gm : Array Mat := Array.replicate 8 (matOf N #[])
  for e in [1:7] do
    let mut codes := #[]
    for i in [0:N] do
      for j in (G.tr[i]!)[e]! do codes := codes.push (i * N + j)
    gm := gm.set! (col e) (matOf N codes)
  let mut We := #[]
  for p in [0:M] do
    for e in [1:7] do
      for q in (W.tr[p]!)[e]! do We := We.push (p, col e, q)
  -- read the certificate
  let mut R : Array Mat := #[]; let mut RA : Array Mat := #[]
  let mut idR : Std.HashMap Nat Nat := {}; let mut idA : Std.HashMap Nat Nat := {}
  let mut C : Array Nat := #[]; let mut qsA : Array (Array (Nat × Nat)) := #[]
  let mut Cl : Std.HashMap Nat (Array Nat) := {}; let mut At : Std.HashMap Nat (Array Nat) := {}
  for (at_, p, q, r) in cert.lines do
    let key := q * M + p
    if !at_ then
      let x ← match idR[r]? with
        | some x => pure x
        | none => do let x := R.size; idR := idR.insert r x; R := R.push (matOf N (Solve.unpackR cert.rels[r]!)); C := C.push 0; pure x
      C := C.modify x (· ||| (1 <<< key)); Cl := Cl.insert key ((Cl.getD key #[]).push x)
    else
      let y ← match idA[r]? with
        | some y => pure y
        | none => do let y := RA.size; idA := idA.insert r y; RA := RA.push (matOf N (Solve.unpackR cert.rels[r]!)); qsA := qsA.push #[]; pure y
      qsA := qsA.modify y (·.push (p, q)); At := At.insert key ((At.getD key #[]).push y)
  let wm := (1 <<< M) - 1
  let sl := fun (S q : Nat) => (S >>> (q * M)) &&& wm
  let A := qsA.map fun l => l.foldl (fun a (p, q) => a ||| (1 <<< (q * M + p))) 0
  let mut XS : Array Nat := Array.replicate M 0
  for x in [0:R.size] do
    for q in [0:M] do
      if sl C[x]! q != 0 then XS := XS.modify q (· ||| (1 <<< x))
  -- greedy choice: cover `need` (source states) for target `r` by summaries / atoms below `P`
  let mut ab := #[]; let mut gr := #[]
  for y in [0:RA.size] do
    let qs := qsA[y]!; let Y := RA[y]!
    let mut d : Array Nat := #[]
    for (q, r) in qs do
      unless d.any (fun t => (C[t]! >>> (r * M + q)) &&& 1 == 1) do
        match (Cl.getD (r * M + q) #[]).find? (fun t => leM R[t]! Y.rows) with
        | some t => d := d.push t
        | none => throw s!"atom {y} has no summary at {(q, r)}"
    let xs := bitsOf (qs.foldl (fun a (q, _) => a ||| XS[q]!) 0)
    let mut es := #[]; let mut es0 : Array (Nat × Nat × Array Nat × Array Nat × Array Nat) := #[]
    let ym := (Array.range N).foldl (fun a k => if Y.rp[k]! != 0 then a ||| (1 <<< k) else a) 0
    for x in xs do
      let P := mul N R[x]! Y
      let mut ts : Array Nat := #[]; let mut U := 0
      let mut bad : Std.HashSet Nat := {}
      for (q, r) in qs do
        let mut need := sl C[x]! q; need := need ^^^ (need &&& sl U r)
        while need != 0 do
          let p := Nat.log2 need
          let mut best : Option (Nat × Nat) := none
          for t in Cl.getD (r * M + p) #[] do
            if bad.contains t then continue
            unless leM R[t]! P do bad := bad.insert t; continue
            let g := popc (sl C[t]! r &&& need)
            match best with
            | some (g0, _) => if g > g0 then best := some (g, t)
            | none => best := some (g, t)
          match best with
          | none => throw s!"composition not closed: {(x, y, p, q, r)}"
          | some (_, t) =>
            ts := ts.push t; U := U ||| C[t]!; need := need ^^^ (need &&& sl C[t]! r)
      let need := ts.foldl (fun a t => a.zipWith (· ||| ·) R[t]!.rows) (Array.replicate N 0)
      es0 := es0.push (R[x]!.rows.foldl (· ||| ·) 0 &&& ym, x, ts, need, (qs.foldl (fun a (q, _) => if a.contains q || sl C[x]! q == 0 then a else a.push q) #[]))
    let es1 := es0.qsort fun a b => a.1 < b.1
    let mut g := #[]
    for i in [0:(es1.size + gz - 1) / gz] do
      let l := es1.extract (i * gz) ((i + 1) * gz)
      let X := withPop N (l.foldl (fun a e => a ++ R[e.2.1]!.rows) #[]) 0
      let (ks, _, left) := cover X Y (l.foldl (fun a e => a ++ e.2.2.2.1) #[])
      if left then throw "cover failed"
      g := g.push (ks, l.map fun e => (e.2.1, e.2.2.1, e.2.2.2.2))
      let mut first := true
      for e in l do es := es.push (e.2.1, e.2.2.1, if first then ks else #[], e.2.2.2.2); first := false
    ab := ab.push (qs, d, es); gr := gr.push g
  -- brackets
  let mut into : Array (Array (Nat × Nat)) := Array.replicate M #[]
  let mut outof : Array (Array (Nat × Nat)) := Array.replicate M #[]
  for (p, c, q) in We do
    if c % 4 != 1 then into := into.modify q (·.push (p, c)); outof := outof.modify p (·.push (c, q))
  let facts := fun (X1 X2 Y1 Y2 : Mat) (pairs : Array (Nat × Nat)) => do   -- atoms below X1*Y1 ∪ X2*Y2 at `(p0, p3)`
    let P := uni N (mul N X1 Y1) (mul N X2 Y2)
    let mut fs : Array Fact := #[]; let mut U := 0; let mut bad : Std.HashSet Nat := {}
    for (p0, p3) in pairs do
      let key := p3 * M + p0
      if (U >>> key) &&& 1 == 1 then continue
      let mut got := false
      for a in At.getD key #[] do
        if got || bad.contains a then continue
        unless leM RA[a]! P do bad := bad.insert a; continue
        let (k1, lr, _) := cover X1 Y1 RA[a]!.rows
        let (k2, _, left) := cover X2 Y2 lr
        if left then throw "bracket cover failed"
        fs := fs.push (a, k1, k2); U := U ||| A[a]!; got := true
      unless got do throw s!"bracket not closed at {(p0, p3)}"
    pure fs
  let mut rb := #[]
  for x in [0:R.size] do
    let mut prs : Array (Array (Nat × Nat)) := Array.replicate 16 #[]
    for q in [0:M] do
      let S := sl C[x]! q
      if S == 0 then continue
      for (cy, p3) in outof[q]! do
        for p1 in bitsOf S do
          for (p0, cx) in into[p1]! do
            prs := prs.modify ((cx % 4 - 2 + 2 * (cx / 4)) * 4 + (cy % 4 - 2 + 2 * (cy / 4))) (·.push (p0, p3))
    let mut kx : Array (Array Nat) := #[]; let mut PL : Array Mat := #[]
    for c in BC do
      let use := (Array.range 4).any fun j => prs[(c % 4 - 2 + 2 * (c / 4)) * 4 + j]!.size + prs[((ox c) % 4 - 2 + 2 * (c / 4)) * 4 + j]!.size > 0
      PL := PL.push (if use then withPop N (mul N gm[c]! R[x]!) 0 else matOf N #[])
    let mut jl := #[]
    for i in [0:16] do
      let cx := BC[i / 4]!; let cy := BC[i % 4]!
      let ix := fun (c : Nat) => c % 4 - 2 + 2 * (c / 4)
      jl := jl.push (← if prs[i]!.isEmpty then pure #[] else facts PL[ix cx]! PL[ix (ox cx)]! gm[cy]! gm[ox cy]! prs[i]!)
    -- only the entries of the first products that the facts use
    for cx in BC do
      let ix := fun (c : Nat) => c % 4 - 2 + 2 * (c / 4)
      let mut need := Array.replicate N 0; let mut any := false
      for i in [0:16] do
        let c1 := BC[i / 4]!; let cy := BC[i % 4]!
        for (a, k1, k2) in jl[i]! do
          for (c, ks, g) in [(c1, k1, gm[cy]!), (ox c1, k2, gm[ox cy]!)] do
            if c == cx then
              let K := ks.foldl (fun a k => a ||| (1 <<< k)) 0; any := true
              for r in [0:N] do
                let w := RA[a]!.rows[r]!
                if w != 0 then
                  need := need.modify r (· ||| (bitsOf (PL[ix c]!.rows[r]! &&& K)).foldl (fun o k => if g.rows[k]! &&& w != 0 then o ||| (1 <<< k) else o) 0)
      if any then
        let (ks, _, left) := cover gm[cx]! R[x]! need
        if left then throw "first product failed"
        kx := kx.push ks
      else kx := kx.push #[]
    rb := rb.push (kx, jl)
  let mut je := #[]
  for cx in BC do
    for cy in BC do
      let mut prs := #[]
      for (p0, c, m) in We do
        if c == cx then for (c2, p3) in outof[m]! do if c2 == cy then prs := prs.push (p0, p3)
      je := je.push (← if prs.isEmpty then pure #[] else facts gm[cx]! gm[ox cx]! gm[cy]! gm[ox cy]! prs)
  let mut js := #[]
  for t in [0:2] do
    let mut l : Array Nat := #[]
    for (p, c, q) in We do
      if c == 1 + 4 * t then
        unless l.any (fun a => (A[a]! >>> (q * M + p)) &&& 1 == 1) do
          match (At.getD (q * M + p) #[]).find? (fun a => leM RA[a]! gm[c]!.rows) with
          | some a => l := l.push a
          | none => throw "single edge without atom"
    js := js.push l
  pure ⟨N, M, R, C, RA, A, XS, gm, ab, rb, je, js, We, W.start, W.fin, G.start, G.fin, gr⟩

def abCost (P : Plan) (y : Nat) : Nat :=
  P.ab[y]!.2.2.foldl (fun a (_, ts, ks, hs) => a + 40 + 10 * hs.size + 10 * ts.size + 8 * ks.size) 50

/-- cut `0..n-1` into runs of about equal cost -/
def runsOf (n : Nat) (cost : Nat → Nat) (lim : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]; let mut lo := 0; let mut c := 0
  for i in [0:n] do
    c := c + cost i
    if c ≥ lim then out := out.push (lo, i + 1); lo := i + 1; c := 0
  if lo < n then out := out.push (lo, n)
  return out

/-- controls: spoil one table after planning, so that only the kernel can notice -/
def spoil (k : Nat) (P : Plan) : Plan :=
  if k == 1 then { P with C := P.C.modify 7 (fun c => c ^^^ (c &&& (c - 1)) ^^^ c) }        -- one closed pair removed
  else if k == 2 then { P with A := P.A.modify 3 fun a => a ||| (1 <<< (P.M * P.M - 1)) }    -- one pair claimed too many
  else if k == 3 then { P with R := P.R.modify 5 fun m => { m with num := m.num ||| (1 <<< (P.N * P.N - 1)) } }  -- one relation entry too many
  else if k == 4 then { P with gm := P.gm.modify 2 fun m => { m with num := m.num ^^^ (m.num &&& (m.num - 1)) ^^^ m.num } } -- edge table changed
  else P

end KempeSearch.Plan
