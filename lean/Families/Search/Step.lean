module

public import Search.Kempe

public section

/-!
# The certificate of a Kempe step, with the hints that make its check fast
-/

namespace Search

abbrev Rel := Std.HashMap Nat Nat     -- row -> nonzero bitmask

def rowsSorted (R : Rel) : Array (Nat × Nat) := R.toArray.qsort (fun a b => a.1 < b.1)
def relOf (N : Nat) (codes : Array Nat) : Rel :=
  codes.foldl (fun d c => d.insert (c / N) (d.getD (c / N) 0 ||| (1 <<< (c % N)))) {}
-- one big-number step per SET bit (like Python's m & -m), not per bit
partial def bitsAux (m : Nat) (acc : Array Nat) : Array Nat :=
  if m == 0 then acc else
    let rest := m &&& (m - 1)
    bitsAux rest (acc.push (Nat.log2 (m ^^^ rest)))
def bitsOf (m : Nat) : Array Nat := bitsAux m #[]
partial def popcAux (m c : Nat) : Nat := if m == 0 then c else popcAux (m &&& (m - 1)) (c + 1)
def popc (m : Nat) : Nat := popcAux m 0
def comp (A B : Rel) : Rel := A.fold (fun out i m =>
  let acc := (bitsOf m).foldl (fun a k => a ||| B.getD k 0) 0
  if acc != 0 then out.insert i acc else out) {}
def relJoin (A B : Rel) : Rel := B.fold (fun o i m => o.insert i (o.getD i 0 ||| m)) A
def le (S R : Rel) : Bool := S.fold (fun ok i m => ok && (m &&& R.getD i 0) == m) true

/-- the computed content of one class step -/
structure Out where
  B : Nat
  C : Array (Nat × Nat × Rel)
  hC : Array (Array Nat)
  hV : Array (Array (Nat × Nat))
  hB : Array (Array (Nat × Nat × Nat × Nat × Nat))   -- p0, color x, color y (1..3 = c1..c3), p3, atom index
  A : Array (Nat × Nat × Rel)
  hA : Array Nat
  groups : Array (Nat × Array Nat)                   -- start state, atom indices (sorted by state)
  s : Nat
  W : TN
  G : TN
  Dl : Array Rel                                     -- D for skip letter, br0, br1
  We : Array (Nat × Nat × Nat)                       -- W edges (p, color index 1..3, q), listed by state

/-- all hints for the certificate `c` of a step that skips the letter `s` -/
def compute (s : Nat) (W G : TN) (c : Cert) : Except String Out := do
  let N := G.n
  let br := #[1, 2, 3].filter (· ≠ s)
  let col : Nat → Nat := fun e => if e == s then 1 else if e == br[0]! then 2 else 3
  let oth : Nat → Nat := fun e => if e == br[0]! then br[1]! else br[0]!
  let C := c.C.map fun (p, q, R) => (p, q, relOf N R)
  let A := c.A.map fun (p, q, R) => (p, q, relOf N R)
  let D : Nat → Rel := fun e => Id.run do
    let mut codes := #[]
    for i in [0:N] do
      for j in (G.tr[i]!)[e]! do codes := codes.push (i * N + j)
    return relOf N codes
  let D1 := D 1; let D2 := D 2; let D3 := D 3
  let Dd : Nat → Rel := fun e => if e == 1 then D1 else if e == 2 then D2 else D3
  let mut Cby : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for n in [0:C.size] do
    let (p, q, _) := C[n]!
    Cby := Cby.insert (p, q) ((Cby.getD (p, q) #[]).push n)
  let mut gm : Std.HashMap Nat (Array Nat) := {}
  for n in [0:A.size] do
    let (p, _, _) := A[n]!
    gm := gm.insert p ((gm.getD p #[]).push n)
  let mut gpos : Std.HashMap Nat Nat := {}
  for (_, L) in gm.toArray do
    for i in [0:L.size] do gpos := gpos.insert L[i]! i
  let domC := fun (p q : Nat) (R : Rel) => do
    match (Cby.getD (p, q) #[]).find? (fun n => le C[n]!.2.2 R) with
    | some n => pure n
    | none => throw s!"no closed summary dominates at {(p, q)}"
  let domA := fun (p q : Nat) (R : Rel) => do
    match (gm.getD p #[]).find? (fun n => A[n]!.2.1 == q && le A[n]!.2.2 R) with
    | some n => pure (gpos.getD n 0)
    | none => throw s!"no atom dominates at {(p, q)}"
  -- W edges in listed by state
  let mut into : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut outof : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for p in [0:W.n] do
    for e in [1, 2, 3] do
      for q in (W.tr[p]!)[e]! do
        if e != s then
          into := into.insert q ((into.getD q #[]).push (p, e))
          outof := outof.insert p ((outof.getD p #[]).push (e, q))
  let hA ← A.mapM (fun (p, q, R) => domC p q R)
  let B := Nat.log2 N + 1
  let cover := fun (R Arel sig : Rel) => do
    let mut h := 0; let mut pos := 0
    for (i, m) in rowsSorted sig do
      let mut need := m; let mut ks : Array Nat := #[]
      let cand := (bitsOf (R.getD i 0)).filter (fun k => Arel.contains k)
      while need != 0 do
        let mut best := 0; let mut bv := 0; let mut found := false
        for k in cand do
          let v := popc (Arel.getD k 0 &&& need)
          if !found || v > bv then best := k; bv := v; found := true
        if !found || bv == 0 then throw "cover failed"
        ks := ks.push best; need := need ^^^ (need &&& Arel.getD best 0)
      for v in #[ks.size] ++ ks do
        h := h ||| (v <<< pos); pos := pos + B
    pure (sig.size, h)
  let mut hC := #[]; let mut hV := #[]; let mut hB := #[]
  for (p, q, R) in C do
    let grp := gm.getD q #[]
    let hc ← grp.mapM (fun m => domC p A[m]!.2.1 (comp R A[m]!.2.2))
    let hv ← (grp.zip hc).mapM (fun (m, x) => cover R A[m]!.2.2 C[x]!.2.2)
    let mut hb := #[]
    for (p0, x) in into.getD p #[] do
      for (y, p3) in outof.getD q #[] do
        let Rr := relJoin (comp (comp (Dd x) R) (Dd y)) (comp (comp (Dd (oth x)) R) (Dd (oth y)))
        hb := hb.push (p0, col x, col y, p3, ← domA p0 p3 Rr)
    hC := hC.push hc; hV := hV.push hv; hB := hB.push hb
  let groups := (gm.toArray.qsort (fun a b => a.1 < b.1))
  let mut We := #[]
  for p in [0:W.n] do
    for e in [1, 2, 3] do
      for q in (W.tr[p]!)[e]! do We := We.push (p, col e, q)
  pure ⟨B, C, hC, hV, hB, A, hA, groups, s, W, G, #[Dd s, Dd br[0]!, Dd br[1]!], We⟩

end Search
