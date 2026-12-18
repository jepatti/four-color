import Lean
/-! In-Lean port of `gen_sparse_in.py`.

`gen_sparse_in "X.in" "X.c" "out.txt"` reads one class-step search record (the two automata and the Kempe
certificate), computes the untrusted hints exactly as the Python does, and adds the closed summaries
`s<n> : CItem` and atom groups `g<p>_<i> : List AItem` to the environment as definitions in the current
namespace. The kernel type-checks each definition, and later checks the certificate through the unchanged
`Tree`/`P*` modules, so a wrong record or a bug here can only make the build fail. If "out.txt" is non-empty
it also writes the Python's text for these definitions, for a byte diff against the Python output. -/
namespace GenCore
open Lean Elab Command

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
def union (A B : Rel) : Rel := B.fold (fun o i m => o.insert i (o.getD i 0 ||| m)) A
def le (S R : Rel) : Bool := S.fold (fun ok i m => ok && (m &&& R.getD i 0) == m) true

structure Aut where
  n : Nat
  start : Array Nat
  fin : Nat
  tr : Array (Array (Array Nat))   -- tr[p][e] sorted targets

def readAut (tk : Array Nat) (pos : Nat) : Aut × Nat := Id.run do
  let n := tk[pos]!; let ns := tk[pos+1]!; let fin := tk[pos+2]!; let nt := tk[pos+3]!
  let mut p := pos + 4
  let start := (tk.extract p (p + ns)); p := p + ns
  let mut tr : Array (Array (Array Nat)) := Array.replicate n (Array.replicate 4 #[])
  for _ in [0:nt] do
    let a := tk[p]!; let e := tk[p+1]!; let q := tk[p+2]!; p := p + 3
    tr := tr.modify a (fun r => r.modify e (fun l => if l.contains q then l else l.push q))
  tr := tr.map (fun r => r.map (fun l => l.qsort (· < ·)))
  return (⟨n, start, fin, tr⟩, p)

def nums (s : String) : Array Nat := Id.run do
  let mut out := #[]; let mut cur := 0; let mut inNum := false
  for c in s.toList do
    if c.isDigit then cur := cur * 10 + (c.toNat - 48); inNum := true
    else if inNum then out := out.push cur; cur := 0; inNum := false
  if inNum then out := out.push cur
  return out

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
  W : Aut
  G : Aut
  Dl : Array Rel                                     -- D for skip letter, br0, br1
  We : Array (Nat × Nat × Nat)                       -- W edges (p, color index 1..3, q), Python order

/-- the derivation hints of an `Out` (hA, hC, hV, hB) as text, so a later module can skip their search -/
def hintsText (o : Out) : String := Id.run do
  let mut out := "A " ++ " ".intercalate (o.hA.toList.map toString) ++ "\n"
  for n in [0:o.C.size] do
    out := out ++ " ".intercalate (o.hC[n]!.toList.map toString) ++ "|" ++
      " ".intercalate (o.hV[n]!.toList.map fun (r, h) => s!"{r} {h}") ++ "|" ++
      " ".intercalate (o.hB[n]!.toList.map fun (a, x, y, b, i) => s!"{a} {x} {y} {b} {i}") ++ "\n"
  return out

def parseHints (t : String) (nC : Nat) :
    Except String (Array Nat × Array (Array Nat) × Array (Array (Nat × Nat)) × Array (Array (Nat × Nat × Nat × Nat × Nat))) := do
  let ls := (t.splitOn "\n").toArray
  unless ls.size ≥ nC + 1 && ls[0]!.startsWith "A" do throw "bad hints"
  let ns := fun (x : String) => ((x.splitOn " ").filter (· ≠ "")).toArray.map String.toNat!
  let hA := ns (ls[0]!.drop 1).toString
  let mut hC := #[]; let mut hV := #[]; let mut hB := #[]
  for n in [0:nC] do
    match ls[n+1]!.splitOn "|" with
    | [a, b, c] =>
      hC := hC.push (ns a)
      let v := ns b; hV := hV.push ((Array.range (v.size / 2)).map fun k => (v[2*k]!, v[2*k+1]!))
      let w := ns c; hB := hB.push ((Array.range (w.size / 5)).map fun k => (w[5*k]!, w[5*k+1]!, w[5*k+2]!, w[5*k+3]!, w[5*k+4]!))
    | _ => throw "bad hints line"
  return (hA, hC, hV, hB)

def compute (inTxt cTxt : String) (hints : Option String := none) : Except String Out := do
  let tk := nums inTxt
  let s := tk[0]!
  let (W, p1) := readAut tk 1
  let (G, _) := readAut tk p1
  let N := G.n
  let lines := (cTxt.splitOn "\n").filter (· ≠ "")
  let hd := nums lines[0]!
  unless hd[0]! == s && hd[1]! == W.n && hd[2]! == N do throw "certificate header mismatch"
  let br := #[1, 2, 3].filter (· ≠ s)
  let col : Nat → Nat := fun e => if e == s then 1 else if e == br[0]! then 2 else 3
  let oth : Nat → Nat := fun e => if e == br[0]! then br[1]! else br[0]!
  let mut C : Array (Nat × Nat × Rel) := #[]
  let mut A : Array (Nat × Nat × Rel) := #[]
  for ln in lines.drop 1 do
    let ws := (ln.splitOn " ").filter (· ≠ "")
    let v := (ws.drop 1).toArray.map String.toNat!
    let item := (v[0]!, v[1]!, relOf N (v.extract 3 v.size))
    if ws[0]! == "C" then C := C.push item else A := A.push item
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
  -- W edges in Python order
  let mut into : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut outof : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for p in [0:W.n] do
    for e in [1, 2, 3] do
      for q in (W.tr[p]!)[e]! do
        if e != s then
          into := into.insert q ((into.getD q #[]).push (p, e))
          outof := outof.insert p ((outof.getD p #[]).push (e, q))
  let B := Nat.log2 N + 1
  if let some ht := hints then
    let (hA, hC, hV, hB) ← parseHints ht C.size
    unless hA.size == A.size && hC.size == C.size do throw "hints do not fit the certificate"
    let groups := (gm.toArray.qsort (fun a b => a.1 < b.1))
    let mut We := #[]
    for p in [0:W.n] do
      for e in [1, 2, 3] do
        for q in (W.tr[p]!)[e]! do We := We.push (p, col e, q)
    return ⟨B, C, hC, hV, hB, A, hA, groups, s, W, G, #[Dd s, Dd br[0]!, Dd br[1]!], We⟩
  let hA ← A.mapM (fun (p, q, R) => domC p q R)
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
        let Rr := union (comp (comp (Dd x) R) (Dd y)) (comp (comp (Dd (oth x)) R) (Dd (oth y)))
        hb := hb.push (p0, col x, col y, p3, ← domA p0 p3 Rr)
    hC := hC.push hc; hV := hV.push hv; hB := hB.push hb
  let groups := (gm.toArray.qsort (fun a b => a.1 < b.1))
  let mut We := #[]
  for p in [0:W.n] do
    for e in [1, 2, 3] do
      for q in (W.tr[p]!)[e]! do We := We.push (p, col e, q)
  pure ⟨B, C, hC, hV, hB, A, hA, groups, s, W, G, #[Dd s, Dd br[0]!, Dd br[1]!], We⟩

/-! ### Python text (for the byte diff only) -/
def L (v : Nat) : String := s!"(nat_lit {v})"
def LL (xs : Array Nat) : String := "[" ++ ", ".intercalate (xs.toList.map L) ++ "]"
def hx (v : Nat) : String := s!"(nat_lit 0x{String.ofList (Nat.toDigits 16 v)})"
def pk (B : Nat) (xs : Array Nat) : Nat := (xs.zipIdx).foldl (fun a (x, t) => a + (x <<< (B * t))) 0
def leafcols (B m : Nat) : String :=
  let b := bitsOf m
  if b.size ≤ 3 then LL b else s!"(unpk {L B} {L b.size} {hx (pk B b)})"
partial def stGo (B : Nat) (it : Array (Nat × Nat)) (lo hi : Nat) : String :=
  if hi - lo == 0 then ".nil" else if hi - lo == 1 then s!"(.leaf {L it[lo]!.1} {leafcols B it[lo]!.2})"
  else let mid := (lo + hi) / 2
    s!"(.node {L it[mid]!.1} {stGo B it lo mid} {stGo B it mid hi})"
def stTxt (B : Nat) (R : Rel) : String := let it := rowsSorted R; stGo B it 0 it.size
def colN (c : Nat) : String := if c == 1 then "c1" else if c == 2 then "c2" else "c3"

def text (o : Out) : String := Id.run do
  let mut s := ""
  for n in [0:o.C.size] do
    let (p, q, R) := o.C[n]!
    let hv := ", ".intercalate (o.hV[n]!.toList.map fun (r, h) => s!"unpkH {L o.B} {L r} {hx h}")
    let hb := ", ".intercalate (o.hB[n]!.toList.map fun (a, x, y, b, i) =>
      s!"({L a}, {colN x}, {colN y}, {L b}, {L i})")
    s := s ++ s!"noncomputable def s{n} : CItem := ⟨{L p}, {L q}, {stTxt o.B R}, {LL o.hC[n]!}, [{hv}], [{hb}]⟩\n"
  for (p, ids) in o.groups do
    let al := ids.map fun n => let (_, r, R) := o.A[n]!; s!"⟨{L r}, {stTxt o.B R}, {L o.hA[n]!}⟩"
    let nch := max 1 ((al.size + 39) / 40)
    for i in [0:nch] do
      let body := ", ".intercalate (al.extract (40*i) (40*i+40)).toList
      s := s ++ s!"noncomputable def g{p}_{i} : List AItem := [{body}]\n"
  return s

/-! ### Expressions -/
def natT : Expr := mkConst `Nat
def lit (n : Nat) : Expr := mkRawNatLit n
def listE (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst `List.cons [Level.zero]) ty x acc) (mkApp (mkConst `List.nil [Level.zero]) ty)
def listN (xs : Array Nat) : Expr := listE natT (xs.map lit)
def pairE (α β a b : Expr) : Expr := mkApp4 (mkConst `Prod.mk [Level.zero, Level.zero]) α β a b
def prodT (α β : Expr) : Expr := mkApp2 (mkConst `Prod [Level.zero, Level.zero]) α β
def colE (c : Nat) : Expr :=
  mkConst (if c == 1 then `FourColor.Color.c1 else if c == 2 then `FourColor.Color.c2 else `FourColor.Color.c3)
def leafE (B m : Nat) : Expr :=
  let b := bitsOf m
  if b.size ≤ 3 then listN b else mkApp3 (mkConst `FourColor.Sym.unpk) (lit B) (lit b.size) (lit (pk B b))
partial def stE (B : Nat) (it : Array (Nat × Nat)) (lo hi : Nat) : Expr :=
  if hi - lo == 0 then mkConst `FourColor.Sym.Sparse.ST.nil
  else if hi - lo == 1 then mkApp2 (mkConst `FourColor.Sym.Sparse.ST.leaf) (lit it[lo]!.1) (leafE B it[lo]!.2)
  else let mid := (lo + hi) / 2
    mkApp3 (mkConst `FourColor.Sym.Sparse.ST.node) (lit it[mid]!.1) (stE B it lo mid) (stE B it mid hi)
def relE (B : Nat) (R : Rel) : Expr := let it := rowsSorted R; stE B it 0 it.size
def colT : Expr := mkConst `FourColor.Color
def hbT : Expr := prodT natT (prodT colT (prodT colT (prodT natT natT)))
def hbE : Nat × Nat × Nat × Nat × Nat → Expr
  | (a, x, y, b, i) => pairE natT (prodT colT (prodT colT (prodT natT natT))) (lit a)
      (pairE colT (prodT colT (prodT natT natT)) (colE x)
        (pairE colT (prodT natT natT) (colE y) (pairE natT natT (lit b) (lit i))))
def LLN : Expr := mkApp (mkConst `List [Level.zero]) natT
def LLLN : Expr := mkApp (mkConst `List [Level.zero]) LLN
def citemE (o : Out) (n : Nat) : Expr :=
  let (p, q, R) := o.C[n]!
  mkAppN (mkConst `FourColor.Sym.Sparse.CItem.mk) #[lit p, lit q, relE o.B R, listN o.hC[n]!,
    listE LLLN (o.hV[n]!.map fun (r, h) => mkApp3 (mkConst `FourColor.Sym.unpkH) (lit o.B) (lit r) (lit h)),
    listE hbT (o.hB[n]!.map hbE)]
def aitemE (o : Out) (n : Nat) : Expr :=
  let (_, r, R) := o.A[n]!
  mkApp3 (mkConst `FourColor.Sym.Sparse.AItem.mk) (lit r) (relE o.B R) (lit o.hA[n]!)

def addDef (nm : Name) (ty val : Expr) : CoreM Unit := do
  let dv : DefinitionVal := { name := nm, levelParams := [], type := ty, value := val, hints := .regular 1, safety := .safe }
  addDecl (.defnDecl dv)
  -- like `noncomputable def`: never compiled, only reduced by the kernel
  modifyEnv (fun env => addNoncomputable env nm)

def addAll (o : Out) (ns : Name) : CoreM Unit := do
  for n in [0:o.C.size] do
    addDef (ns ++ Name.mkSimple s!"s{n}") (mkConst `FourColor.Sym.Sparse.CItem) (citemE o n)
  let aT := mkApp (mkConst `List [Level.zero]) (mkConst `FourColor.Sym.Sparse.AItem)
  for (p, ids) in o.groups do
    let nch := max 1 ((ids.size + 39) / 40)
    for i in [0:nch] do
      addDef (ns ++ Name.mkSimple s!"g{p}_{i}") aT
        (listE (mkConst `FourColor.Sym.Sparse.AItem) ((ids.extract (40*i) (40*i+40)).map (aitemE o)))

syntax (name := genSparse) "gen_sparse_in " str str str : command
@[command_elab genSparse] def elabGenSparse : CommandElab := fun stx => do
  let t0 ← IO.monoMsNow
  let inTxt ← IO.FS.readFile stx[1].isStrLit?.get!
  let cTxt ← IO.FS.readFile stx[2].isStrLit?.get!
  let o ← match compute inTxt cTxt with
    | .ok o => pure o | .error e => throwError e
  let t1 ← IO.monoMsNow
  let txtPath := stx[3].isStrLit?.get!
  if txtPath != "" then IO.FS.writeFile txtPath (text o)
  let t2 ← IO.monoMsNow
  let ns ← getCurrNamespace
  liftCoreM do
    for n in [0:o.C.size] do
      addDef (ns ++ Name.mkSimple s!"s{n}") (mkConst `FourColor.Sym.Sparse.CItem) (citemE o n)
    let aT := mkApp (mkConst `List [Level.zero]) (mkConst `FourColor.Sym.Sparse.AItem)
    for (p, ids) in o.groups do
      let nch := max 1 ((ids.size + 39) / 40)
      for i in [0:nch] do
        addDef (ns ++ Name.mkSimple s!"g{p}_{i}") aT
          (listE (mkConst `FourColor.Sym.Sparse.AItem) ((ids.extract (40*i) (40*i+40)).map (aitemE o)))
  let t3 ← IO.monoMsNow
  logInfo m!"gen_sparse_in: {o.C.size} closed summaries, {o.A.size} atoms; compute {t1-t0} ms, text {t2-t1} ms, add+kernel-typecheck {t3-t2} ms"

end GenCore
