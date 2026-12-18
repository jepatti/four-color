import GenFiles
import GenKempeT
/-! Tagged Kempe steps, generated in Lean (no input files).

* tagged color automata (`TA`): letters = (color 0..3, tag); built by BFS from a step function on `Nat` keys;
* `traceT`: the tagged trace automaton of a color automaton (letters 1..6 = color change + 3 * tag of the new
  position; normalised to position 0 = color 0, untagged; the closing letter is untagged), with a LABEL
  `(color-automaton key, current color)` on each trace state, for the kernel's label checks (`SymT.TraceLink`);
* `computeT`: the hints of `GenCore.compute` for tagged letters; `filesT`: module text for the tagged checker
  `SymT.SparseT`.

Everything here is untrusted: the kernel checks the certificate and the labels. -/
namespace GenT
open Lean Elab Command GenCore

/-! ### Tagged color automata -/

/-- a tagged color automaton on `Nat` keys: `tr[i][c + 4 * t]` -/
structure TA where
  n : Nat
  start : Array Nat
  acc : Array Bool
  tr : Array (Array (Array Nat))
  keys : Array Nat

/-- BFS from `start`; `trim` drops the states that reach no accepting state -/
def buildTA (start : Array Nat) (step : Nat → Nat → Bool → Array Nat) (acc : Nat → Bool) (trim : Bool) : TA := Id.run do
  let mut ids : Std.HashMap Nat Nat := {}
  let mut order : Array Nat := #[]
  for s in start do
    if !ids.contains s then ids := ids.insert s order.size; order := order.push s
  let mut tr : Array (Array (Array Nat)) := #[]
  let mut i := 0
  while i < order.size do
    let s := order[i]!
    let mut row : Array (Array Nat) := #[]
    for a in [0:8] do
      let mut out : Array Nat := #[]
      for t in step s (a % 4) (a / 4 == 1) do
        if !ids.contains t then ids := ids.insert t order.size; order := order.push t
        let j := ids.getD t 0
        if !out.contains j then out := out.push j
      row := row.push (out.qsort (· < ·))
    tr := tr.push row
    i := i + 1
  let n := order.size
  let accA := order.map acc
  let st := start.map (ids.getD · 0)
  if !trim then return ⟨n, st, accA, tr, order⟩
  let mut rev : Array (Array Nat) := Array.replicate n #[]
  for i0 in [0:n] do
    for a in [0:8] do
      for j in tr[i0]![a]! do rev := rev.modify j (·.push i0)
  let mut good : Array Bool := accA
  let mut todo : Array Nat := (Array.range n).filter (accA[·]!)
  while !todo.isEmpty do
    let j := todo.back!; todo := todo.pop
    for i1 in rev[j]! do
      if !good[i1]! then good := good.set! i1 true; todo := todo.push i1
  let keep := (Array.range n).filter (good[·]!)
  let mut nw : Array (Option Nat) := Array.replicate n none
  for k in [0:keep.size] do nw := nw.set! keep[k]! (some k)
  let tr2 := keep.map fun o => tr[o]!.map fun l => l.filterMap (nw[·]!)
  return ⟨keep.size, st.filterMap (nw[·]!), keep.map (accA[·]!), tr2, keep.map (order[·]!)⟩

/-- a tagged trace automaton; `lab[i] = (color-automaton key, color)`; the final state's label is `(0, 0)` -/
structure TrT where
  n : Nat
  start : Array Nat
  fin : Nat
  tr : Array (Array (Array Nat))   -- tr[i][e], e = 1..6
  lab : Array (Nat × Nat)

def traceT (V : TA) : TrT := Id.run do
  let mut ids : Std.HashMap Nat Nat := {}     -- key v * 4 + c ↦ id; FIN = special
  let mut names : Array (Option (Nat × Nat)) := #[]
  let mut start : Array Nat := #[]
  for s in V.start do
    for v in V.tr[s]![0]! do
      let k := v * 4
      if !ids.contains k then ids := ids.insert k names.size; names := names.push (some (v, 0))
      start := start.push (ids.getD k 0)
  let FIN := names.size
  names := names.push none
  let mut tr : Array (Array (Array Nat)) := #[]
  let mut i := 0
  while i < names.size do
    let mut row : Array (Array Nat) := Array.replicate 7 #[]
    match names[i]! with
    | none => pure ()
    | some (v, c) =>
      for e in [1:4] do
        let c2 := c ^^^ e
        for t in [0:2] do
          for v2 in V.tr[v]![c2 + 4 * t]! do
            let k := v2 * 4 + c2
            if !ids.contains k then ids := ids.insert k names.size; names := names.push (some (v2, c2))
            row := row.modify (e + 3 * t) (·.push (ids.getD k 0))
        if e == c && V.acc[v]! then row := row.modify e (·.push FIN)
    tr := tr.push row
    i := i + 1
  let lab := names.map fun o => match o with | some (v, c) => (V.keys[v]!, c) | none => (0, 0)
  return ⟨names.size, start, FIN, tr, lab⟩

def serT (t : TrT) : String := Id.run do
  let mut lines : Array String := #[]
  for i in [0:t.n] do
    for e in [1:7] do
      for j in t.tr[i]![e]! do lines := lines.push s!"{i} {e} {j}"
  return s!"{t.n} {t.start.size} {t.fin} {lines.size}\n{" ".intercalate (t.start.toList.map toString)}\n" ++
    "\n".intercalate lines.toList ++ "\n"

/-- the solver's input text for one step (skip letter `s`) -/
def stepIn (s : Nat) (W G : TrT) : String := s!"{s}\n" ++ serT W ++ serT G

/-! ### Hints (tagged `GenCore.compute`) -/

structure Aut where
  n : Nat
  start : Array Nat
  fin : Nat
  tr : Array (Array (Array Nat))

def readAut (tk : Array Nat) (pos : Nat) : Aut × Nat := Id.run do
  let n := tk[pos]!; let ns := tk[pos+1]!; let fin := tk[pos+2]!; let nt := tk[pos+3]!
  let mut p := pos + 4
  let start := (tk.extract p (p + ns)); p := p + ns
  let mut tr : Array (Array (Array Nat)) := Array.replicate n (Array.replicate 7 #[])
  for _ in [0:nt] do
    let a := tk[p]!; let e := tk[p+1]!; let q := tk[p+2]!; p := p + 3
    tr := tr.modify a (fun r => r.modify e (fun l => if l.contains q then l else l.push q))
  tr := tr.map (fun r => r.map (fun l => l.qsort (· < ·)))
  return (⟨n, start, fin, tr⟩, p)

/-- the computed content of one tagged step; letters are stored as `color index (1..3) + 4 * tag` -/
structure Out where
  B : Nat
  C : Array (Nat × Nat × Rel)
  hC : Array (Array Nat)
  hV : Array (Array (Nat × Nat))
  hB : Array (Array (Nat × Nat × Nat × Nat × Nat))
  A : Array (Nat × Nat × Rel)
  hA : Array Nat
  groups : Array (Nat × Array Nat)
  s : Nat
  W : Aut
  G : Aut
  Dl : Array Rel                  -- index = color index + 4 * tag (1..3, 5..7)
  We : Array (Nat × Nat × Nat)

def compute (inTxt cTxt : String) : Except String Out := do
  let tk := nums inTxt
  let s := tk[0]!
  let (W, p1) := readAut tk 1
  let (G, _) := readAut tk p1
  let N := G.n
  let lines := (cTxt.splitOn "\n").filter (· ≠ "")
  let hd := nums lines[0]!
  unless hd[0]! == s && hd[1]! == W.n && hd[2]! == N do throw "certificate header mismatch"
  let br := #[1, 2, 3].filter (· ≠ s)
  let ty := fun (e : Nat) => (e - 1) % 3 + 1
  let tg := fun (e : Nat) => (e - 1) / 3
  let col : Nat → Nat := fun e => (if ty e == s then 1 else if ty e == br[0]! then 2 else 3) + 4 * tg e
  let oth := fun (e : Nat) => (if ty e == br[0]! then br[1]! else br[0]!) + 3 * tg e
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
  let Ds : Array Rel := #[{}] ++ (Array.range 6).map (fun k => D (k + 1))
  let Dd : Nat → Rel := fun e => Ds[e]!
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
  let mut into : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut outof : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for p in [0:W.n] do
    for e in [1:7] do
      for q in (W.tr[p]!)[e]! do
        if ty e != s then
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
        let Rr := union (comp (comp (Dd x) R) (Dd y)) (comp (comp (Dd (oth x)) R) (Dd (oth y)))
        hb := hb.push (p0, col x, col y, p3, ← domA p0 p3 Rr)
    hC := hC.push hc; hV := hV.push hv; hB := hB.push hb
  let groups := (gm.toArray.qsort (fun a b => a.1 < b.1))
  let mut We := #[]
  for p in [0:W.n] do
    for e in [1:7] do
      for q in (W.tr[p]!)[e]! do We := We.push (p, col e, q)
  -- D indexed by stored letter code (color index + 4 * tag)
  let mut Dl : Array Rel := Array.replicate 8 {}
  for e in [1:7] do Dl := Dl.set! (col e) (Dd e)
  pure ⟨B, C, hC, hV, hB, A, hA, groups, s, W, G, Dl, We⟩

/-! ### Expressions and text -/

def tlN (c : Nat) : String := s!"({colN (c % 4)}, {if c / 4 == 1 then "true" else "false"})"
def boolE (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)
def boolT : Expr := mkConst ``Bool
def tlT : Expr := prodT colT boolT
def tlE (c : Nat) : Expr := pairE colT boolT (colE (c % 4)) (boolE (c / 4 == 1))
def hbT : Expr := prodT natT (prodT tlT (prodT tlT (prodT natT natT)))
def hbE : Nat × Nat × Nat × Nat × Nat → Expr
  | (a, x, y, b, i) => pairE natT (prodT tlT (prodT tlT (prodT natT natT))) (lit a)
      (pairE tlT (prodT tlT (prodT natT natT)) (tlE x)
        (pairE tlT (prodT natT natT) (tlE y) (pairE natT natT (lit b) (lit i))))
def citemE (o : Out) (n : Nat) : Expr :=
  let (p, q, R) := o.C[n]!
  mkAppN (mkConst `FourColor.SymT.CItemT.mk) #[lit p, lit q, relE o.B R, listN o.hC[n]!,
    listE LLLN (o.hV[n]!.map fun (r, h) => mkApp3 (mkConst `FourColor.Sym.unpkH) (lit o.B) (lit r) (lit h)),
    listE hbT (o.hB[n]!.map hbE)]
def aitemE (o : Out) (n : Nat) : Expr :=
  let (_, r, R) := o.A[n]!
  mkApp3 (mkConst `FourColor.Sym.Sparse.AItem.mk) (lit r) (relE o.B R) (lit o.hA[n]!)

def addAll (o : Out) (ns : Name) : CoreM Unit := do
  for n in [0:o.C.size] do
    addDef (ns ++ Name.mkSimple s!"s{n}") (mkConst `FourColor.SymT.CItemT) (citemE o n)
  let aT := mkApp (mkConst `List [Level.zero]) (mkConst `FourColor.Sym.Sparse.AItem)
  for (p, ids) in o.groups do
    let nch := max 1 ((ids.size + 39) / 40)
    for i in [0:nch] do
      addDef (ns ++ Name.mkSimple s!"g{p}_{i}") aT
        (listE (mkConst `FourColor.Sym.Sparse.AItem) ((ids.extract (40*i) (40*i+40)).map (aitemE o)))

/-- atom group names per start state, and source sizes (as in `GenCore.itemsG`) -/
def groupNames (o : Out) : Array (Nat × String × Nat) := Id.run do
  let mut gn := #[]
  for (p, ids) in o.groups do
    let nch := max 1 ((ids.size + 39) / 40)
    let nm := (Array.range nch).map (s!"g{p}_{·}")
    -- weight: one unit per atom row, as a size proxy
    let sz := ids.foldl (fun a n => a + 60 + 40 * (o.A[n]!.2.2.size)) 0
    gn := gn.push (p, " ++ ".intercalate nm.toList, sz)
  return gn

/-- CT tree over closed summaries (tagged) -/
structure CTB where
  defs : Array String := #[]
  small : Array String := #[]
  big : Array (String × String × String) := #[]
partial def ctBuild (idx : Array Nat) (d r : Nat) (st : CTB) : String × CTB :=
  let nm := s!"t{d}_{r}"
  if idx.size ≤ 8 then
    let e := ctExpr idx
    (nm, { st with defs := st.defs.push s!"def {nm} : CTT := {((e.drop 1).dropEnd 1).toString}", small := st.small.push nm })
  else
    let ev := (idx.zipIdx.filter (·.2 % 2 == 0)).map (·.1); let od := (idx.zipIdx.filter (·.2 % 2 == 1)).map (·.1)
    let (l, st) := ctBuild ev (d + 1) r st
    let (rr, st) := ctBuild od (d + 1) (r + 2 ^ d) st
    (nm, { st with defs := st.defs.push s!"def {nm} : CTT := .node {l} {rr}", big := st.big.push (nm, l, rr) })

structure Files where
  treeBody : String
  jobs : Array String
  np : Nat
  finalBody : String

def files (o : Out) (np0 : Nat) : Files := Id.run do
  let gn := groupNames o
  let ctb := (ctBuild (Array.range o.C.size) 0 0 {})
  let top := ctb.1; let cb := ctb.2
  let wedges := o.We.map fun (p, c, q) => s!"({p}, {tlN c}, {q})"
  let Wt := ltree "W" wedges (wedges.map fun _ => 1) "TEdges" 64
  let St := ltree "S" (gn.map fun (p, nm, _) => s!"({p}, {nm})") (gn.map (·.2.2)) "AStore" (CHB / 2)
  let NL := "\n"
  let dname := fun (c : Nat) => s!"D{c % 4}{if c / 4 == 1 then "t" else "f"}"
  let codes := #[1, 2, 3, 5, 6, 7]
  let body := s!"{NL.intercalate Wt.defs.toList}
def W : TEdges := {Wt.top}
{NL.intercalate (codes.toList.map fun c => s!"def {dname c} : ST := {stTxt o.B o.Dl[c]!}")}
def G : GT
{NL.intercalate (codes.toList.map fun c => s!"  | {(((tlN c).drop 1).dropEnd 1).toString} => {dname c}")}
  | c0, _ => .nil
def Ws : List ℕ := {pyList (sortNat o.W.start)}
def Gs : List ℕ := {pyList (sortNat o.G.start)}
{NL.intercalate St.defs.toList}
def atm : AStore := {St.top}
{NL.intercalate cb.defs.toList}
def T : CTT := {top}
noncomputable abbrev ck : CItemT → Bool := ckItemT W G T atm Ws {o.W.fin} Gs {o.G.fin}
def fA : ℕ × TL × ℕ → Bool := fun e => !isC1 e.2.1.1 || Sparse.domA atm e.1 e.2.2 (G c1 e.2.1.2).look
def fE : ℕ × TL × ℕ → Bool := ckET W G atm
def fD : ℕ × List AItem → Bool := fun g => g.2.all fun a =>
    Nat.beq (T.get a.h).p g.1 && (Nat.beq (T.get a.h).q a.r && sub (T.get a.h).rel a.rel)
"
  let body := body.replace "\ndef " "\nnoncomputable def "
  let mut jobs := cb.small.map fun nm => s!"theorem k_{nm} : {nm}.all ck = true := by decide +kernel\n"
  jobs := jobs ++ Wt.leaves.map fun nm =>
    s!"theorem kA_{nm} : {nm}.all fA = true := by decide +kernel\ntheorem kE_{nm} : {nm}.all fE = true := by decide +kernel\n"
  jobs := jobs ++ St.leaves.map fun nm => s!"theorem kD_{nm} : {nm}.all fD = true := by decide +kernel\n"
  let np := if np0 == 0 then max 2 ((jobs.size + 129) / 130) else np0
  let fin := String.join (cb.big.toList.map fun (nm, l, rr) => s!"theorem k_{nm} : {nm}.all ck = true := CTT.all_node k_{l} k_{rr}\n") ++
    String.join (Wt.inner.toList.map fun (nm, a, b) =>
      s!"theorem kA_{nm} : {nm}.all fA = true := all_app kA_{a} kA_{b}\ntheorem kE_{nm} : {nm}.all fE = true := all_app kE_{a} kE_{b}\n") ++
    String.join (St.inner.toList.map fun (nm, a, b) => s!"theorem kD_{nm} : {nm}.all fD = true := all_app kD_{a} kD_{b}\n") ++
    s!"theorem check : CheckT W G Ws {o.W.fin} Gs {o.G.fin} T atm where
  h0 := by decide +kernel
  h1 := kA_{Wt.top}
  h2 := kE_{Wt.top}
  h3 := k_{top}
  h4 := kD_{St.top}
/-- One tagged Kempe step for the whole family, every length. -/
theorem step \{ls : List TL} \{p : ℕ} (hp : p ∈ Ws) (hr : RunT W p ls {o.W.fin}) \{w : Chromogram}
    (hm : matchg [] (ls.map Prod.fst) w) :
    ∃ ls' : List TL, matchg [] (ls'.map Prod.fst) w ∧ ls'.map Prod.snd = ls.map Prod.snd ∧
      ∃ i ∈ Gs, RunGT G i ls' {o.G.fin} :=
  cert_soundT check hp hr hm
"
  return ⟨body, jobs, np, fin⟩

def partJobs (f : Files) (k : Nat) : String :=
  String.join ((f.jobs.zipIdx.filter (·.2 % f.np == k)).toList.map (·.1))

end GenT
