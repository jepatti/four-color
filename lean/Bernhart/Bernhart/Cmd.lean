module

public import Bernhart.Class
public import KempeSearch.TwoRuns
public meta import Bernhart.Step
public meta import KempeSearch.Plan
public meta import KempeSearch.Trim
public meta import KempeSearch.TwoRuns
public meta import Lean.Elab.Command

/-!
# The commands that write down the certificates

`F` is a list of classes, a `KempeSearch.Fam`. `class_tables F` defines the automata `A0`, `A1`, … of its classes; `class_step F i` searches for the
Kempe step of class `i` and proves `cert i : AStep …`; `class_cover F K` proves that `K` is won if the classes are; `class_all F K` joins everything to
`won : KL K`. The kernel checks every table, so nothing in this file is trusted.
-/

public meta section

namespace Bernhart.Cmd
open Lean Elab Command KempeSearch KempeSearch.Plan

/-! ### Tables as expressions -/

def natT : Expr := mkConst ``Nat
def boolT : Expr := mkConst ``Bool
def colT : Expr := mkConst ``Fam.Color
def nat (n : Nat) : Expr := mkRawNatLit n
def col (c : Nat) : Expr := mkConst (#[``Fam.Color.c0, ``Fam.Color.c1, ``Fam.Color.c2, ``Fam.Color.c3][c]!)
def bool (b : Bool) : Expr := mkConst (if b then ``true else ``false)
def pairT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
def pair (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
def listT (a : Expr) : Expr := mkApp (mkConst ``List [0]) a
def nil (a : Expr) : Expr := mkApp (mkConst ``List.nil [0]) a
def cons (a x l : Expr) : Expr := mkApp3 (mkConst ``List.cons [0]) a x l
def list (a : Expr) (l : Array Expr) : Expr := l.foldr (cons a) (nil a)
def natsT : Expr := listT natT
def nats (l : Array Nat) : Expr := list natT (l.map nat)
def nnT : Expr := pairT natT natT
def nns (l : Array (Nat × Nat)) : Expr := list nnT (l.map fun (a, b) => pair natT natT (nat a) (nat b))
def condE (a b x y : Expr) : Expr := mkApp4 (mkConst ``cond [1]) a b x y
def eqTrue (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) boolT e (bool true)
def isTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) boolT (bool true)

/-- lookup tables: the entry `k` is found by the binary digits of `k`, last digit first -/
partial def tr (v : Nat → Nat) (n : Nat) (off stp : Nat := 0) : Expr :=
  if stp ≥ n then mkApp (mkConst ``TR.leaf) (nat (if off < n then v off else 0))
  else mkApp2 (mkConst ``TR.node) (tr v n off (max 1 (2 * stp))) (tr v n (off + stp) (2 * stp))
def trOf (l : Array Nat) : Expr := tr (l[·]!) l.size 0 1
/-- the same for few entries with large numbers -/
partial def trS (v : Std.HashMap Nat Nat) (xs : Array Nat) (stp : Nat := 1) : Expr :=
  if xs.size == 0 then mkApp (mkConst ``TR.leaf) (nat 0)
  else if stp ≥ 65536 then mkApp (mkConst ``TR.leaf) (nat (v.getD xs[0]! 0))
  else mkApp2 (mkConst ``TR.node) (trS v (xs.filter fun x => x / stp % 2 == 0) (2 * stp)) (trS v (xs.filter fun x => x / stp % 2 == 1) (2 * stp))
partial def lt (v : Array (Array (Nat × Nat))) (off : Nat := 0) (stp : Nat := 1) : Expr :=
  if stp ≥ v.size then mkApp (mkConst ``LT.leaf) (nns (v[off]?.getD #[]))
  else mkApp2 (mkConst ``LT.node) (lt v off (2 * stp)) (lt v (off + stp) (2 * stp))

/-- the rows of a relation as a search tree -/
partial def st (rows : Array (Nat × Array Nat)) (lo hi : Nat) : Expr :=
  if hi ≤ lo then mkConst ``Fam.Sym.ST.nil else if hi == lo + 1 then mkApp2 (mkConst ``Fam.Sym.ST.leaf) (nat rows[lo]!.1) (nats rows[lo]!.2) else
    let m := (lo + hi) / 2
    mkApp3 (mkConst ``Fam.Sym.ST.node) (nat rows[m]!.1) (st rows lo m) (st rows m hi)
def relE (R : Mat) : Expr :=
  let rows := (R.bs.mapIdx fun i l => (i, l)).filter (·.2.size > 0); st rows 0 rows.size

/-! ### Declarations -/

def here (s : String) : CommandElabM Name := return (← getCurrNamespace) ++ s.toName
/-- `n := v`, never compiled; `out`: other files see the value -/
def define (s : String) (ty v : Expr) (out : Bool := false) : CommandElabM Unit := do
  let n ← here s
  liftCoreM <| addDecl (forceExpose := out) (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .regular 1, safety := .safe })
  modifyEnv (addNoncomputable · n)
def prove (s : String) (ty pf : Expr) : CommandElabM Unit := do
  liftCoreM <| addDecl (.thmDecl { name := ← here s, levelParams := [], type := ty, value := pf })
/-- `lhs = true`, evaluated once by the kernel -/
def check (s : String) (lhs : Expr) : CommandElabM Unit := prove s (eqTrue lhs) isTrue

unsafe def valueU (α : Type) (ty : Name) (n : Name) : CommandElabM α := liftCoreM <| evalConstCheck α ty n
@[implemented_by valueU] opaque value (α : Type) (ty : Name) (n : Name) : CommandElabM α

def getFam (s : Syntax) : CommandElabM Fam := do value Fam ``KempeSearch.Fam (← liftCoreM <| realizeGlobalConstNoOverload s)
/-- the namespace of the tables of a list of classes -/
def famNs (s : Syntax) : CommandElabM Name := do
  return `Bernhart ++ (← liftCoreM <| realizeGlobalConstNoOverload s).componentsRev.head!
def autoE (ns : Name) (i : Nat) : Expr := mkConst (ns ++ s!"A{i}".toName)
def renE (p : Nat) : Expr := mkConst (#[``Fam.Ren.same, ``Fam.Ren.swap23, ``Fam.Ren.swap12, ``Fam.Ren.rot, ``Fam.Ren.tor, ``Fam.Ren.swap13][p]!)
def cpT : Expr := mkConst ``Cp
def cpE (ns : Name) (lands : Array Nat) (x : Cmp) : Expr := pair (mkConst ``Fam.Ren) (mkConst ``Auto) (renE x.ren) (autoE ns lands[x.cls]!)

/-- `class_tables F`: the automata `A0`, `A1`, … of the classes in `F` -/
elab "class_tables " F:ident : command => do
  let mut i := 0
  for c in ← getFam F do
    let A := Cls.ofRaw c.raw; let mut acc := 0
    for k in [0:A.n] do if A.acc[k]! then acc := acc ||| (1 <<< k)
    define s!"T{i}" (mkConst ``LT) (lt A.out) true
    define s!"A{i}" (mkConst ``Auto) (mkApp2 (mkConst ``tabA) (mkConst (← here s!"T{i}")) (nat acc)) true
    i := i + 1

/-! ### One step -/

def entT (K : Expr) : Expr := mkApp (mkConst ``Ent) K
def factT : Expr := pairT natT (pairT natsT natsT)
def fact (f : Fact) : Expr := pair natT (pairT natsT natsT) (nat f.1) (pair natsT natsT (nats f.2.1) (nats f.2.2))
def facts (l : Array Fact) : Expr := list factT (l.map fact)
def edgeT : Expr := pairT natT (pairT (pairT colT boolT) natT)
def letter (c : Nat) : Expr := pair colT boolT (col (c % 4)) (bool (c ≥ 4))
def edge (e : Nat × Nat × Nat) : Expr :=
  pair natT (pairT (pairT colT boolT) natT) (nat e.1) (pair (pairT colT boolT) natT (letter e.2.1) (nat e.2.2))

/-- a function of a color and a tag, given by its values at the letters `c + 4 t` -/
def byLetter (ty : Expr) (v : Nat → Expr) : Expr :=
  let row := fun (o : Nat) => mkAppN (mkConst ``Fam.Color.casesOn [1]) #[.lam `x colT ty .default, .bvar 1, v o, v (o + 1), v (o + 2), v (o + 3)]
  .lam `c colT (.lam `t boolT (condE ty (.bvar 0) (row 4) (row 0)) .default) .default

/-- the tables of the relations and the configuration `K` -/
def litTables (P : Plan) : CommandElabM Unit := do
  let ones := fun (n m : Nat) => (Array.range m).foldl (fun a i => a ||| (1 <<< (i * n))) 0
  let t := mkConst ``TR
  define "tR" t (trOf (P.R.map (·.num)))
  define "tC" t (trOf P.C)
  define "tRA" t (trOf (P.RA.map (·.num)))
  define "tA" t (trOf P.A)
  define "tXS" t (trOf P.XS)
  for k in [1, 2, 3, 5, 6, 7] do define s!"gm{k}" natT (nat P.gm[k]!.num); define s!"D{k}" (mkConst ``Fam.Sym.ST) (relE P.gm[k]!)
  let ns ← getCurrNamespace; let c := fun (s : String) => mkConst (ns ++ s.toName)
  let WB := BC.map fun c => (P.We.filter (·.2.1 == c)).map fun (p, _, q) => (p, q)
  define "K" (mkConst ``Cfg) (mkAppN (mkConst ``Cfg.mk)
    #[nat P.N, nat (ones P.N P.N), nat ((1 <<< P.N) - 1), nat P.M, nat ((1 <<< P.M) - 1), nat P.R.size, nat P.RA.size,
      c "tR", c "tC", c "tRA", c "tA", c "tXS", byLetter natT (fun k => if k % 4 == 0 then nat 0 else c s!"gm{k}"), nat (ones P.M P.M),
      list (listT nnT) (WB.map nns), nats (WB.map fun l => l.foldl (fun a (p, q) => a ||| (1 <<< (q * P.M + p))) 0), nats (Array.range P.M)])
  for x in [0:P.R.size] do
    define s!"E{x}" (entT (c "K")) (mkAppN (mkConst ``Ent.mk) #[c "K", nat x, nat P.R[x]!.num, nat P.C[x]!, isTrue, isTrue])
  define "je" (listT (listT factT)) (list (listT factT) (P.je.map facts))
  define "js" (.forallE `t boolT natsT .default) (.lam `t boolT (condE natsT (.bvar 0) (nats P.js[1]!) (nats P.js[0]!)) .default)
  define "W" (mkConst ``TEdges) (list edgeT (P.We.map edge))
  define "G" (mkConst ``GT) (byLetter (mkConst ``Fam.Sym.ST) fun k => if k % 4 == 0 then mkConst ``Fam.Sym.ST.nil else c s!"D{k}")
  define "Ws" natsT (nats P.Ws); define "Gs" natsT (nats P.Gs); define "Wf" natT (nat P.Wf); define "Gf" natT (nat P.Gf)

/-- the brackets round summary `x` -/
def bracket (P : Plan) (x : Nat) : Expr :=
  let (kx, jl) := P.rb[x]!
  mkApp4 (mkConst ``RB.mk) (nat x) (list natsT (kx.map nats)) (list (listT factT) (jl.map facts))
    (nats ((Array.range P.M).filter fun q => (P.C[x]! >>> (q * P.M)) &&& ((1 <<< P.M) - 1) != 0))

set_option hygiene false

/-- the lists `As`, `Rs` with their checks: each atom and each summary is one declaration, the compositions of an atom are cut into runs -/
def litBlocks (P : Plan) (gz : Nat) : CommandElabM Unit := do
  let ns ← getCurrNamespace; let c := fun (s : String) => mkConst (ns ++ s.toName); let K := c "K"; let en := fun (x : Nat) => c s!"E{x}"
  let mut l := nil (mkConst ``RB); let mut pf := mkApp (mkConst ``allR_nil) K
  for x in (Array.range P.rb.size).reverse do
    define s!"r{x}" (mkConst ``RB) (bracket P x)
    check s!"hr{x}" (mkApp2 (mkConst ``ckR) K (c s!"r{x}"))
    pf := mkAppN (mkConst ``allR_cons) #[K, c s!"r{x}", l, c s!"hr{x}", pf]; l := cons (mkConst ``RB) (c s!"r{x}") l
  define "Rs" (listT (mkConst ``RB)) l
  prove "hR" (mkApp2 (mkConst ``AllR) K (c "Rs")) pf
  let nn := P.N * P.N; let rows := P.N * gz
  define "cb" natT (nat ((Array.range rows).foldl (fun a i => a ||| (1 <<< (i * P.N))) 0))
  define "nn" natT (nat nn); define "rows" natT (nat rows); let kn := mkApp (mkConst ``Cfg.n) K
  check "hcb" (mkApp2 (mkConst ``Nat.beq) (c "cb") (mkApp2 (mkConst ``colMask) kn (c "rows")))
  check "hnn" (mkApp2 (mkConst ``Nat.beq) (c "nn") (mkApp2 (mkConst ``Nat.mul) kn kn))
  let eT := entT K; let mT := pairT eT (pairT (listT eT) natsT); let gT := pairT natsT (listT mT); let aT := mkApp (mkConst ``AEn) K
  let group := fun (g : Array Nat × Array (Nat × Array Nat × Array Nat)) =>
    pair natsT (listT mT) (nats g.1) (list mT (g.2.map fun (x, ts, hs) =>
      pair eT (pairT (listT eT) natsT) (en x) (pair (listT eT) natsT (list eT (ts.map en)) (nats hs))))
  let lim := 400000000 / (nn * gz + 1000)
  elabCommand (← `(theorem hAg (b : AEn K) (h : ckBs K b = true) (h' : ckGs K nn cb b.y b.gs = true) : ckA K (toAB (toAGr b)) = true :=
    have B := bnd hN hX
    ckAe_eq (r := rows) B.1 B.2.1 B.2.2 (Nat.eq_of_beq_eq_true hnn) (Nat.eq_of_beq_eq_true hcb) (ckAe_mk h h')))
  let mut la := nil aT; let mut pa := mkApp (mkConst ``allA_nil) K
  for y in (Array.range P.gr.size).reverse do
    let mut bl : Array (Array Expr) := #[]; let mut cur : Array Expr := #[]; let mut w := 0
    for g in P.gr[y]! do
      cur := cur.push (group g); w := w + g.1.size + 2
      if w ≥ lim then bl := bl.push cur; cur := #[]; w := 0
    if cur.size > 0 then bl := bl.push cur
    let hd := #[K, c "nn", c "cb", nat y]
    let mut lg := nil (listT gT); let mut pg := mkAppN (mkConst ``gs_nil) hd
    for k in (Array.range bl.size).reverse do
      let g := c s!"g{y}_{k}"
      define s!"g{y}_{k}" (listT gT) (list gT bl[k]!)
      check s!"hg{y}_{k}" (mkAppN (mkConst ``ckGs) (hd.push g))
      pg := mkAppN (mkConst ``gs_cons) (hd ++ #[g, lg, c s!"hg{y}_{k}", pg]); lg := cons (listT gT) g lg
    let (qs, d, _) := P.ab[y]!; let a := c s!"a{y}"
    define s!"a{y}" aT (mkApp6 (mkConst ``AEn.mk) K (nat y) (nns qs) (nats (qs.foldl (fun a (q, _) => if a.contains q then a else a.push q) #[]))
      (list eT (d.map en)) (mkApp2 (mkConst ``flat) gT lg))
    check s!"ha{y}" (mkApp2 (mkConst ``ckBs) K a)
    prove s!"hA{y}" (eqTrue (mkApp2 (mkConst ``ckA) K (mkApp (mkConst ``toAB) (mkApp2 (mkConst ``toAGr) K a)))) (mkApp3 (c "hAg") a (c s!"ha{y}") pg)
    pa := mkAppN (mkConst ``allA_cons) #[K, a, la, c s!"hA{y}", pa]; la := cons aT a la
  define "Ae" (listT aT) la
  prove "hAe" (mkApp2 (mkConst ``AllA) K (c "Ae")) pa

/-- the tables that connect the certificate with the source class and the target classes -/
def litLabels (P : Prep) (pl : Plan) : CommandElabM Unit := do
  let ks := P.kss[0]!; let vT := pairT colT natT
  let kc := ks.map fun (k, c, v) => (k * 4 + c, v)
  define "kT" (mkConst ``TR) (trS (.ofList kc.toList) (kc.map (·.1)))
  define "kB" natT (nat (kc.foldl (fun a (k, _) => a ||| (1 <<< k)) 0))
  define "ks" (listT (pairT natT vT)) (list (pairT natT vT) (ks.map fun (k, c, v) => pair natT vT (nat k) (pair colT natT (col c) (nat v))))
  define "col" (mkConst ``TR) (trOf P.col)
  define "lb" (mkConst ``LT) (lt P.lb)
  define "wl" (.forallE `c colT (.forallE `t boolT natT .default) .default) <| byLetter natT fun k =>
    nat (pl.We.foldl (fun a (p, c, q) => if c == k then a ||| (1 <<< (q * pl.M + p)) else a) 0)

/-- controls: spoil one table after the search, so that only the kernel can notice. 1: one closed pair less; 2: one pair of an atom too many;
3: one entry of a relation too many; 4: one entry of a letter less -/
def spoil (k : Nat) (P : Plan) : Plan :=
  match k with
  | 1 => { P with C := P.C.modify 7 fun c => c &&& (c - 1) }
  | 2 => { P with A := P.A.modify 3 fun a => a + 1 }
  | 3 => { P with R := P.R.modify 5 fun m => { m with num := m.num ||| (1 <<< (P.N * P.N - 1)) } }
  | 4 => { P with gm := P.gm.modify 2 fun m => { m with num := m.num &&& (m.num - 1) } }
  | _ => P

/-- the step of the class with automaton number `i`, landing in the classes `lands` -/
def step (fam : Name) (F : Fam) (i : Nat) (lands : Array Nat) (sp : Nat) : CommandElabM Unit := do
  let A := lands.map fun j => Cls.ofRaw F[j]!.raw
  let P := prep #[Cls.ofRaw F[i]!.raw] F[i]!.skip A
  let (ok, rep, cert) := Solve.solve P.W.net P.G.net
  unless ok do throwError "class {i}: no certificate ({rep})"
  let (cert, us) ← Trim.trim P.W.net P.G.net cert
  let P ← ofExcept ((P.cutTo us).slim A)
  let gz := max 2 (min 16 (400000 / (P.G.n * P.G.n)))
  let pl := spoil sp (← ofExcept (plan P.W.net P.G.net cert gz))
  litTables pl
  litLabels P pl
  define "src" (mkConst ``Auto) (autoE fam i) true
  define "cs" (listT cpT) (list cpT (P.cs.map (cpE fam lands))) true
  define "rh" (mkConst ``Fam.Ren) (renE P.rh) true
  define "m" natT (nat pl.M)
  elabCommand (← `(theorem hN : ckN K W Ws Wf = true := by decide +kernel))
  elabCommand (← `(theorem hX : ckXS K = true := by decide +kernel))
  litBlocks pl gz
  elabCommand (← `(theorem check : CheckD K W G Ws Wf Gs Gf (Ae.map fun b => toAB (toAGr b)) Rs je js where
      hN := hN
      hG := by decide +kernel
      hX := hX
      hS := by decide +kernel
      hE := by decide +kernel
      hW := by decide +kernel
      hF := by decide +kernel
      hA := hAe
      hR := hR
      iA := idx_of (by decide +kernel)
      iR := idx_of (by decide +kernel)))
  elabCommand (← `(theorem cert : AStep (ren rh src) cs :=
      ⟨W, G, Ws, Wf, Gs, Gf, m, kT, kB, ks, col, lb, wl, fun hp hr _ hm => cert_soundD check hp hr hm, by decide +kernel, by decide +kernel,
        fun t => by cases t <;> rfl⟩))

/-- `class_step F i …`: the Kempe step of each class `i`, in the namespace `s{i}`: theorem `cert` -/
elab "class_step " F:ident is:num+ : command => do
  let fam ← famNs F; let F ← getFam F
  for i in is do
    withScope (fun s => { s with currNamespace := s.currNamespace ++ s!"s{i.getNat}".toName }) <| step fam F i.getNat F[i.getNat]!.land.toArray 0

/-- a control: the step of class `i` with other landing classes or with a spoiled table -/
elab "class_wrong " F:ident i:num " lands " "[" ls:num,* "]" " spoil " k:num : command => do
  step (← famNs F) (← getFam F) i.getNat (ls.getElems.map (·.getNat)) k.getNat

/-! ### Joining -/

/-- `h : KLs cs` from proofs that the classes of the components are won -/
def klsE (l : Array (Expr × Expr)) : Expr :=
  (l.foldr (fun (x, h) (l, pf) => (cons cpT x l, mkAppN (mkConst ``kls_cons) #[x, l, h, pf])) (nil cpT, mkConst ``kls_nil)).2

/-- `class_all F K`: every class of `F` is won, and so is the automaton `K`, whose words all belong to classes of `F`: theorem `won : KL K` -/
elab "class_all " F:ident K:ident : command => do
  let fam ← famNs F; let F ← getFam F; let ns ← getCurrNamespace
  let mut todo := Array.range F.size; let mut done : Array Nat := #[]
  while todo.size > 0 do
    let now := todo.filter fun i => F[i]!.land.all done.contains
    if now.isEmpty then throwError "the classes {todo} land in each other"
    for i in now do
      let q := ns ++ s!"s{i}".toName
      let some (.defnInfo d) := (← getEnv).find? (q ++ `cs) | throwError "class {i} has no step"
      let mut l := d.value; let mut xs := #[]
      while l.isAppOfArity ``List.cons 3 do
        let x := l.appFn!.appArg!; l := l.appArg!
        let some j := done.find? fun j => x.appArg! == autoE fam j | throwError "class {i} lands in an unknown class"
        xs := xs.push (x, mkConst (ns ++ s!"kl{j}".toName))
      prove s!"kl{i}" (mkApp (mkConst ``KL) (autoE fam i))
        (mkAppN (mkConst ``kl_step) #[autoE fam i, mkConst (q ++ `rh), mkConst (q ++ `cs), mkConst (q ++ `cert), klsE xs])
      done := done.push i
    todo := todo.filter (!now.contains ·)
  let kn ← liftCoreM <| realizeGlobalConstNoOverload K
  let A ← value Auto ``Bernhart.Auto kn
  let S ← ofExcept (simul ⟨fun k c t => A.step k (natCol c) t, A.acc⟩ (F.map fun c => Cls.ofRaw c.raw))
  let xs := S.cs.map fun x => (cpE fam (Array.range F.size) x, mkConst (ns ++ s!"kl{x.cls}".toName))
  let n := S.K.size
  define "cs" (listT cpT) (list cpT (xs.map (·.1)))
  define "cK" (mkConst ``TR) (trOf S.K)
  define "cQ" (mkConst ``LT) (lt S.D)
  define "cN" (mkConst ``LT) (lt S.N)
  let c := fun (s : String) => mkConst (ns ++ s.toName)
  let ag := #[mkConst kn, c "cs", nat n, c "cK", c "cQ", c "cN"]
  check "cov" (mkAppN (mkConst ``covR) (ag ++ #[nat 0, nat n]))
  check "start" (mkAppN (mkConst ``cov0) #[nat n, nat n, c "cK", c "cQ"])
  prove "won" (mkApp (mkConst ``KL) (mkConst kn)) <|
    mkAppN (mkConst ``kl_cover) #[mkConst kn, c "cs", nat n, nat n, c "cK", c "cQ", c "cN", klsE xs, c "start", c "cov"]
  logInfo m!"{F.size} classes, {n} states"

end Bernhart.Cmd
