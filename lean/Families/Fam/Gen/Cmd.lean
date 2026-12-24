module

public import Fam.Gen.Frame
public import Fam.Cert
public import Fam.ExtFast
public meta import Fam.Gen.Frame
public meta import Fam.Cert
public meta import Fam.ExtFast
public meta import Lean.Elab.Command

/-!
# The commands that write down a proof

A half of a family is a `Spec`. `half_data` searches for its classes and defines the automata and tables that all steps share; `half_words`
checks the automata; `half_step i` defines and checks the tables of step `i`; `half_all` joins the steps. The kernel checks every table, so
nothing in this file is trusted.
-/

public meta section

namespace Fam.Gen
open Lean Elab Command Search

/-! ### Tables as expressions -/

def nat (n : ℕ) : Expr := mkRawNatLit n
def natT : Expr := mkConst ``Nat
def colT : Expr := mkConst ``Fam.Color
def col (c : ℕ) : Expr := mkConst (#[``Color.c0, ``Color.c1, ``Color.c2, ``Color.c3][c]!)
def pairT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
def pair (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
def listT (a : Expr) : Expr := mkApp (mkConst ``List [0]) a
def list (a : Expr) (l : Array Expr) : Expr :=
  l.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) a x t) (mkApp (mkConst ``List.nil [0]) a)
def nats (l : Array ℕ) : Expr := list natT (l.map nat)

/-- a balanced search tree -/
partial def tree (nil : Expr) (leaf : ℕ → Expr → Expr) (node : ℕ → Expr → Expr → Expr) (rows : Array (ℕ × Expr)) : Expr :=
  let rec go (lo hi : ℕ) : Expr :=
    if hi ≤ lo then nil else if hi == lo + 1 then leaf rows[lo]!.1 rows[lo]!.2 else
      let m := (lo + hi) / 2
      node rows[m]!.1 (go lo m) (go m hi)
  go 0 rows.size

def stT : Expr := mkConst ``Sym.ST
def st (t : Tbl) : Expr :=
  tree (mkConst ``Sym.ST.nil) (fun i v => mkApp2 (mkConst ``Sym.ST.leaf) (nat i) v)
    (fun m a b => mkApp3 (mkConst ``Sym.ST.node) (nat m) a b) (t.map fun (k, v) => (k, nats v))
def rel (R : Rel) : Expr := st ((rowsSorted R).map fun (i, m) => (i, bitsOf m))

def kt (a : Expr) (rows : Array (ℕ × Expr)) : Expr :=
  tree (mkApp (mkConst ``Sym.KT.nil) a) (fun i v => mkApp3 (mkConst ``Sym.KT.leaf) a (nat i) v)
    (fun m x y => mkApp4 (mkConst ``Sym.KT.node) a (nat m) x y) rows

def edge (e : ℕ × ℕ × ℕ) : Expr := pair natT (pairT colT natT) (nat e.1) (pair colT natT (col e.2.1) (nat e.2.2))
def edgeT : Expr := pairT natT (pairT colT natT)

/-- colors as the digits of a number -/
def pack (l : List ℕ) : ℕ := l.foldr (fun c k => c + 4 * k) 0

/-- the automaton whose edges are the table `g` -/
def vaOf {σ} (g : Expr) (a : NFA σ) : Expr :=
  mkApp3 (mkConst ``Sym.VA.mk) (mkApp (mkConst ``Sym.edgesOf) g) (nats a.start) (nats a.accSet)

def va {σ} (a : NFA σ) : Expr := Id.run do
  let mut es := #[]
  for i in [0:a.n] do for c in [0:4] do for j in (a.tr[i]!)[c]! do es := es.push (edge (i, c, j))
  return mkApp3 (mkConst ``Sym.VA.mk) (list edgeT es) (nats a.start) (nats a.accSet)

/-! ### Definitions -/

def lit (n : Name) (ty v : Expr) : CommandElabM Unit := do
  let n := (← getCurrNamespace) ++ n
  liftCoreM <| addDecl (forceExpose := true) (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .regular 0, safety := .safe })
  modifyEnv (addNoncomputable · n)

def here (n : Name) : CommandElabM Expr := return mkConst ((← getCurrNamespace) ++ n)

def idS (s : String) : Ident := mkIdent (.mkSimple s)

deriving instance ToExpr for Piece
deriving instance ToExpr for Cut
meta instance : Inhabited TStep := ⟨⟨0, [], [], []⟩⟩

/-- the number of a renaming in the order of `Sym.allPerms`, counted from 1 -/
def comp (g : Array ℕ) : ℕ :=
  (Sym.allPerms.findIdx fun r => [Color.c1, .c2, .c3].map (fun c => Color.toNat (r c)) == g.toList) + 1

def ren (g : Array ℕ) : Expr :=
  mkConst (#[``Ren.same, ``Ren.swap23, ``Ren.swap12, ``Ren.rot, ``Ren.tor, ``Ren.swap13][comp g - 1]!)

/-- the classes that a search found, step by step: level, split, classes, classes to land in -/
abbrev Classes := List (ℕ × ℕ × List Key × List Key)

def Classes.joints (c : Classes) : Array Joint :=
  (c.map fun (l, s, a, b) => ⟨⟨s!"L{l}s{s}", a.toArray, l, s, 1⟩, if b.isEmpty then #[] else #[⟨"T", b.toArray, 0, 0, 1⟩]⟩).toArray

unsafe def valueU (α : Type) (ty : Expr) (n : Name) : CommandElabM α := do
  let some (.defnInfo d) := (← getEnv).find? ((← getCurrNamespace) ++ n) | throwError "{n} is not defined here"
  liftTermElabM <| Meta.evalExpr α ty d.value
/-- the value of a definition of this half, read from its text -/
@[implemented_by valueU] opaque value (α : Type) (ty : Expr) (n : Name) : CommandElabM α

def getSpec : CommandElabM Spec := value Spec (mkConst ``Spec) `spec
def getClasses : CommandElabM Classes := value Classes (toTypeExpr Classes) `classes

set_option hygiene false in
/-- the automaton `G` of the good words, the automaton `K` of the classes, and their classes by level -/
def litFrame (G : NFA Unit) (K : KA) (W : Array Joint) : CommandElabM Unit := do
  lit `G0 stT (st G.forward)
  lit `V0 (mkConst ``Sym.VA) (vaOf (← here `G0) G)
  let N := K.nfa
  lit `KR stT (st N.backward)
  lit `KF stT (st N.forward)
  let top := W.foldl (fun m j => max m j.w.level) 0
  for l in [0:top + 1] do lit (.mkSimple s!"acc{l}") stT (st (K.below W l))
  lit `all stT (st (K.below W (top + 1)))
  elabCommand (← `(noncomputable def $(idS "S") : Frame := ⟨V0, G0, KR, KF, ckG0_edgesOf _ _ _, by decide +kernel, by decide +kernel⟩))

/-- the automaton `V` of the words to repair, and the table that shows how each of them is good or belongs to a class -/
def litCover (V : NFA ℕ) (G : NFA Unit) (K : KA) : CommandElabM Unit := do
  lit `V (mkConst ``Sym.VA) (va V)
  lit `VF stT (st V.forward)
  let nn := pairT natT natT; let cn := pairT colT nn
  lit `cover (mkConst ``Sym.ETree) <| tree (mkConst ``Sym.ETree.nil) (fun i v => mkApp2 (mkConst ``Sym.ETree.leaf) (nat i) v)
    (fun m a b => mkApp3 (mkConst ``Sym.ETree.node) (nat m) a b) <| (coverTab V G K comp).zipIdx.map fun ((a, S, nx), i) =>
      (i, mkApp3 (mkConst ``Sym.IEnt.mk) (nat a) (list nn (S.map fun (x, y) => pair natT natT (nat x) (nat y)))
        (list cn (nx.map fun (c, b, j) => pair colT nn (col c) (pair natT natT (nat b) (nat j)))))

set_option hygiene false in
/-- the kernel's check of that table -/
def checkCover : CommandElabM Unit := do
  elabCommand (← `(theorem $(idS "start") : Sym.stF (Sym.kOrc3 S.V0 1 S.K all S.G0 S.hG0) V cover [0] = true := by decide +kernel))
  elabCommand (← `(theorem $(idS "covered") : cover.rows.all (Sym.rowF (Sym.kOrc3 S.V0 1 S.K all S.G0 S.hG0) V cover) = true :=
    Sym.rows_of_rowG (G := VF) (by decide +kernel) (by decide +kernel)))

syntax "half_data" : command
set_option hygiene false in
elab_rules : command
  | `(half_data) => do
    let s ← getSpec
    let P := s.piece
    unless P.ok && P.okX s.cut do throwError "half_data: this piece or this contraction is not legal"
    unless s.hd % 2 == (s.a + s.s) % 2 && (0 < s.hd || s.a + s.s == 0 || P.joined s.cut) do
      throwError "half_data: the letter at place {s.hd} need not have the color of the hub"
    let F := s.frame
    let R ← plan F s.size fun _ => pure ()
    let c : Classes := (R.W.map fun j => (j.w.level, j.w.split, j.w.keys.toList, (j.lands.flatMap (·.keys)).toList)).toList
    lit `classes (toTypeExpr Classes) (toExpr c)
    lit `P (mkConst ``Piece) (toExpr P)
    lit `X (mkConst ``Cut) (toExpr s.cut)
    litFrame R.G R.K R.W
    litCover R.V R.G R.K
    -- the words that extend
    lit `labels stT (st (R.labels.zipIdx.map fun (l, i) => (i, #[l.headD 0, l.length - 1, pack l.tail])))
    let pr := fun (l : List (ℕ × ℕ)) => list (pairT natT natT) (l.toArray.map fun (x, y) => pair natT natT (nat x) (nat y))
    lit `script (listT (mkConst ``TStep)) <| list (mkConst ``TStep) <| F.script.toArray.map fun t =>
      mkApp4 (mkConst ``TStep.mk) (nat t.x) (nats t.new.toArray) (pr t.cons) (nats t.live.toArray)
    -- colors of the new faces, for each edge
    let L := R.labels.map (·.toArray.toList)
    let F1 : Array TStep := (F.script.map fun t => (⟨t.x, t.new, t.cons, t.live⟩ : TStep)).toArray
    lit `colors stT (st (R.G.forward.map fun (k, ts) => (k, ts.map fun t =>
      let phase := L[k / 4]!.headD 0
      if phase < 2 then 0 else
        let x := F1[phase - 2]!
        let ns := if phase == 2 then names0 P.l P.a else F1[phase - 3]!.live
        ((List.range (4 ^ x.new.length)).find? fun m =>
          stepN (ns ++ x.x :: x.new) x (pack (L[k / 4]!.tail ++ [k % 4]) + 4 ^ (ns.length + 1) * m) (pack L[t]!.tail)).getD 0)))
    -- the words of the contracted member
    let row := pairT natT (pairT natT (pairT natT natT))
    lit `tab (listT row) <| list row <| (Array.range R.V.n).map fun q =>
      let t := fun (c : ℕ) => nat (if q == 0 then 0 else ((R.V.tr[q]!)[c]!).getD 0 0)
      pair natT (pairT natT (pairT natT natT)) (t 0) (pair natT (pairT natT natT) (t 1) (pair natT natT (t 2) (t 3)))
    lit `last natT (nat (R.V.accSet[0]!))
    lit `order (listT natT) (nats F.ord.toArray)
    let cols := fun (l : List ℕ) => list colT (l.toArray.map col)
    let layer := fun (L : Array (ℕ × Array (List ℕ))) =>
      tree (mkConst ``Layer.nil) (fun i v => mkApp2 (mkConst ``Layer.leaf) (nat i) v) (fun m a b => mkApp3 (mkConst ``Layer.node) (nat m) a b)
        (L.map fun (q, vs) => (q, list (listT colT) (vs.map cols)))
    let Ls := (F.layers R.V).map layer
    lit `first (mkConst ``Layer) Ls[0]!
    lit `layers (listT (mkConst ``Layer)) (list (mkConst ``Layer) (Ls.extract 1 Ls.size))
    let bool := fun (b : Bool) => mkConst (if b then ``Bool.true else ``Bool.false)
    lit `keep (listT (listT (mkConst ``Bool))) (list (listT (mkConst ``Bool)) (F.steps.toArray.map fun x => list (mkConst ``Bool) (x.2.2.toArray.map bool)))
    let fs := pairT (mkConst ``Bool) (pairT (listT natT) (listT (mkConst ``Bool)))
    lit `rows (listT fs) <| list fs <| F.steps.toArray.map fun (b, ks, kp) =>
      pair (mkConst ``Bool) (pairT (listT natT) (listT (mkConst ``Bool))) (bool b)
        (pair (listT natT) (listT (mkConst ``Bool)) (nats ks.toArray) (list (mkConst ``Bool) (kp.toArray.map bool)))
    elabCommand (← `(theorem $(idS "same") : P = Spec.piece spec ∧ X = Spec.cut spec := by decide +kernel))

syntax "half_words" : command
set_option hygiene false in
elab_rules : command
  | `(half_words) => do
    elabCommand (← `(theorem $(idS "ext") : ExtOK P.l P.a script (labOf labels) V0 :=
      ⟨edgesN_sound colors (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩))
    elabCommand (← `(theorem $(idS "word") : P.WordOK X V tab last order keep rows first layers :=
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩))
    elabCommand (← `(theorem $(idS "half") : P.Half X V0 V :=
      ⟨Piece.ok_of (by decide +kernel), Piece.okX_of (by decide +kernel), ⟨_, _, by decide +kernel, $(idS "ext")⟩,
        ⟨_, _, _, _, _, _, _, $(idS "word")⟩⟩))
    checkCover

/-- a tree whose entry `k` is found by the bits of `k` -/
partial def bitTree (items : Array Expr) : Expr :=
  if items.size == 1 then mkApp (mkConst ``Sym.CT.leaf) items[0]! else
    let half := fun r => (Array.range ((items.size + 1 - r) / 2)).map fun i => items[2 * i + r]!
    mkApp2 (mkConst ``Sym.CT.node) (bitTree (half 0)) (bitTree (half 1))

set_option hygiene false in
/-- the definitions and checks of step `i` -/
def litStep (i : ℕ) (t : StepTab) : CommandElabM Unit := do
  let o := t.o
  let nm := fun (s : String) => Name.mkSimple s!"{s}{i}"
  -- the certificate
  let hints := fun (h : ℕ × ℕ) => mkApp3 (mkConst ``Sym.unpkHQ) (nat o.B) (nat h.1) (nat h.2)
  let nn := pairT natT natT; let cn := pairT colT nn; let ccn := pairT colT cn
  let hbT := pairT natT ccn
  let items := (Array.range o.C.size).map fun n =>
    let (p, q, R) := o.C[n]!
    mkAppN (mkConst ``Sym.CItem.mk) #[nat p, nat q, rel R, nats o.hC[n]!, list (listT (listT natT)) (o.hV[n]!.map hints),
      list hbT (o.hB[n]!.map fun (a, x, y, b, i) => pair natT ccn (nat a) (pair colT cn (col x) (pair colT nn (col y) (pair natT natT (nat b) (nat i)))))]
  let itemT := mkConst ``Sym.AItem
  let atoms := o.groups.map fun (p, ids) => (p, list itemT (ids.map fun a =>
    let (_, r, R) := o.A[a]!
    mkApp3 (mkConst ``Sym.AItem.mk) (nat r) (rel R) (nat o.hA[a]!)))
  let nc := pairT natT colT
  let side := fun (f : ℕ × ℕ × ℕ → ℕ × ℕ) => Id.run do
    let mut m : Std.TreeMap ℕ (Array Expr) := {}
    for e in o.We do if e.2.1 != 1 then
      let (k, v) := f e
      m := m.insert k ((m.getD k #[]).push (pair natT colT (nat v) (col e.2.1)))
    return kt nc (m.toList.toArray.map fun (k, v) => (k, list nc v))
  lit (nm "T") (mkConst ``Sym.CT) (bitTree items)
  lit (nm "atoms") (mkApp (mkConst ``Sym.KT) itemT) (kt itemT atoms)
  lit (nm "d") (mkConst ``Step) <| mkAppN (mkConst ``Step.mk) #[nat t.level, ren t.g, nats t.A, st t.VT, nats t.Vs, nats t.Vf, st t.sim,
    st t.WT, nats (sortN o.W.start), nat o.W.fin, st t.word, rel o.Dl[0]!, rel o.Dl[1]!, rel o.Dl[2]!, nats (sortN o.G.start), nat o.G.fin,
    st t.back, st t.MR, st t.MF, nats t.Ms, st t.Mf, st t.Q, ← here (nm "T"), side fun e => (e.2.2, e.1), side fun e => (e.1, e.2.2),
    ← here (nm "atoms")]
  let d := idS s!"d{i}"
  let acc := idS s!"acc{t.level}"
  let ns := fun (s : String) => idS s!"{s}{i}"
  let thm := fun (n : String) (b : Term) => do elabCommand (← `(theorem $(ns n) : $b = true := by decide +kernel))
  thm "fwd" (← `(Sym.ckKF ($d).MF ($d).MR))
  thm "sim" (← `(Sym.ckSim S.KR ($d).VT ($d).g [0] ($d).A ($d).Vs ($d).Vf ($d).sim))
  thm "word" (← `(Sym.ckFwd ($d).VT ($d).Vs ($d).Vf ($d).WT ($d).Ws ($d).Wf ($d).word))
  thm "lower" (← `(Sym.wf ($d).MR && Sym.ckFsim ($d).M S.K ($d).Mf S.KF $acc ($d).Q))
  thm "back" (← `(Sym.ckBwd2 (Sym.kOrc3 S.V0 ($d).g ($d).M ($d).Mf S.G0 S.hG0)
    (Sym.kNxt2 S.V0 ($d).g ($d).M ($d).Mf ($d).MF S.G0 $(ns "fwd") S.hG0) ($d).G ($d).Gs ($d).Gf ($d).back))
  thm "ends" (← `(!($d).Gs.contains ($d).Gf && ($d).Ws.all fun p => !Nat.beq p ($d).Wf))
  thm "atomA" (← `(Sym.ckA ($d).W ($d).G ($d).atoms))
  thm "atomE" (← `(($d).W.all (Sym.ckE ($d).W ($d).G ($d).atoms)))
  thm "atomD" (← `(Sym.ckD ($d).T ($d).atoms))
  thm "keys" (← `(($d).atomT.wf))
  thm "index" (← `(($d).indexed))
  thm "items" (← `(($d).items ($d).T))
  elabCommand (← `(theorem $(ns "ok") : ($d).OK S $acc :=
    ⟨$(ns "sim"), $(ns "word"), $(ns "lower"), $(ns "fwd"), $(ns "back"), $(ns "ends"), $(ns "atomA"), $(ns "atomE"), $(ns "atomD"),
      $(ns "keys"), $(ns "index"), $(ns "items")⟩))

syntax "half_step" num : command
set_option hygiene false in
elab_rules : command
  | `(half_step $i) => do
    let i := i.getNat
    let F := (← getSpec).frame
    let W := (← getClasses).joints
    let K := kbuild (cls F.form) (W.map (·.w))
    let t ← match stepTab (cls F.form) (forget F.ext) W K comp i with
      | .ok t => pure t
      | .error e => throwError "half_step: {e}"
    litStep i t

set_option hygiene false in
/-- `leads`: from the steps to all words of `V` -/
def joinSteps (c : Classes) : CommandElabM Unit := do
  let n := c.length
  let ds := (Array.range n).map fun i => idS s!"d{i}"
  elabCommand (← `(noncomputable def $(idS "steps") : List Step := [$ds,*]))
  let top := c.foldl (fun m x => max m x.1) 0
  for l in [0:top + 1] do
    elabCommand (← `(theorem $(idS s!"below{l}") : Sym.ckAcc (steps.map Step.cls) $(Syntax.mkNumLit (toString l)) $(idS s!"acc{l}") = true := by decide +kernel))
  let mut p ← `(List.forall_mem_nil _)
  for i in (List.range n).reverse do
    p ← `(List.forall_mem_cons.2 ⟨⟨_, $(idS s!"ok{i}"), $(idS s!"below{(c[i]!).1}")⟩, $p⟩)
  elabCommand (← `(theorem $(idS "leads") : ∀ et, Sym.WordTr V et → Leads (Sym.GoodTr V0) et :=
    leads_of_steps (S := S) (n := $(Syntax.mkNumLit (toString (top + 1)))) (all := all) steps $p (by decide +kernel) start covered))

syntax "half_all" : command
set_option hygiene false in
elab_rules : command
  | `(half_all) => do
    let c ← getClasses
    joinSteps c
    elabCommand (← `(theorem $(idS "reducible") {n : ℕ} (hpar : n % 2 = X.s % 2) (hJ : P.J X + 2 ≤ P.a + n) : FCT.Map.Reducible (P.conf n) :=
      half.reducible leads hpar hJ))

end Fam.Gen
