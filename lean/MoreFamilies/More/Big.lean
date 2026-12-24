module

public import Fam.Gen.Cmd
public meta import Fam.Gen.Cmd
public meta import RankSearch

/-!
# The commands for halves with many classes

`big_data` and `big_step i` are `half_data` and `half_step i` of `Fam.Gen.Cmd`, and `big_words` and `big_cover` together are `half_words`, with
the work cut into smaller pieces: a step takes at most `Search.stepSize` classes, its summaries are checked `partSize` at a time, and the
table of the words `rowSize` rows at a time. The time of a step grows faster than its number of
classes, and the memory of one theorem with the number of its summaries. The kernel checks every table, so nothing in this file is trusted.
-/

public section

namespace Fam.Gen

/-- two parts of the tree of summaries that are checked -/
theorem items_node {d : Step} {a b : Sym.CT} (ha : d.items a = true) (hb : d.items b = true) : d.items (.node a b) = true := by
  show (Bool.rec false (d.items b) (d.items a) : Bool) = true
  rw [ha, hb]

/-- two parts of the table that covers the words of the contracted member -/
theorem rows_node {f : Sym.IEnt → Bool} {m : ℕ} {a b : Sym.ETree} (ha : a.all f = true) (hb : b.all f = true) : (Sym.ETree.node m a b).all f = true := by
  rw [Sym.ETree.all, ha, hb]; rfl

/-- a test of a list from place `a` on, in two parts -/
theorem all_drop {α : Type} {f : α → Bool} {l : List α} (a b : ℕ) (h : ((l.drop a).take b).all f = true) (h' : (l.drop (a + b)).all f = true) :
    (l.drop a).all f = true := by
  rw [← List.take_append_drop b (l.drop a), List.all_append, h, List.drop_drop, h']; rfl

open Fam.Sym Color in
/-- what `Sym.ckBwd2` tests at the edges of color `e` from the state `a.1` to the states `a.2` -/
def bwdRow {Bs : List VA} (O : Orc Bs) (N : Nxt Bs) (Gf : ℕ) (tab : ST) (e : Color) (a : ℕ × List ℕ) : Bool :=
  !(Nat.beq a.1 Gf) && a.2.all fun p' => (tab.cols a.1).all fun x =>
    bif Nat.beq p' Gf then O.ao (ci x) (vi x) && ceq e (ofn x)
    else (N.nx (ci x) (vi x) (ofn x + e)).any fun v' => (tab.cols p').any (Nat.beq (code v' (ci x) (ofn x + e)))

open Fam.Sym Color in
/-- the parts of `Sym.ckBwd2`: the starts, and the edges of each color -/
theorem bwd_parts {Bs : List VA} {O : Orc Bs} {N : Nxt Bs} {G : Color → ST} {Gs : List ℕ} {Gf : ℕ} {tab : ST}
    (h : (Gs.all fun p => (tab.cols p).any fun x => ceq (ofn x) c0 && O.so (ci x) (vi x)) = true)
    (h0 : ((G c0).rows.drop 0).all (bwdRow O N Gf tab c0) = true) (h1 : ((G c1).rows.drop 0).all (bwdRow O N Gf tab c1) = true)
    (h2 : ((G c2).rows.drop 0).all (bwdRow O N Gf tab c2) = true) (h3 : ((G c3).rows.drop 0).all (bwdRow O N Gf tab c3) = true) :
    ckBwd2 O N G Gs Gf tab = true := by
  have e : ckBwd2 O N G Gs Gf tab = ((Gs.all fun p => (tab.cols p).any fun x => ceq (ofn x) c0 && O.so (ci x) (vi x)) &&
    [c0, c1, c2, c3].all fun e => (G e).rows.all (bwdRow O N Gf tab e)) := rfl
  rw [List.drop_zero] at h0 h1 h2 h3
  rw [e, h]
  simp only [List.all_cons, List.all_nil, h0, h1, h2, h3, Bool.and_true]

open Fam.Sym Color in
/-- what `Sym.ckD` tests at the atoms of one state -/
def atomRow (T : CT) (g : ℕ × List AItem) : Bool :=
  g.2.all fun a => Nat.beq (T.get a.h).p g.1 && (Nat.beq (T.get a.h).q a.r && sub (T.get a.h).rel a.rel)

theorem atoms_of {T : Sym.CT} {S : Sym.AStore} (h : (S.drop 0).all (atomRow T) = true) : Sym.ckD T S = true := h

end Fam.Gen

public meta section

namespace Fam.Gen
open Lean Elab Command Search

def partSize : ℕ := 320
def rowSize : ℕ := 400
def backSize : ℕ := 800
def atomSize : ℕ := 600

/-- number of entries of the table `e` -/
partial def rowsOf (e : Expr) : ℕ :=
  if e.isAppOfArity ``Sym.ETree.node 3 then rowsOf e.appFn!.appArg! + rowsOf e.appArg! else if e.isAppOfArity ``Sym.ETree.leaf 2 then 1 else 0

/-- defines the table `e` as `nm`, with parts of at most `rowSize` entries as definitions of their own -/
partial def litRows (nm : String) (e : Expr) : CommandElabM Unit := do
  if rowsOf e ≤ rowSize then lit (.mkSimple nm) (mkConst ``Sym.ETree) e else
    let m := e.appFn!.appFn!.appArg!
    litRows (nm ++ "a") e.appFn!.appArg!
    litRows (nm ++ "b") e.appArg!
    lit (.mkSimple nm) (mkConst ``Sym.ETree) (mkApp3 (mkConst ``Sym.ETree.node) m (← here (.mkSimple (nm ++ "a"))) (← here (.mkSimple (nm ++ "b"))))

/-- the table that covers the words of the contracted member -/
def coverRows (V : NFA Nat) (G : NFA Unit) (K : KA) : Expr :=
  let nn := pairT natT natT; let cn := pairT colT nn
  tree (mkConst ``Sym.ETree.nil) (fun i v => mkApp2 (mkConst ``Sym.ETree.leaf) (nat i) v)
    (fun m a b => mkApp3 (mkConst ``Sym.ETree.node) (nat m) a b) <| (coverTab V G K comp).zipIdx.map fun ((a, S, nx), i) =>
      (i, mkApp3 (mkConst ``Sym.IEnt.mk) (nat a) (list nn (S.map fun (x, y) => pair natT natT (nat x) (nat y)))
        (list cn (nx.map fun (c, b, j) => pair colT nn (col c) (pair natT natT (nat b) (nat j)))))

/-- The automaton `V` with a dead end for every start of a ring word that no word of the contracted member has. The checks of `V` go through all
starts, also those that the merged faces rule out later on. -/
def withStarts (V : NFA Nat) (F : Search.Frame) : NFA Nat := Id.run do
  let mut V := V
  for v in F.pres do
    let mut q := 0
    let mut lost := false
    for c in v do
      match ((V.tr[q]!)[c]!)[0]? with
      | some t => q := t
      | none =>
        let t := V.names.size; let q0 := q
        V := { V with names := V.names.push t, acc := V.acc.push false, tr := (V.tr.modify q0 (·.set! c #[t])).push #[#[], #[], #[], #[]] }
        q := t; lost := true
    if lost then
      -- the run: a letter other than that of the hub, then the letter of the hub, as often as one likes
      let h := v[F.J]!; let y := V.names.size; let q0 := q
      let out := (Array.range 4).map fun c => if c == h then #[] else #[y]
      V := { V with names := V.names ++ #[y, y + 1], acc := V.acc ++ #[false, false]
                    tr := (V.tr.set! q0 out) ++ #[(Array.range 4).map fun c => if c == h then #[y + 1] else #[], out] }
  return V

/-- where the search tells how far it is: the file named by the environment variable `SEARCH_LOG`, if there is one -/
def progress : IO (String → IO Unit) := do
  match ← IO.getEnv "SEARCH_LOG" with
  | some f => return fun s => do (← IO.FS.Handle.mk f .append).putStrLn s
  | none => return fun _ => pure ()

/-- `big_data ranked` searches with `Search.rankedPlan`, which ranks the classes exactly before it starts -/
syntax "big_data" (&" ranked")? : command
set_option hygiene false in
elab_rules : command
  | `(big_data $[ranked%$r]?) => do
    let s ← getSpec
    let P := s.piece
    unless P.ok && P.okX s.cut do throwError "big_data: this piece or this contraction is not legal"
    unless s.hd % 2 == (s.a + s.s) % 2 && (0 < s.hd || s.a + s.s == 0 || P.joined s.cut) do
      throwError "big_data: the letter at place {s.hd} need not have the color of the hub"
    let F := s.frame
    let R ← (if r.isSome then rankedPlan else bigPlan) F s.size (← progress)
    let R := { R with V := withStarts R.V F }
    let c : Classes := (R.W.map fun j => (j.w.level, j.w.split, j.w.keys.toList, (j.lands.flatMap (·.keys)).toList)).toList
    lit `classes (toTypeExpr Classes) (toExpr c)
    lit `P (mkConst ``Piece) (toExpr P)
    lit `X (mkConst ``Cut) (toExpr s.cut)
    litFrame R.G R.K R.W
    lit `V (mkConst ``Sym.VA) (va R.V)
    lit `VF stT (st R.V.forward)
    litRows "cover" (coverRows R.V R.G R.K)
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

/-- the tree of all summaries of step `i`: its name, the names of the parts with at most `partSize` summaries, and how they are joined -/
partial def litTree (i : ℕ) (items : Array Expr) (nm : String := s!"T{i}") : CommandElabM (Expr × List String × List (String × String × String)) := do
  let ct := mkConst ``Sym.CT
  if items.size ≤ partSize then
    lit (.mkSimple nm) ct (bitTree items)
    return (← here (.mkSimple nm), [nm], [])
  let half := fun r => (Array.range ((items.size + 1 - r) / 2)).map fun i => items[2 * i + r]!
  let (a, pa, ta) ← litTree i (half 0) (nm ++ "a")
  let (b, pb, tb) ← litTree i (half 1) (nm ++ "b")
  lit (.mkSimple nm) ct (mkApp2 (mkConst ``Sym.CT.node) a b)
  return (← here (.mkSimple nm), pa ++ pb, ta ++ tb ++ [(nm, nm ++ "a", nm ++ "b")])

syntax "big_words" : command
syntax "big_cover" : command
set_option hygiene false in
elab_rules : command
  | `(big_words) => do
    elabCommand (← `(theorem $(idS "ext") : ExtOK P.l P.a script (labOf labels) V0 :=
      ⟨edgesN_sound colors (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩))
    elabCommand (← `(theorem $(idS "word") : P.WordOK X V tab last order keep rows first layers :=
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩))
    elabCommand (← `(theorem $(idS "half") : P.Half X V0 V :=
      ⟨Piece.ok_of (by decide +kernel), Piece.okX_of (by decide +kernel), ⟨_, _, by decide +kernel, $(idS "ext")⟩,
        ⟨_, _, _, _, _, _, _, $(idS "word")⟩⟩))
  | `(big_cover) => do
    elabCommand (← `(theorem $(idS "start") : Sym.stF (Sym.kOrc3 S.V0 1 S.K all S.G0 S.hG0) V cover [0] = true := by decide +kernel))
    let ns ← getCurrNamespace
    let rec go (fuel : ℕ) (nm : String) : CommandElabM Unit := do
      let P ← `(Sym.ETree.all (Sym.rowG (Sym.kOrc3 S.V0 1 S.K all S.G0 S.hG0) V.acc VF cover) $(idS nm) = true)
      match fuel with
      | fuel + 1 =>
        if (← getEnv).contains (ns ++ .mkSimple (nm ++ "a")) then
          go fuel (nm ++ "a"); go fuel (nm ++ "b")
          elabCommand (← `(theorem $(idS (nm ++ "_ok")) : $P := Fam.Gen.rows_node $(idS (nm ++ "a_ok")) $(idS (nm ++ "b_ok"))))
          return
      | 0 => pure ()
      elabCommand (← `(theorem $(idS (nm ++ "_ok")) : $P := by decide +kernel))
    go 30 "cover"
    elabCommand (← `(theorem $(idS "covered") : cover.rows.all (Sym.rowF (Sym.kOrc3 S.V0 1 S.K all S.G0 S.hG0) V cover) = true :=
      Sym.rows_of_rowG (G := VF) (by decide +kernel) $(idS "cover_ok")))

set_option hygiene false in
/-- the definitions and checks of step `i` -/
def litBig (i : ℕ) (t : StepTab) : CommandElabM Unit := do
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
  let (_, parts, tops) ← litTree i items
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
  -- the test `f` of all entries of the list `l`, in parts with work at most `m`: the theorem `n`, for `l.drop 0`
  let split := fun (n : String) (l f : Term) (work : Array ℕ) (m : ℕ) => do
    let mut cuts := #[0]
    let mut w := 0
    for k in [0:work.size] do
      if w > 0 && w + work[k]! > m then cuts := cuts.push k; w := 0
      w := w + work[k]!
    let nm := fun (k : ℕ) => if k == 0 then n else s!"{n}{cuts[k]!}q"
    let e := cuts.size - 1
    thm (nm e) (← `((($l).drop $(quote cuts[e]!)).all $f))
    for k in (List.range e).reverse do
      let a := cuts[k]!; let b := cuts[k + 1]! - a
      thm s!"{n}{a}p" (← `(((($l).drop $(quote a)).take $(quote b)).all $f))
      elabCommand (← `(theorem $(ns (nm k)) : (($l).drop $(quote a)).all $f = true :=
        Fam.Gen.all_drop $(quote a) $(quote b) $(ns s!"{n}{a}p") $(ns (nm (k + 1)))))
  -- the check of the words to land in
  let O ← `(Sym.kOrc3 S.V0 ($d).g ($d).M ($d).Mf S.G0 S.hG0)
  let N ← `(Sym.kNxt2 S.V0 ($d).g ($d).M ($d).Mf ($d).MF S.G0 $(ns "fwd") S.hG0)
  let size : Std.HashMap ℕ ℕ := t.back.foldl (fun m (k, v) => m.insert k v.size) {}
  thm "backS" (← `(($d).Gs.all fun p => (($d).back.cols p).any fun x => Sym.ceq (Sym.ofn x) Color.c0 && ($O).so (Sym.ci x) (Sym.vi x)))
  for (c, e) in [(← `(Color.c0), 0), (← `(Color.c1), 1), (← `(Color.c2), 2), (← `(Color.c3), 3)] do
    let work := if e == 0 then #[] else (rowsSorted o.Dl[e - 1]!).map fun (i, m) => size.getD i 0 * (bitsOf m).size
    let f ← `(Fam.Gen.bwdRow $O $N ($d).Gf ($d).back $c)
    split s!"back{e}q" (← `((($d).G $c).rows)) f work backSize
  elabCommand (← `(theorem $(ns "back") : Sym.ckBwd2 $O $N ($d).G ($d).Gs ($d).Gf ($d).back = true :=
    Fam.Gen.bwd_parts $(ns "backS") $(ns "back0q") $(ns "back1q") $(ns "back2q") $(ns "back3q")))
  thm "ends" (← `(!($d).Gs.contains ($d).Gf && ($d).Ws.all fun p => !Nat.beq p ($d).Wf))
  thm "atomA" (← `(Sym.ckA ($d).W ($d).G ($d).atoms))
  let out : Std.HashMap ℕ ℕ := o.We.foldl (fun m e => if e.2.1 == 1 then m else m.insert e.1 (m.getD e.1 0 + 1)) {}
  let pairs := o.We.map fun e => if e.2.1 == 1 then 0 else out.getD e.2.2 0
  split "atomE" (← `(($d).W)) (← `(Sym.ckE ($d).W ($d).G ($d).atoms)) pairs (pairs.foldl (· + ·) 0 * atomSize / items.size + 1)
  split "atomD" (← `(($d).atoms)) (← `(Fam.Gen.atomRow ($d).T)) (o.groups.map (·.2.size)) atomSize
  thm "keys" (← `(($d).atomT.wf))
  thm "index" (← `(($d).indexed))
  for p in parts do
    elabCommand (← `(theorem $(idS s!"items{p}") : ($d).items $(idS p) = true := by decide +kernel))
  for (p, a, b) in tops do
    elabCommand (← `(theorem $(idS s!"items{p}") : ($d).items $(idS p) = true := Fam.Gen.items_node $(idS s!"items{a}") $(idS s!"items{b}")))
  elabCommand (← `(theorem $(ns "ok") : ($d).OK S $acc :=
    ⟨$(ns "sim"), $(ns "word"), $(ns "lower"), $(ns "fwd"), $(ns "back"), $(ns "ends"), $(ns "atomA"), $(ns "atomE"), Fam.Gen.atoms_of $(ns "atomD"),
      $(ns "keys"), $(ns "index"), $(idS s!"itemsT{i}")⟩))

syntax "big_step" num : command
set_option hygiene false in
elab_rules : command
  | `(big_step $i) => do
    let i := i.getNat
    let F := (← getSpec).frame
    let W := (← getClasses).joints
    let K := kbuild (cls F.form) (W.map (·.w))
    let t ← match stepTab (cls F.form) (forget F.ext) W K comp i with
      | .ok t => pure t
      | .error e => throwError "big_step: {e}"
    litBig i t

end Fam.Gen
