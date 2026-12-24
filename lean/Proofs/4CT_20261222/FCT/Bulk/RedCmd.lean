module

public import FCT.Bulk.Crit
public import FCT.Bulk.CountSound
public import FCT.Bulk.Cmd
public import FCT.Cfg
public meta import FCT.Bulk.Crit
public meta import FCT.Bulk.CountSound
public meta import FCT.Bulk.Cmd
public meta import FCT.Cfg.Table
public meta import FCT.Cfg.Contractions
public meta import FCT.Cfg.Make
public meta import Plan.Contract
public meta import Plan.Search
public meta import Plan.Weights

public meta section

/-!
# The command for a configuration

`reduce_configs a to b` proves, for `j = a, …, b`, `FCT.Cfg.usable{j} : Usable c{j}`: the configuration is well formed and reducible. It finds the gluing plan and the side conditions of the contraction or exchange, computes the set
of words after each step, and lets the kernel check every step.
-/
namespace FCT.Bulk
open Lean Elab Command

deriving instance ToExpr for CCert

/-- the kit of a ring size, read back from its definition -/
partial def toNat (e : Expr) : Nat := e.rawNatLit?.getD 0
instance : Inhabited Tr := ⟨.nil⟩
partial def toTr (e : Expr) : Tr :=
  let a := e.getAppArgs
  if a.size == 6 then .two (toNat a[0]!) (toNat a[1]!) (toNat a[2]!) (toNat a[3]!) (toTr a[4]!) (toTr a[5]!)
  else if a.size == 4 then .one (toNat a[0]!) (toNat a[1]!) (toTr a[2]!) (toTr a[3]!)
  else if e.isConstOf ``Tr.leaf then .leaf else .nil
partial def toL {α : Type} (f : Expr → α) (e : Expr) : List α :=
  let a := e.getAppArgs
  if a.size == 3 then f a[1]! :: toL f a[2]! else []
def toNet : Expr → List (Nat × Nat) := toL fun e => (toNat e.getAppArgs[2]!, toNat e.getAppArgs[3]!)
def toKit (e : Expr) : Kit :=
  let a := e.getAppArgs
  ⟨toNet a[0]!, toNet a[1]!, toNet a[2]!, toNet a[3]!, toNet a[4]!,
    toL (fun e => let b := e.getAppArgs; ⟨toNat b[0]!, toNat b[1]!, toTr b[2]!⟩) a[5]!⟩

/-- Steps of a gluing are cut into parts so that no kernel check needs more than about this much memory. -/
def partBytes : Nat := 300000000

/-- cut a list of steps, given with the number of slots each of them spans -/
def cutList {α : Type} (l : List (Nat × α)) : List (List (Nat × α)) :=
  let (r, a, _) := l.foldl (fun (r, a, c) x =>
    let d := 3 ^ x.1 / 8 * 60
    if c + d > partBytes && !a.isEmpty then (a.reverse :: r, [x], d) else (r, x :: a, c + d)) (([] : List (List (Nat × α))), ([] : List (Nat × α)), 0)
  if a.isEmpty then r.reverse else (a.reverse :: r).reverse

/-- a chain of steps under construction: name space, counter, current set -/
structure St where
  ns : Name
  i : Nat := 0
  S : Nat
  e : Expr

abbrev M := StateT St CoreM

/-- One checked step: `f` applied to the current set, whose value is `v`. -/
def step (f : Expr → Expr) (v : Nat) : M (Expr × Expr × Expr) := do
  let s ← get
  let e := eN v
  let h ← addVal (s.ns ++ .mkSimple s!"s{s.i}") (f s.e) e
  set { s with i := s.i + 1, S := v, e := e }
  return (s.e, e, h)

def tT : Expr := mkApp2 (mkConst ``Prod [0, 0]) tN tNN
def eT3 (l : List (Nat × Nat × Nat)) : Expr := toExpr l

/-- the parts of a chain, joined by `cons` -/
def chain (cons nil : Name) (W : Expr) (t : Expr) (parts : List (Expr × Expr × (Expr → Expr) × (Nat → Nat))) : M Expr := do
  let mut l := []
  for (w, a, f, g) in parts do
    let (S, m, h) ← step f (g (← get).S)
    l := (w, a, S, m, h) :: l
  let R := (← get).e
  let nl := mkApp (mkConst ``List.nil [0]) t
  let app (a b : Expr) := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) (mkApp (mkConst ``List [0]) t) (mkApp (mkConst ``List [0]) t)
    (mkApp (mkConst ``List [0]) t) (mkApp2 (mkConst ``instHAppendOfAppend [0]) (mkApp (mkConst ``List [0]) t) (mkApp (mkConst ``List.instAppend [0]) t)) a b
  let (r, _) := l.foldl (fun (r, b) (w, a, S, m, h) => (mkAppN (mkConst cons) #[W, w, a, b, S, m, R, h, r], app a b)) (mkApp2 (mkConst nil) W R, nl)
  return r

def runs (W : Nat) (ws : List Nat) (st : List (Nat × Nat × Nat)) : M Expr :=
  chain ``Runs.consT ``Runs.nil (eN W) tT ((cutList (ws.zip st)).map fun x =>
    let w := x.map (·.1); let l := x.map (·.2)
    (toExpr w, eT3 l, fun S => mkApp4 (mkConst ``Glue.runT) (eN W) (toExpr w) (eT3 l) S, Glue.runT W w l))
def swps (W : Nat) (ws : List Nat) (sw : List (Nat × Nat)) : M Expr :=
  chain ``Swaps.consT ``Swaps.nil (eN W) tNN ((cutList (ws.zip sw)).map fun x =>
    let w := x.map (·.1); let l := x.map (·.2)
    (toExpr w, toExpr l, fun S => mkApp4 (mkConst ``Glue.swapsT) (eN W) (toExpr w) (toExpr l) S, Glue.swapsT W w l))
def phases (W : Nat) (ws : List Nat) : List Phase → M Expr
  | [] => return mkApp2 (mkConst ``Phases.nil) (eN W) (← get).e
  | (pd, ops, xs) :: l => do
    let w := ws.take pd.length; let ws := ws.drop pd.length
    let (S, m, h) ← step (fun S => mkApp4 (mkConst ``Glue.pendsT) (eN W) (toExpr w) (toExpr pd) S) (Glue.pendsT W w pd (← get).S)
    let h' ← runs W (ws.take ops.length) ops
    let n := (← get).e
    let t ← phases W (ws.drop ops.length) l
    return mkAppN (mkConst ``Phases.consT) #[eN W, toExpr w, toExpr pd, toExpr ops, toExpr xs, toExpr l, S, m, n, (← get).e, h, h', t]

/-- the start of a gluing -/
def start (ns : Name) (W : Nat) : CoreM (St × Expr) := do
  unless W ≤ 16 do throwError "{ns}: more than 16 slots"
  let v := Glue.init 3
  let h ← addVal (ns ++ `init) (mkApp (mkConst ``Glue.init) (eN 3)) (eN v)
  let h := mkApp6 (mkConst ``Eq.trans [1]) tN (mkApp (mkConst ``Glue.init) (eN W)) (mkApp (mkConst ``Glue.init) (eN 3)) (eN v)
    (mkApp2 (mkConst ``Glue.init_tri) (eN W) rflT) h
  return ({ ns, S := v, e := eN v }, h)

def and' (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HAnd.hAnd [0, 0, 0]) tN tN tN (mkApp2 (mkConst ``instHAndOfAndOp [0]) tN (mkConst ``Nat.instAndOp)) a b

/-- what is left of a configuration after its change, and how it is glued: the removed darts `xs`, the pairs of countries that become neighbors, a dart
of every country, the kept edges `sep` between the pairs of countries that the gluing uses, and the gluing plan -/
structure Side where
  xs : List Nat
  new : List (Nat × Nat)
  mu : List Nat
  fd : List Nat
  sep : List (Nat × Nat × Nat)
  q : Plan.QPlan
  st : List (Nat × Nat × Nat)
  xs' : List Nat
  ph : List Phase

def side (ns : Name) (k : Nat) (M : Plan.Merged) (xs : List Nat) (new : List (Nat × Nat)) (fd : List Nat) : CoreM Side := do
  let d := M.d; let mu := M.mu
  let some q := Plan.qplan k M | throwError "{ns}: no gluing plan after the change"
  let (st, ph) := Plan.qphases q.ops
  let mut need : List (Nat × Nat) := []
  for t in M.T do
    for i in [0:3] do need := (t[i]!, t[(i+1) % 3]!) :: need
  for o in q.ops do
    if let .P _ _ u x := o then need := (u, x) :: need
  let ringE := (List.range k).flatMap fun i => [(mu[i]!, mu[(i+1) % k]!), (mu[(i+1) % k]!, mu[i]!)]
  let have_ := ringE ++ new ++ new.map (·.swap)
  let xd := xs ++ xs.map (d.eL[·]!)
  let sep ← (Plan.sortDedup (need.filter (!have_.contains ·))).mapM fun (a, b) => do
    let some y := (List.range d.m).find? fun y => d.eL[y]! != y && !xd.contains y && mu[d.faceL[y]!]! == a && mu[d.faceL[d.eL[y]!]!]! == b
      | throwError "{ns}: no edge between {a} and {b}"
    return (a, b, y)
  return ⟨xs, new, mu.toList, fd, sep, q, st, q.xs.toList.take (3 + (st.filter (·.1 == 0)).length), ph⟩

/-- the checks for the contraction of the edges `X` -/
def contract (ns : Name) (M : Plan.Merged) (X : List (Nat × Nat)) : CoreM (Side × CCert) := do
  match Plan.cert (Plan.Cf.of M.d) X with
  | .ok R => return (← side ns M.d.ringL.size M R.xs [] R.frep.toList, ⟨R.xs, R.rp, R.al, R.be, R.facts, R.naL, R.naL4, M.mu.toList, R.frep.toList⟩)
  | .error e => throwError "{ns}: {e}"

/-- the checks for an exchange: a new edge in place of `x`, and the two countries at the ends of `y` made one -/
def exchange (ns : Name) (c : Tool.RConf) (x y : Nat × Nat) : CoreM (Side × List (Nat × Nat × List Nat)) := do
  let some (M, dx, dy, new) := Plan.exchanged c x y | throwError "{ns}: no exchange at {x} and {y}"
  let d := M.d; let xd := [dx, dy, d.eL[dx]!, d.eL[dy]!]
  let fd := (List.range d.nF).map fun f => if f < c.r then d.ringL[f]! else
    ((List.range d.m).find? fun z => d.faceL[z]! == f && !xd.contains z).getD 0
  let u := d.faceL[d.nL[dy]!]!; let v := d.faceL[d.nL[d.eL[dy]!]!]!
  let targets := (List.range d.m).filterMap fun z => let w := d.faceL[d.niL[z]!]!
    if d.faceL[z]! == u && w < c.r && v < c.r then some (min v w, max v w) else none
  match (Plan.Cf.of d).findFacts fd.toArray (Plan.sortDedup targets) with
  | .ok facts => return (← side ns c.r M [dx, dy] [new] fd, facts)
  | .error e => throwError "{ns}: {e}"

/-- The bit planes of a weight for a ring of `n + 1` edges, given as a list of words with their numbers; all other words have weight 0. -/
def planes (n : Nat) (w : List (Nat × Int)) : List Nat :=
  let e := (w.foldl (fun m (x : Nat × Int) => max m x.2.natAbs) 0).log2 + 1
  (List.range (e + 1)).map fun b =>
    let z (y : Int) : Bool := (y + 2 ^ e).toNat.testBit b
    w.foldl (fun S (i, y) => if z y == z 0 then S else S ^^^ (1 <<< i)) (if z 0 then ones (3 ^ n) else 0)

def lineOf (j : Nat) : Tool.RConf := .of (Cfg.table.getD j default)

/-- how a configuration is changed before it is colored: not at all, by a contraction, or by an exchange -/
inductive Change
  | none
  | contract (M : Plan.Merged) (X : List (Nat × Nat))
  | exchange (c : Tool.RConf) (x y : Nat × Nat)

/-- The checks for the configuration `C` with the name `nC`: proofs of `Near.validP C` and `Map.Reducible C`. `M` has the triangles of `C`, and
`change` chooses the change when the words are known that are left after every Kempe round. -/
def reducibleOf (ns nC : Name) (C : Dred.Conf) (M : Plan.Merged) (change : Nat → CoreM Change) : CoreM (Expr × Expr) := do
  let k := M.d.ringL.size; let n := k - 1
  let eC := mkConst nC
  let kn := kitName k ++ `kit
  let some kv := (← getConstInfo kn).value? | throwError "no kit for rings of size {k}"
  let K := toKit kv
  let en := eN n; let ek := mkApp2 (mkConst ``Nat.add) en (eN 1); let eK := mkConst kn; let ef := mkApp (mkConst ``Kit.round) eK
  let hv' ← addCheck (ns ++ `valid) (mkApp (mkConst ``Near.validP) eC)
  let hv := mkApp2 (mkConst ``Near.valid_of_validP) eC hv'
  let tP := mkApp (mkConst ``List [0]) tNN
  let prs := toExpr (Near.pairsP C)
  let ePr := mkApp (mkConst ``Near.pairsP) eC
  let hpr := mkApp6 (mkConst ``Eq.trans [1]) tP (mkApp (mkConst ``Dred.Conf.pairs) eC) ePr prs (mkApp2 (mkConst ``Near.pairs_eq) eC hv')
    (mkApp2 (mkConst ``Eq.refl [1]) tP prs)
  -- the words that are no coloring
  let some q := Plan.qplan k M | throwError "{ns}: no gluing plan"
  let (st, ph) := Plan.qphases q.ops
  unless ph.isEmpty do throwError "{ns}: gluing plan is not a disc"
  let W := q.W; let eW := eN W
  let hp ← addCheck (ns ++ `plan) (mkAppN (mkConst ``planOK) #[prs, eW, ek, toExpr st, toExpr q.xs.toList, toExpr q.sw])
  let (s0, h0) ← start ns W
  let e0 := s0.e
  let (live, ws) := Plan.spans [0, 1, 2] q.ops.toList
  let (h1, s1) ← (runs W ws st).run s0
  let (h2, s2) ← (swps W (Plan.swSpans live q.sw) q.sw).run s1
  let L := diff (Glue.valid n) (Glue.proj W n s2.S)
  let h3 ← addVal (ns ++ `left) (mkApp2 (mkConst ``diff) (mkApp (mkConst ``Glue.valid) en) (mkApp3 (mkConst ``Glue.proj) eW en s2.e)) (eN L)
  -- the words that are left after every Kempe round
  let mut Ls := #[L]
  repeat
    let N := K.round Ls.back!
    if N == Ls.back! then break
    Ls := Ls.push N
  -- the words that the changed configuration gives
  let nc := ns ++ `C
  let ct : Option (Side × (CCert ⊕ List (Nat × Nat × List Nat))) ← match ← change Ls.back! with
    | .none => pure none
    | .contract M X => do let (r, cc) ← contract nc M X; pure (some (r, .inl cc))
    | .exchange c x y => do let (r, f) ← exchange nc c x y; pure (some (r, .inr f))
  let ct ← ct.mapM fun (r, cc) => do
    let W := r.q.W
    let (s0, h0) ← start nc W
    let e0 := s0.e
    let (live, ws) := Plan.spans [0, 1, 2] r.q.ops.toList
    let (h1, s1) ← (runs W (ws.take r.st.length) r.st).run s0
    let (h2, s2) ← (phases W (ws.drop r.st.length) r.ph).run s1
    let (h3, s3) ← (swps W (Plan.swSpans live r.q.sw) r.q.sw).run s2
    pure (r, cc, Glue.proj W n s3.S, #[e0, s1.e, s2.e, s3.e, h0, h1, h2, h3])
  let G := ct.map (·.2.2.1)
  -- the steps: Kempe rounds as long as they help, then the next counting step
  let mut l : List (Expr × Expr × Expr × Expr × Expr) := []
  let mut L := L; let mut i := 0
  let eL := eN L
  let mut eM := eL
  let mut f := (K.round, ef, mkConst (kitName k ++ `round))
  repeat
    if (match G with | some G => L &&& G == 0 | none => L == 0) then break
    let N := if i + 1 < Ls.size then Ls[i + 1]! else f.1 L
    if N == L then
      let some w := Plan.weight n L (G.getD L) | throwError "{ns}: the steps end with words left"
      let p :: P := planes n w | throwError "{ns}: no weight"
      let (ep, eP) := (eN p, eList tN (P.map eN))
      f := (K.count n (p :: P), mkApp3 (mkConst ``Kit.count) eK en (mkApp3 (mkConst ``List.cons [0]) tN ep eP),
        mkAppN (mkConst ``KitOK.counts) #[en, eK, mkConst (kitName k ++ `B), mkApp (mkConst ``planeQ) (mkConst (kitName k ++ `Q)), mkConst (kitName k ++ `all),
          mkConst ``pts, mkConst (kitName k ++ `ok), ep, eP])
      if f.1 L == L then throwError "{ns}: a counting step fails"
    else
      let eN' := eN N
      let h ← addVal (ns ++ .mkSimple s!"r{i}") (mkApp f.2.1 eM) eN'
      l := (f.2.1, f.2.2, eM, eN', h) :: l
      L := N; eM := eN'; i := i + 1
      f := (K.round, ef, mkConst (kitName k ++ `round))
  let hs := l.foldl (fun r (f, hf, a, b, h) => mkAppN (mkConst ``Steps.cons) #[en, f, hf, a, b, eM, h, r]) (mkApp2 (mkConst ``Steps.nil) en eM)
  let cN (n : Name) := mkConst n
  let hk := mkApp2 (mkConst ``Eq.refl [1]) tN ek
  let hkF := mkApp3 (cN ``Nat.le_of_ble_eq_true) (mkApp (cN ``Dred.Conf.k) eC) (mkApp (cN ``Dred.Conf.nF) eC) rflT
  let hn := mkApp3 (cN ``Nat.le_of_ble_eq_true) en (eN 40) rflT
  let hl := mkAppN (cN ``left_of) #[eC, en, eW, hk, hkF, hn, toExpr st, toExpr q.xs.toList, toExpr q.sw, prs, hpr, hp,
    e0, s1.e, s2.e, eL, eM, h0, h1, h2, h3, hs]
  addThm (ns ++ `rest) (mkApp3 (cN ``Left) eC en eM) hl
  let hl := mkConst (ns ++ `rest)
  let pf ← match ct with
    | none =>
      let hi ← addCheck (ns ++ `inner) (mkApp (cN ``Dred.Conf.hasInner) eC)
      pure (mkAppN (cN ``reducible_plain) #[eC, hv, hi, en, hl])
    | some (r, cc, _, es) =>
      let ns := nc
      let W := r.q.W; let eW := eN W
      let cx := Expr.app (cN ``Dred.Conf.flipRp) eC
      -- the changed configuration, its labels, and the theorem that uses the checks
      let (exs, emu, efd, eLa, pf9, pfW, fin) ← match cc with
        | .inl cc => do
          let ecc := mkConst (ns ++ `cert); addDef (ns ++ `cert) (cN ``CCert) (toExpr cc)
          let hc ← addCheck (ns ++ `ok) (mkApp2 (cN ``CCert.ok) ecc eC)
          let fld (f : Name) := mkApp (cN f) ecc
          pure (fld ``CCert.xs, fld ``CCert.mu, fld ``CCert.fd, toExpr (Near.labels cc.al cc.be cc.rp cc.xs.length),
            (fun (L hL h9 : Expr) => mkAppN (cN ``CCert.ringOK_of) #[eC, hv', ecc, L, hL, h9]),
            (fun (xs' L hx hL hr : Expr) => mkAppN (cN ``CCert.sep_of) #[eC, hv', ecc, xs', L, toExpr r.sep, hx, hL, hr]),
            (fun (h9 hr hd : Expr) => mkAppN (cN ``reducible_contract) #[eC, hv, ecc, hc, h9, toExpr r.sep, hr, hd]))
        | .inr facts => do
          let facts := toExpr facts
          let [dx, dy] := r.xs | throwError "{ns}: two edges expected"
          let [p] := r.new | throwError "{ns}: one new edge expected"
          let (x, y, p, mu, fd, W) := (eN dx, eN dy, toExpr p, toExpr r.mu, toExpr r.fd, toExpr r.sep)
          let hf ← addCheck (ns ++ `ok) (mkAppN (cN ``Dred.Conf.flipOK) #[eC, x, y, facts, fd, p])
          let (rp, al, be) := (mkApp cx y, toExpr [0, 0], toExpr [1, 1])
          pure (toExpr r.xs, mu, fd, toExpr (Near.labels [0, 0] [1, 1] (C.flipRp dy) 2),
            (fun (L hL h9 : Expr) => mkAppN (cN ``Near.mc9F_of) #[eC, hv', toExpr r.xs, rp, al, be, mu, fd, L, hL, h9]),
            (fun (xs' L hx hL hr : Expr) => mkAppN (cN ``Near.mcW_of) #[eC, hv', toExpr r.xs, xs', rp, al, be, fd, L, W, hx, hL, hr]),
            (fun (h9 hr hd : Expr) => mkAppN (cN ``Map.reducible_flip) #[eC, hv, x, y, facts, mu, fd, p, W, hf, h9, hr, hd]))
      let hL := mkApp2 (mkConst ``Eq.refl [1]) tP eLa
      let h9 ← addCheck (ns ++ `ring) (mkApp4 (cN ``Near.mc9P) eC eLa emu efd)
      let xs' := toExpr (r.xs.map C.eC)
      let hr ← addCheck (ns ++ `sep) (mkAppN (cN ``Near.mcWP) #[eC, exs, xs', eLa, efd, toExpr r.sep])
      let hx := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) tN) xs'
      let emu := toExpr r.mu; let esep := r.new.foldr (fun p l => mkApp3 (mkConst ``List.cons [0]) tNN (toExpr p) l) (mkApp (cN ``Dred.pairsOf) (toExpr r.sep))
      let R := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) (mkApp (mkConst ``List [0]) tNN) (mkApp (mkConst ``List [0]) tNN) (mkApp (mkConst ``List [0]) tNN)
        (mkApp2 (mkConst ``instHAppendOfAppend [0]) (mkApp (mkConst ``List [0]) tNN) (mkApp (mkConst ``List.instAppend [0]) tNN)) esep
        (mkApp2 (cN ``ringR) emu ek)
      let pl := #[toExpr r.st, toExpr r.xs', toExpr r.ph, toExpr r.q.sw]
      let hp ← addCheck (ns ++ `plan) (mkAppN (cN ``cplanOKQ) (#[R, emu, eW, ek] ++ pl))
      let hM ← addVal (ns ++ `none) (and' eM (mkApp3 (cN ``Glue.proj) eW en es[3]!)) (eN 0)
      let hd := mkAppN (cN ``cred_of) (#[eC, en, eM, hl, esep, emu, eW] ++ pl ++ #[hp] ++ es ++ #[hM])
      pure (fin (pf9 eLa hL h9) (pfW xs' eLa hx hL hr) hd)
  return (hv', pf)

/-- everything about configuration `j` of the table -/
def reducible (j : Nat) : CoreM Unit := do
  let c := lineOf j
  let ns := (`FCT.Cfg).str s!"R{j}"; let nC := (`FCT.Cfg).str s!"c{j}"; let eC := mkConst nC
  let (hv, pf) ← reducibleOf ns nC (Cfg.toConf (Cfg.table.getD j default)) (Plan.merged c []) fun left => do
    if let some (x, y) := Cfg.exchanges.lookup j then return .exchange c x y
    if left == 0 then return .none
    let some X := (Cfg.contractions.lookup j).orElse fun _ => Plan.contraction c left 8 | throwError "{ns}: no contraction found"
    return .contract (Plan.merged c X) X
  let hg ← addCheck (ns ++ `good) (mkApp (mkConst ``Near.good) eC)
  addThm ((`FCT.Cfg).str s!"usable{j}") (mkApp (mkConst ``Near.Usable) eC) (mkAppN (mkConst ``Near.Usable.mk) #[eC, hv, hg, pf])

/-- `reduce_configs a to b` handles the configurations `a, …, b`. -/
syntax "reduce_configs" num "to" num : command
elab_rules : command
  | `(reduce_configs $a to $b) => liftCoreM <| withOptions (Elab.async.set · false) do
    for j in [a.getNat : b.getNat + 1] do reducible j

/-- `join_configs l` puts the theorems of the configurations in the list `l` together: `usable : ∀ C ∈ l, Usable C`. -/
syntax "join_configs" ident : command
elab_rules : command
  | `(join_configs $l) => do
    let ns ← getCurrNamespace
    liftCoreM do
      let tC := mkConst ``Dred.Conf
      let L ← realizeGlobalConstNoOverload l
      let some (_, cs) := ((← getConstInfo L).value?.bind Expr.listLit?) | throwError "join_configs: a list of configurations expected"
      let (pf, _) := cs.reverse.foldl (fun (pf, l) c =>
        let j := (c.constName!.getString!.drop 1).toString
        (mkApp4 (mkConst ``usable_cons) c l (mkConst ((`FCT.Cfg).str s!"usable{j}")) pf, mkApp3 (mkConst ``List.cons [0]) tC c l))
        (mkConst ``usable_nil, mkApp (mkConst ``List.nil [0]) tC)
      addThm (ns ++ `usable) (mkApp (mkConst ``AllUsable) (mkConst L)) pf

end FCT.Bulk
