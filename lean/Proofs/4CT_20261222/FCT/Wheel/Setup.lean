module

public import FCT.Wheel.HubOK
public import FCT.Wheel.Rows
public import FCT.Wheel.Bounds
public import FCT.Wheel.BigHub
public import FCT.Near.Use
public import FCT.Near.Big
public import FCT.Near.Outlet
public meta import FCT.Wheel.HubOK
public meta import FCT.Wheel.Rows
public meta import FCT.Wheel.BigHub
public meta import FCT.Near.Use
public meta import FCT.Near.Big
public meta import FCT.Near.Outlet
public meta import FCT.Wheel.Krfl
public meta import FCT.Cfg.Make
public meta import Tool.Search
public meta import Lean.Elab.Command
public meta import Lean.Elab.Deriving

/-!
# The command `hub_data`

`hub_data n rules cfgs k` runs the search of `Tool.Search` for hubs of degree `n` with the list `rules` and the
configurations `cfgs`, and defines what it finds: the placements `E`, the codes, the trees, the spoke table, and `k` ranges
`cut 0, ..., cut k`. The kernel checks all of it (`data : Checked n (tabOf n rules) (patsOf E)`), so nothing here is trusted.
-/
public meta section

namespace FCT.Wheel.Setup
open Lean Elab Command FCT.Near FCT.Dred FCT.LD

deriving instance ToExpr for Ent
deriving instance ToExpr for Tr
deriving instance ToExpr for Task

open FCT.Cfg (evalC)

/-- all placements around hubs of degree `n`: configuration, dart, mirrored?, letters -/
def cands (cfgs : List Conf) (n : ℕ) : Array (ℕ × ℕ × Bool × List (ℕ × ℕ)) := Id.run do
  let mut out := #[]
  let mut j := 0
  for C in cfgs do
    let c := fnP C
    let mut seen : List ℕ := []
    for h in List.range C.m do
      if seen.contains (c.F h) then continue
      if c.F h < c.k && !(c.inner h && !c.inner (c.n h)) then continue
      seen := c.F h :: seen
      match c.dev n h with
      | none => pure ()
      | some P =>
        if okP n P then out := out.push (j, h, false, P)
        let Q := mir n P
        if okP n Q && Q.all (fun c => c.1 != 0) then out := out.push (j, h, true, Q)
    j := j + 1
  return out

def putT (m0 : ℕ) (f : Tr → Tr) : Tr → Tr
  | .nil => .cons m0 (f .nil) .nil
  | .one => .one
  | .cons m s t => if m == m0 then .cons m (f s) t else .cons m s (putT m0 f t)

def insT (C : Bool) : ℕ → ℕ → Tr → Tr
  | 0, K, t => if C then (if K == 0 then .one else match t with | .one => .one | t => .cons K .nil t) else .cons K .nil t
  | k + 1, K, t => if C && K == 0 then .one else putT (K &&& 31) (insT C k (K >>> 5)) t

def buildT (C : Bool) (k : ℕ) (l : List ℕ) : Tr := l.foldr (fun K t => insT C k K t) .nil

def turnsT (n : ℕ) (l : List ℕ) : List ℕ := (List.range n).foldl (fun t r => l.map (Tool.rot n r) ++ t) []

def lit (n : Name) (ty v : Expr) : CommandElabM Unit := do
  let n := (← getCurrNamespace) ++ n
  liftCoreM <| addDecl (forceExpose := true) (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .regular 0, safety := .safe })
  modifyEnv (addNoncomputable · n)

/-- placements as entries, by configuration and dart -/
def group (l : Array (ℕ × ℕ × Bool × List (ℕ × ℕ))) : List (ℕ × List Ent) := Id.run do
  let mut E : Array (ℕ × List Ent) := #[]
  for (j, h, m, L) in l do
    let e : Ent := if m then ⟨h, [], [L]⟩ else ⟨h, [L], []⟩
    match E.back? with
    | some (j', es) =>
      match j' == j, es.getLast? with
      | true, some e' =>
        if e'.h == h then E := E.pop.push (j, es.dropLast ++ [⟨h, e'.A ++ e.A, e'.B ++ e.B⟩])
        else E := E.pop.push (j, es ++ [e])
      | _, _ => E := E.push (j, [e])
    | none => E := E.push (j, [e])
  return E.toList

/-- the proof of `∀ i < k, …` from proofs for `0, …, k - 1` -/
def parts (l : List (TSyntax `term)) : CommandElabM (TSyntax `term) := do
  l.foldlM (fun h p => `(lt_cons $h $p)) (← `(lt_nil))

/-- how many rules one kernel computation of the rule table takes -/
def piece : ℕ := 100

syntax "hub_data" num ident ident num num : command
elab_rules : command
  | `(hub_data $sn $srs $scf $sk $su) => do
    let n := sn.getNat; let k := sk.getNat; let p := if n < 7 then 4 else 6
    let tabN ← liftCoreM <| realizeGlobalConstNoOverload srs
    let cfN ← liftCoreM <| realizeGlobalConstNoOverload scf
    let rules ← evalC (List FCT.Map.Rule) tabN
    for R in rules do
      unless named R.cons (names false n R (1, 0)).1 && named R.cons (names false n R (0, 0)).1 do
        throwError "hub_data: a rule reaches beyond the second neighbors of a hub of degree {n}"
    let tab := tabOf n rules
    let cfgs ← evalC (List Conf) cfN
    let all := cands cfgs n
    let mut seen : Std.HashSet ℕ := {}
    let mut cs := #[]
    for x in all do
      let K := code 0 (pat x.2.2.2)
      let r := (Array.range n).foldl (fun b r => min b (Tool.rot n r K)) K
      if !seen.contains r then seen := seen.insert r; cs := cs.push (x, K)
    let P := (recvs n tab).map (code 0); let G := (sends n tab).map (code 0)
    let f := Tool.Hub.find ⟨n, P.toArray, G.toArray, cs.map (·.2)⟩ p
    if !f.bad.isEmpty then throwError "hub_data: a word of degree {n} has too much charge; ranges {f.bad}"
    let EL := group (f.used.map (fun i => cs[i]!.1))
    let C := (patsOf EL).map (code 0)
    let A := if n == 5 then 10 else 0
    let sh := if n == 11 then 4 else 3
    -- the last spoke first, then the letters behind the spokes, from any of them on
    let uss := (Tool.Hub.ords n).toList.map (fun o => o.toList.map (· + 1 - n))
    let us' := (Tool.Hub.nearOrd ⟨n, #[], #[], #[]⟩).toList.filter (fun u => u ≥ sh) |>.map (· - sh)
    let F := (List.range 125).foldl (fun x i => x + (f.F[i]! <<< (3 * i))) 0
    let K : Task := ⟨uss, f.ord, 10 * n + A - 60, A, f.D, F, p, 0, 0⟩
    let M := ((List.range (5 * n)).filter (fun u => (P ++ G).any (fun x => (x >>> (5 * u)) % 32 != 0))).foldl
      (fun m u => m ||| (31 <<< (5 * u))) (2 ^ (5 * sh) - 1)
    let nats := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    let nat := mkConst ``Nat
    lit `E (toTypeExpr (List (ℕ × List Ent))) (toExpr EL)
    lit `K (mkConst ``Task) (toExpr K)
    lit `P nats (toExpr P)
    lit `G nats (toExpr G)
    lit `C nats (toExpr C)
    lit `us3 nats (toExpr us')
    lit `M nat (toExpr M)
    lit `tP (mkConst ``Tr) (toExpr (buildT false (n - 1) (List.replicate A 0 ++ turnsT n P)))
    lit `tG (mkConst ``Tr) (toExpr (buildT false (n - 1) (turnsT n G)))
    lit `tC (mkConst ``Tr) (toExpr (buildT true (n - 1) (turnsT n C)))
    lit `cuts nats (toExpr (Tool.cuts f.cost k).toList)
    lit `per nat (toExpr ((EL.length + su.getNat - 1) / su.getNat))
    let i (s : Name) := mkIdent s
    let q (x : ℕ) := Syntax.mkNatLit x
    let m := (rules.length + piece - 1) / piece
    let mut h ← `(row_end (k := $(q piece)) (i := $(q m)) (by decide +kernel))
    let mut eP ← `(([] : List ℕ)); let mut eG ← `(([] : List ℕ))
    for j in (List.range m).reverse do
      let (pj, gj, _) := ruleCodes n ((rules.drop (piece * j)).take piece)
      let nm (s : String) := Name.mkSimple s!"{s}{j}"
      lit (nm "P") nats (toExpr pj)
      lit (nm "G") nats (toExpr gj)
      elabCommand (← `(command| theorem $(i (nm "rules")) : ruleCodes $sn (List.take $(q piece) (List.drop ($(q piece) * $(q j)) $srs)) =
        ($(i (nm "P")), $(i (nm "G")), true) := by decide +kernel))
      h ← `(row_step (k := $(q piece)) (i := $(q j)) $(i (nm "rules")) $h)
      eP ← `($(i (nm "P")) ++ $eP); eG ← `($(i (nm "G")) ++ $eG)
    elabCommand (← `(command| theorem $(i `table_ok) : Codes $sn (tabOf $sn $srs) (patsOf $(i `E)) $(i `P) $(i `G) $(i `C) = true ∧
      FCT.Map.posOK $sn (tabOf $sn $srs) = true := codes_of_row (k := $(q piece)) (p := $eP) (g := $eG) $h (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    elabCommand (← `(command| theorem $(i `codes_ok) : Codes $sn (tabOf $sn $srs) (patsOf $(i `E)) $(i `P) $(i `G) $(i `C) = true := $(i `table_ok).1))
    elabCommand (← `(command| theorem $(i `eP) : build ($sn - 1) (pad (Task.A $(i `K)) (turns $sn $sn $(i `P))) = $(i `tP) := by krfl))
    elabCommand (← `(command| theorem $(i `eG) : build ($sn - 1) (turns $sn $sn $(i `G)) = $(i `tG) := by krfl))
    elabCommand (← `(command| theorem $(i `eC) : buildC ($sn - 1) (turns $sn $sn $(i `C)) = $(i `tC) := by krfl))
    elabCommand (← `(command| theorem $(i `lay) : (Task.uss $(i `K)).all (Layout (4 * $sn + 1)) = true := by decide +kernel))
    elabCommand (← `(command| theorem $(i `lay3) : Layout $(q (5 * n - sh)) $(i `us3) = true := by decide +kernel))
    lit `CW nats (toExpr ((turnsT n C).filter (fun K => K &&& M == K)))
    elabCommand (← `(command| theorem $(i `eCW) : within $(i `M) (turns $sn $sn $(i `C)) = $(i `CW) := by krfl))
    for j in List.range 25 do
      elabCommand (← `(command| theorem $(i (.mkSimple s!"cap{j}")) : capsPart $(i `us3) (Task.Ft $(i `K)) $(q (sh - 3)) $(i `P) $(i `G) $(i `CW) $(q j) = true := by
        decide +kernel))
    let hc ← parts ((List.range 25).map fun j => i (.mkSimple s!"cap{j}"))
    elabCommand (← `(command| theorem $(i `caps_ok) : caps $(i `us3) (Task.D $(i `K)) (Task.Ft $(i `K)) $(q (sh - 3)) $(i `P) $(i `G)
      (within $(i `M) (turns $sn $sn $(i `C))) = true := by
        rw [$(i `eCW):ident]; exact caps_mk (by decide +kernel) $hc))
    elabCommand (← `(command| theorem $(i `pos_ok) : FCT.Map.posOK $sn (tabOf $sn $srs) = true := $(i `table_ok).2))
    elabCommand (← `(command| /-- the checked data of this hub -/
      noncomputable def $(i `data) : Checked $sn (tabOf $sn $srs) (patsOf $(i `E)) where
        K := $(i `K)
        P := $(i `P)
        G := $(i `G)
        C := $(i `C)
        tP := $(i `tP)
        tG := $(i `tG)
        tC := $(i `tC)
        us' := $(i `us3)
        N := $(q (5 * n - sh))
        j := $(q (sh - 3))
        M := $(i `M)
        hn := by decide
        hT := by decide +kernel
        codes := $(i `codes_ok)
        eP := $(i `eP)
        eG := $(i `eG)
        eC := $(i `eC)
        hN := by decide
        lay := $(i `lay)
        lay' := $(i `lay3)
        caps := $(i `caps_ok)))

/-- `s` theorems `nm_0, …`, each with its own kernel computation, whose memory is free again before the next one starts -/
def checks (nm : String) (s : ℕ) (f : ℕ → CommandElabM (TSyntax `term)) : CommandElabM (TSyntax `term) := do
  let l ← (List.range s).mapM fun j => do
    let x := mkIdent (.mkSimple s!"{nm}_{j}")
    elabCommand (← `(command| theorem $x : $(← f j) = true := by decide +kernel))
    return x
  parts l

/-- `hub_walk i s`: part `i` of the search, in `s` kernel computations -/
syntax "hub_walk" num num : command
elab_rules : command
  | `(hub_walk $i $s) => do
    let q (x : ℕ) := Syntax.mkNatLit x
    let (d, c) := (mkIdent `data, mkIdent `cuts)
    let i := i.getNat; let k := s.getNat
    let cut (j : ℕ) := `(($c).getD $(q j) 0)
    let l ← (List.range k).mapM fun j => do
      let x := mkIdent (.mkSimple s!"w{i}_{j}")
      elabCommand (← `(command| theorem $x : $(d).Range $(← cut (i * k + j)) $(← cut (i * k + j + 1)) := $(d).range (by decide +kernel)))
      return x
    let h ← parts l
    elabCommand (← `(command| theorem $(mkIdent (.mkSimple s!"w{i}")) : $(d).Range ($(c).getD $(q (i * k)) 0) ($(c).getD $(q ((i + 1) * k)) 0) :=
      $(d).join (fun j => $(c).getD ($(q (i * k)) + j) 0) $s (by decide) $h))

/-- `hub_use n cfgs i s`: part `i` of the placements, in `s` kernel computations: the configurations do lie around the hub that way -/
syntax "hub_use" num ident num num : command
elab_rules : command
  | `(hub_use $n $cf $i $s) => do
    let h ← checks s!"u{i.getNat}" s.getNat fun j => `(useChunk $cf $n $(mkIdent `per) $(Syntax.mkNatLit (i.getNat * s.getNat + j)) $(mkIdent `E))
    elabCommand (← `(command| theorem $(mkIdent (.mkSimple s!"u{i.getNat}")) : ∀ j < $s,
      useChunk $cf $n $(mkIdent `per) ($(Syntax.mkNatLit (i.getNat * s.getNat)) + j) $(mkIdent `E) = true := $h))

/-- `hub_bound n rules cfgs k s k' s'` puts the `k` parts of the search and the `k'` parts of the placements together. -/
syntax "hub_bound" num ident ident num num num num : command
elab_rules : command
  | `(hub_bound $n $rs $cf $k $s $k' $s') => do
    let q (x : ℕ) := Syntax.mkNatLit x
    let i (s : Name) := mkIdent s
    let w ← parts ((List.range k.getNat).map fun j => i (.mkSimple s!"w{j}"))
    let u ← parts ((List.range k'.getNat).map fun j => i (.mkSimple s!"u{j}"))
    elabCommand (← `(command| theorem $(i `noFit) (h : ∀ C ∈ $cf, Usable C) : ∀ P ∈ patsOf $(i `E), FCT.Cap.NoFitR $n P :=
      noFit_chunks h (k := $(i `per)) (m := $(q (k'.getNat * s'.getNat))) (by decide +kernel) (lt_split (k := $k') (s := $s') $u)))
    elabCommand (← `(command| theorem $(i `bound) (h : ∀ C ∈ $cf, Usable C) : (FCT.Map.Scheme.ofRules $rs).Bound (· = $n) :=
      bound_std $(i `data) $(i `pos_ok) (by decide) ($(i `data).join (fun j => $(i `cuts).getD (j * $s) 0) $k (by decide) $w) ($(i `noFit) h)))

/-- `big_data rules cfgs`: the placements `E` needed at hubs of degree 12 and more, and the search over the letters around
one spoke -/
syntax "big_data" ident ident : command
elab_rules : command
  | `(big_data $srs $scf) => do
    let tb := tabBig (← evalC (List FCT.Map.Rule) (← liftCoreM <| realizeGlobalConstNoOverload srs))
    let cfgs ← evalC (List Conf) (← liftCoreM <| realizeGlobalConstNoOverload scf)
    let ca := (cfgs.map fnP).toArray
    let all := (cands cfgs 11).flatMap (fun x =>
      let c := ca.getD x.1 ⟨0, 0, id, id, id, id, id⟩
      if x.2.2.1 || !beside c x.2.1 || x.2.2.2.any (fun c => c.1 == 0) then #[] else
      let Q := mir 11 (FCT.Near.next x.2.2.2)
      if okP 11 Q && okP 11 (FCT.Near.next x.2.2.2) && Q.all (fun c => c.1 != 0) &&
          x.2.2.2.all (fun c => inner c.1 && FCT.Map.rotP 11 1 c.1 != 22) then #[x, (x.1, x.2.1, true, Q)] else #[x])
    let item (f : ℕ → ℕ) (l : List Pat) : Array Tool.Item := (l.map (code 0)).toArray.mapIdx (fun i K => ⟨K, f i⟩)
    let P := item (fun _ => 0) (FCT.Map.bigPats tb)
    -- every placement at every spoke where it does not run around the hub
    let C := (all.mapIdx (fun i x => (List.range 11).flatMap (fun r : ℕ => ([(r : ℤ), (r : ℤ) - 11].filter (fun d =>
      x.2.2.2.all (fun c => slot r d c.1))).map (fun _ => (⟨code 0 (FCT.Cap.rotPat 11 r (pat x.2.2.2)), i⟩ : Tool.Item))))).toList.flatten.toArray
    -- letters near spoke 0 first
    let near := (List.range 55).filter (fun u => P.any (fun i => (i.K >>> (5 * u)) % 32 != 0))
    let ord := [0, 1, 2, 3] ++ near.filter (4 ≤ ·)
    let (r, o) := Tool.dom P #[] C ord.toArray (some 5) { used := Array.replicate all.size false }
    if r.isSome then throwError "big_data: a spoke of a big hub can receive more than 5"
    let us := ((ord ++ (List.range 55).filter (fun u => !ord.contains u)).drop 4).map (· - 4)
    let used := (Array.range all.size).filter (fun i => o.used[i]!)
    lit `E (toTypeExpr (List (ℕ × List Ent))) (toExpr (group (used.map (fun i => all[i]!))))
    lit `us (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (toExpr us)
    let i (s : Name) := mkIdent s
    elabCommand (← `(command| theorem $(i `use_ok) : ($(i `E)).all (useBig $scf) = true := by decide +kernel))
    let rules ← evalC (List FCT.Map.Rule) (← liftCoreM <| realizeGlobalConstNoOverload srs)
    let q (x : ℕ) := Syntax.mkNatLit x
    let m := (rules.length + piece - 1) / piece
    let mut h ← `(big_end (k := $(q piece)) (i := $(q m)) (by decide +kernel))
    for j in (List.range m).reverse do
      let nm (s : String) := Name.mkSimple s!"{s}{j}"
      lit (nm "B") (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (toExpr (bigCodes ((rules.drop (piece * j)).take piece)).1)
      elabCommand (← `(command| theorem $(i (nm "rules")) : bigCodes (List.take $(q piece) (List.drop ($(q piece) * $(q j)) $srs)) =
        ($(i (nm "B")), true) := by decide +kernel))
      h ← `(big_step (k := $(q piece)) (i := $(q j)) $(i (nm "rules")) $h)
    lit `B (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (toExpr (bigCodes rules).1)
    elabCommand (← `(command| theorem $(i `codes_ok) : bigCodes (List.drop ($(q piece) * 0) $srs) = ($(i `B), true) :=
      Eq.trans $h (by decide +kernel)))
    elabCommand (← `(command| theorem $(i `big_ok) : bigOK $(i `us) 5 $(i `B) (patsBig $(i `E)) = true := by decide +kernel))
    elabCommand (← `(command| theorem $(i `bound) (h : ∀ C ∈ $scf, Usable C) : (FCT.Map.Scheme.ofRules $srs).Bound (12 ≤ ·) :=
      bound_big h $(i `codes_ok) $(i `big_ok) $(i `use_ok)))
end FCT.Wheel.Setup
