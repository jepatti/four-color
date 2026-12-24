module

public import Around.Basic
public meta import Around.Basic
public meta import FCT.Wheel.Setup
public meta import FCT.Bulk.RedCmd
public meta import FCT.Wheel.Krfl

public meta section

/-!
# Commands

* `reduce_table t a to b`: the configurations `c a, …, c b` that `configurations t` made from the table `t` are reducible (`usable a, …`).
  The contraction, if one is needed, is searched for; `using l` takes it from the list `l` for the lines named there.
* `join_table l`: the same for all configurations in the list `l`, in one theorem `usable`.
* `around_data n tab ext cfgs`: the search around a face of size `n` with the charge table `tab` and the extra patterns `ext`, as `hub_data` does it
  for the four color proofs. It proves `range : data.Range …` and `noFit` from `usable`.
-/

namespace Around.Cmd
open Lean Elab Command FCT FCT.Near FCT.Dred FCT.LD FCT.Cfg FCT.Wheel FCT.Wheel.Setup FCT.Bulk

syntax "reduce_table" ident num "to" num ("using" ident)? : command
elab_rules : command
  | `(reduce_table $t $a to $b $[using $u]?) => do
    let given ← match u with
      | some u => evalC (List (Nat × List (Nat × Nat))) (← liftCoreM <| realizeGlobalConstNoOverload u)
      | none => pure []
    let tn ← liftCoreM <| realizeGlobalConstNoOverload t
    let l ← evalC (List (Nat × List (List Nat))) tn
    let cur ← getCurrNamespace
    liftCoreM <| withOptions (Elab.async.set · false) do
      for j in [a.getNat : b.getNat + 1] do
        let line := l.getD j default
        let c := Tool.RConf.of line
        let ns := cur.str s!"R{j}"; let nC := tn.getPrefix.str s!"c{j}"; let eC := mkConst nC
        let (hv, pf) ← reducibleOf ns nC (toConf line) (Plan.merged c []) fun left => do
          if left == 0 then return .none
          let some X := (given.lookup j).orElse fun _ => Plan.contraction c left 8 | throwError "{ns}: no contraction found"
          return .contract (Plan.merged c X) X
        let hg ← addCheck (ns ++ `good) (mkApp (mkConst ``Near.good) eC)
        addThm (cur.str s!"usable{j}") (mkApp (mkConst ``Near.Usable) eC) (mkAppN (mkConst ``Near.Usable.mk) #[eC, hv, hg, pf])

syntax "join_table" ident : command
elab_rules : command
  | `(join_table $l) => do
    let ns ← getCurrNamespace
    liftCoreM do
      let tC := mkConst ``Dred.Conf
      let L ← realizeGlobalConstNoOverload l
      let some (_, cs) := ((← getConstInfo L).value?.bind Expr.listLit?) | throwError "join_table: a list of configurations expected"
      let (pf, _) := cs.reverse.foldl (fun (pf, l) c =>
        let j := (c.constName!.getString!.drop 1).toString
        (mkApp4 (mkConst ``usable_cons) c l (mkConst (c.constName!.getPrefix.str s!"usable{j}")) pf, mkApp3 (mkConst ``List.cons [0]) tC c l))
        (mkConst ``usable_nil, mkApp (mkConst ``List.nil [0]) tC)
      addThm (ns ++ `usable) (mkApp (mkConst ``AllUsable) (mkConst L)) pf

/-- the placements that the search uses; `none` if some way round the hub is left -/
def search (n : ℕ) (tab : List (Option FCT.Map.Cons × Option FCT.Map.Cons)) (ext : List Pat) (cfgs : List Conf) :
    Tool.Found × List (ℕ × List Ent) := Id.run do
  let mut seen : Std.HashSet ℕ := {}
  let mut cs := #[]
  for x in cands cfgs n do
    let K := code 0 (pat x.2.2.2)
    let r := (Array.range n).foldl (fun b r => min b (Tool.rot n r K)) K
    if !seen.contains r then seen := seen.insert r; cs := cs.push (x, K)
  let P := (recvs n tab).map (code 0); let G := (sends n tab).map (code 0)
  let f := Tool.Hub.find ⟨n, P.toArray, G.toArray, (ext.map (code 0)).toArray ++ cs.map (·.2)⟩ 4
  let e := ext.length
  return (f, group ((f.used.filter (e ≤ ·)).map (fun i => cs[i - e]!.1)))

syntax "around_data" num ident ident ident : command
elab_rules : command
  | `(around_data $sn $st $sx $sc) => do
    let n := sn.getNat
    let get (α : Type) (i : Ident) : CommandElabM α := do evalC α (← liftCoreM <| realizeGlobalConstNoOverload i)
    let tab ← get (List (Option FCT.Map.Cons × Option FCT.Map.Cons)) st
    let ext ← get (List Pat) sx
    let (f, EL) := search n tab ext (← get (List Conf) sc)
    if !f.bad.isEmpty then throwError "around_data: some way to surround a face of size {n} is left; ranges {f.bad}"
    let P := (recvs n tab).map (code 0); let G := (sends n tab).map (code 0); let C := (patsOf EL ++ ext).map (code 0)
    let A := if n == 5 then 10 else 0
    let sh := 3
    let uss := (Tool.Hub.ords n).toList.map (fun o => o.toList.map (· + 1 - n))
    let us' := (Tool.Hub.nearOrd ⟨n, #[], #[], #[]⟩).toList.filter (fun u => u ≥ sh) |>.map (· - sh)
    let F := (List.range 125).foldl (fun x i => x + (f.F[i]! <<< (3 * i))) 0
    let K : Task := ⟨uss, f.ord, 10 * n + A - 60, A, f.D, F, 4, 0, 0⟩
    let M := ((List.range (5 * n)).filter (fun u => (P ++ G).any (fun x => (x >>> (5 * u)) % 32 != 0))).foldl
      (fun m u => m ||| (31 <<< (5 * u))) (2 ^ (5 * sh) - 1)
    let nats := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    lit `E (toTypeExpr (List (ℕ × List Ent))) (toExpr EL)
    lit `K (mkConst ``FCT.Wheel.Task) (toExpr K)
    lit `P nats (toExpr P)
    lit `G nats (toExpr G)
    lit `C nats (toExpr C)
    lit `us nats (toExpr us')
    lit `M (mkConst ``Nat) (toExpr M)
    lit `tP (mkConst ``FCT.Wheel.Tr) (toExpr (buildT false (n - 1) (List.replicate A 0 ++ turnsT n P)))
    lit `tG (mkConst ``FCT.Wheel.Tr) (toExpr (buildT false (n - 1) (turnsT n G)))
    lit `tC (mkConst ``FCT.Wheel.Tr) (toExpr (buildT true (n - 1) (turnsT n C)))
    let i (s : Name) := mkIdent s
    let q (x : ℕ) := Syntax.mkNatLit x
    elabCommand (← `(command| theorem $(i `caps_ok) : caps $(i `us) (Task.D $(i `K)) (Task.Ft $(i `K)) 0 $(i `P) $(i `G)
      (within $(i `M) (turns $sn $sn $(i `C))) = true := by decide +kernel))
    elabCommand (← `(command| /-- the data of the search and their checks -/
      noncomputable def $(i `data) : Checked $sn $st (patsOf $(i `E) ++ $sx) where
        K := $(i `K)
        P := $(i `P)
        G := $(i `G)
        C := $(i `C)
        tP := $(i `tP)
        tG := $(i `tG)
        tC := $(i `tC)
        us' := $(i `us)
        N := $(q (5 * n - sh))
        j := 0
        M := $(i `M)
        hn := by decide
        hT := by decide +kernel
        codes := by decide +kernel
        eP := by krfl
        eG := by krfl
        eC := by krfl
        hN := by decide
        lay := by decide +kernel
        lay' := by decide +kernel
        caps := $(i `caps_ok)))
    elabCommand (← `(command| theorem $(i `range) : Checked.Range $(i `data) 0 (5 ^ (Task.p $(i `K))) := Checked.range $(i `data) (by decide +kernel)))
    elabCommand (← `(command| theorem $(i `used) : ∀ x ∈ $(i `E), useB $sc $sn x = true := by decide +kernel))

end Around.Cmd
