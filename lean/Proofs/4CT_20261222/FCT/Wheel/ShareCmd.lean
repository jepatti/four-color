module

public import FCT.Wheel.Settled
public import FCT.Wheel.Setup
public meta import FCT.Wheel.Settled
public meta import FCT.Wheel.Setup
public meta import FCT.Wheel.Krfl
public meta import Tool.Settle

/-!
# The commands for a share rule as a second round

They run after `hub_data` for the list `rules ++ share`, in the same namespace. `share_data n rules share k` finds how the words of every
line are settled and prepares `k` kernel checks, `share_check n k i j` runs the checks `i, …, j - 1`, and `share_settled` puts them together.
-/
public meta section

namespace FCT.Wheel.Setup
open Lean Elab Command FCT.Near FCT.Dred FCT.LD FCT.Cfg FCT.Map

deriving instance ToExpr for Sp

def toSp : Tool.STree → Sp
  | .quiet => .quiet
  | .low => .low
  | .red => .red
  | .split u a b c d e => .split u (toSp a) (toSp b) (toSp c) (toSp d) (toSp e)

/-- a list of numbers, read back from its definition -/
partial def natList (e : Expr) : Option (List ℕ) :=
  match e.getAppFnArgs with
  | (``List.cons, #[_, a, l]) => do return (← a.nat? <|> a.rawNatLit?) :: (← natList l)
  | (``List.nil, _) => some []
  | _ => none

syntax "share_data" num ident ident num : command
elab_rules : command
  | `(share_data $sn $srs $ssh $sk) => do
    let n := sn.getNat; let k := sk.getNat
    let i (s : Name) := mkIdent s
    let rules ← evalC (List FCT.Map.Rule) (← liftCoreM <| realizeGlobalConstNoOverload srs)
    let share ← evalC (List FCT.Map.Rule) (← liftCoreM <| realizeGlobalConstNoOverload ssh)
    let some C := (← getConstInfo ((← getCurrNamespace) ++ `C)).value?.bind natList | throwError "share_data: run hub_data first"
    let codes (l : List Pat) := l.map (code 0)
    let P0 := codes (recvs n (tabOf n rules)); let G0 := codes (sends n (tabOf n rules))
    let R0 := codes (recvs n (tabOf n share)); let S := codes (sends n (tabOf n share))
    let all (l : List ℕ) := ((turnsT n l).map Tool.codeOf).toArray
    let (P, G, R, C) := (all (P0 ++ R0), all G0, all R0, all C)
    let mut W := #[]
    for J in S do
      match Tool.settle n (10 * n - 60) J R P G C with
      | none => throwError "share_data: a country that fits line {W.size} may be sent too much"
      | some t => W := W.push (J, toSp t)
    let nats := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    lit `sG nats (toExpr G0)
    lit `sR nats (toExpr R0)
    lit `tsG (mkConst ``Tr) (toExpr (buildT false (n - 1) (turnsT n G0)))
    lit `tsR (mkConst ``Tr) (toExpr (buildT false (n - 1) (turnsT n R0)))
    lit `W (toTypeExpr (List (ℕ × Sp))) (toExpr W.toList)
    lit `step (mkConst ``Nat) (toExpr ((W.size + k - 1) / k))
    elabCommand (← `(command| theorem $(i `eS) : (sends $sn (tabOf $sn $srs)).map (code 0) = $(i `sG) := by krfl))
    elabCommand (← `(command| theorem $(i `len) : ((recvs $sn (tabOf $sn $srs)).map (code 0)).length = $(Syntax.mkNatLit P0.length) := by decide +kernel))
    elabCommand (← `(command| theorem $(i `eR) : List.drop $(Syntax.mkNatLit P0.length) $(i `P) = $(i `sR) := by decide +kernel))
    elabCommand (← `(command| theorem $(i `eW) : List.drop (List.length $(i `sG)) $(i `G) = ($(i `W)).map Prod.fst := by decide +kernel))
    elabCommand (← `(command| theorem $(i `etG) : build ($sn - 1) (turns $sn $sn $(i `sG)) = $(i `tsG) := by krfl))
    elabCommand (← `(command| theorem $(i `etR) : build ($sn - 1) (turns $sn $sn $(i `sR)) = $(i `tsR) := by krfl))
    elabCommand (← `(command| theorem $(i `lines_ok) : ($ssh).all (fun R => direct $sn R || R.cons.any (fun c => Nat.beq c.1 0 && !FCT.Map.inR (FCT.Map.cap $sn) c)) = true := by
      decide +kernel))
    elabCommand (← `(command| /-- one line and the way its words are settled -/
      noncomputable def $(i `line) (x : ℕ × Sp) : Bool := x.2.ok ($sn - 1) (grid (4 * $sn + 1)) ($(i `data)).K.T $(i `tsR) ($(i `data)).tP $(i `tsG) ($(i `data)).tC x.1))

/-- `share_check i s`: part `i` of the lines, in `s` kernel computations -/
syntax "share_check" num num : command
elab_rules : command
  | `(share_check $i $s) => do
    let h ← checks s!"v{i.getNat}" s.getNat fun j =>
      `((($(mkIdent `W)).drop ($(mkIdent `step) * $(Syntax.mkNatLit (i.getNat * s.getNat + j))) |>.take $(mkIdent `step)).all $(mkIdent `line))
    elabCommand (← `(command| theorem $(mkIdent (.mkSimple s!"v{i.getNat}")) : ∀ j < $s,
      ((($(mkIdent `W)).drop ($(mkIdent `step) * ($(Syntax.mkNatLit (i.getNat * s.getNat)) + j))).take $(mkIdent `step)).all $(mkIdent `line) = true := $h))

/-- `share_settled n rules share cfgs k s` puts the `k` parts together. -/
syntax "share_settled" num ident ident ident num num : command
elab_rules : command
  | `(share_settled $n $rs $sh $cf $k $s) => do
    let i (s : Name) := mkIdent s
    let v ← parts ((List.range k.getNat).map fun j => i (.mkSimple s!"v{j}"))
    elabCommand (← `(command| theorem $(i `settled) (h : ∀ C ∈ $cf, Usable C) : FCT.Map.Settled $n $rs $sh :=
      settled_ok $(i `data) rfl $(i `pos_ok) (by decide) ($(i `noFit) h) $(i `eS) ((split_codes $(i `codes_ok) $(i `eS) $(i `len)).1.trans $(i `eR))
        ((split_codes $(i `codes_ok) $(i `eS) $(i `len)).2.trans $(i `eW)) $(i `etG) $(i `etR) $(i `lines_ok)
        (List.all_eq_true.mp (all_chunks (p := $(i `line)) $(i `step) $(Syntax.mkNatLit (k.getNat * s.getNat)) (by decide +kernel) (by decide +kernel)
          (lt_split (k := $k) (s := $s) $v)))))
end FCT.Wheel.Setup
