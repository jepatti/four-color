module

public import Wheels.Colors
public import Wheels.Rename
public import Around.Cmd
public meta import Wheels.Colors
public meta import Wheels.Rename
public meta import Around.Cmd

public meta section

/-!
# The command for single wheels

`reduce_wheels ws a to b`: after `reduce_table`, the wheels `ws[a], …, ws[b]` with the numbers of `Wheels.Map` are reducible too (`wheel a, …`).
-/

namespace Wheels.Single.Cmd
open Lean Elab Command FCT FCT.Dred FCT.Cfg FCT.Wheel.Setup

syntax "reduce_wheels" ident num "to" num : command
elab_rules : command
  | `(reduce_wheels $ws $a to $b) => do
    let l ← evalC (List (List ℕ)) (← liftCoreM <| realizeGlobalConstNoOverload ws)
    for j in [a.getNat : b.getNat + 1] do
      let w := l.getD j []
      let W := (ofSizes w).conf
      let i (s : String) := mkIdent (.mkSimple s!"{s}{j}")
      let c := i "c"
      let C ← evalC Conf (← liftCoreM <| realizeGlobalConstNoOverload c)
      lit (i "w").getId (mkConst ``Conf) (toExpr W)
      lit (i "names").getId (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (toExpr (names W C (C.m - 1)))
      let q := Syntax.mkNatLit
      let sizes ← `([$((w.map q).toArray),*])
      elabCommand (← `(command| theorem $(i "same") : (ofSizes $sizes).conf = $(i "w") := by krfl))
      elabCommand (← `(command| theorem $(i "wheel") : FCT.Map.Reducible (ofSizes $sizes).conf := by
        rw [$(i "same"):ident]; exact reducible_rename (B := $c) (l := $(i "names")) (by decide +kernel) ($(i "usable")).red))

/-- `join_wheels ws`: all of them in one theorem -/
syntax "join_wheels" ident : command
elab_rules : command
  | `(join_wheels $ws) => do
    let l ← evalC (List (List ℕ)) (← liftCoreM <| realizeGlobalConstNoOverload ws)
    let mut h ← `(fun _ h => (List.not_mem_nil h).elim)
    for j in (List.range l.length).reverse do h ← `(List.forall_mem_cons.2 ⟨$(mkIdent (.mkSimple s!"wheel{j}")), $h⟩)
    elabCommand (← `(command| /-- **Every wheel of the list is reducible.** -/
      theorem $(mkIdent `reducible) : ∀ w ∈ $ws, FCT.Map.Reducible (ofSizes w).conf := $h))

end Wheels.Single.Cmd
