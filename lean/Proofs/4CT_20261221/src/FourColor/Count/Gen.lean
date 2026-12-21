import FourColor.Count.Check
import Lean.Elab.Deriving.ToExpr

/-!
# Build-time literals

`gen_ctree n := e` and `gen_wtree n := e` evaluate `e` with compiled code during elaboration and
add `def n` whose body is the resulting value as a literal term.  The kernel then never re-runs
the computation inside a later `decide`; a separate kernel equation ties the literal back to its
definition where soundness needs it.
-/

namespace FourColor
namespace Count

deriving instance Lean.ToExpr for Ctree
deriving instance Lean.ToExpr for WTree

open Lean Elab Command Meta

private def addLit (n : Name) (ty : Expr) (v : Expr) : CoreM Unit := do
  let d : DefinitionVal :=
    { name := n, levelParams := [], type := ty, value := v, hints := .regular 0, safety := .safe }
  addDecl (Declaration.defnDecl d) (forceExpose := true)  -- keep the literal body visible to importers (module system)

elab "gen_ctree " id:ident " := " val:term : command => do
  let n := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let ty := mkConst ``Ctree
    let e ← instantiateMVars (← Term.elabTermEnsuringType val ty)
    let r ← unsafe evalExpr Ctree ty e
    addLit n ty (toExpr r)

elab "gen_wtree " id:ident " := " val:term : command => do
  let n := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let ty := mkConst ``WTree
    let e ← instantiateMVars (← Term.elabTermEnsuringType val ty)
    let r ← unsafe evalExpr WTree ty e
    addLit n ty (toExpr r)

end Count
end FourColor
