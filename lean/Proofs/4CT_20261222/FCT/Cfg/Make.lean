module

public import FCT.Conf
public meta import FCT.Conf
public meta import Plan.Conf
public meta import Lean.Elab.Command
public meta import Lean.ToExpr
public meta import Lean.Elab.Deriving

public meta section

/-! The command `configurations t` defines the map `c j` of every line `j` of the table `t`, and their list `cfgs`.
`pick_configs n without a b …` defines the list `cfgs` of a proof and its line numbers `lines`: the first `n` lines of the table but not the lines `a`, `b`, …. -/
namespace FCT.Cfg
open Lean Elab Command FCT.Dred
deriving instance ToExpr for Conf

unsafe def evalU (α : Type) (c : Name) : CommandElabM α := do
  match (← getEnv).evalConst α (← getOptions) c with
  | .ok a => return a
  | .error e => throwError e
@[implemented_by evalU] opaque evalC (α : Type) (c : Name) : CommandElabM α

def toConf (x : Nat × List (List Nat)) : Conf :=
  let d := Tool.conf (Tool.RConf.of x)
  ⟨d.m, d.nL.toList, d.niL.toList, d.eL.toList, d.faceL.toList, d.ringL.toList, d.nF⟩

def addD (n : Name) (ty v : Expr) : CommandElabM Unit := do
  let d := Declaration.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .regular 0, safety := .safe }
  liftCoreM <| do addDecl d (forceExpose := true); compileDecl d

def addList (n : Name) (l : List Name) : CommandElabM Unit := do
  let ty := mkConst ``Conf
  addD n (mkApp (mkConst ``List [.zero]) ty)
    (l.foldr (fun n e => mkApp3 (mkConst ``List.cons [.zero]) ty (mkConst n) e) (mkApp (mkConst ``List.nil [.zero]) ty))

syntax "configurations" ident : command
elab_rules : command
  | `(configurations $t) => do
    let l ← evalC (List (Nat × List (List Nat))) (← liftCoreM <| realizeGlobalConstNoOverload t)
    let ns := (← getCurrNamespace)
    let ty := mkConst ``Conf
    let mut names := #[]
    for (x, j) in l.zipIdx do
      let n := ns ++ Name.mkSimple s!"c{j}"
      addD n ty (toExpr (toConf x)); names := names.push n
    addList (ns ++ `cfgs) names.toList

syntax "pick_configs" num ("without" num+)? : command
elab_rules : command
  | `(pick_configs $n $[without $l*]?) => do
    let l := (l.getD #[]).map (·.getNat)
    let ns ← getCurrNamespace
    let js := (List.range n.getNat).filter (!l.contains ·)
    addD (ns ++ `lines) (toTypeExpr (List ℕ)) (toExpr js)
    addList (ns ++ `cfgs) (js.map (fun j => (`FCT.Cfg).str s!"c{j}"))
end FCT.Cfg
