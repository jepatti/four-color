import Lean
import FourColor.FastHub.Check

/-!
# `rule_filter_def`

`rule_filter_def name : src at A with K` defines `name : List Rule` as the rules of the packed rule
list `src` that straddle the packed set `A` (`cmpB K.lw A`), in order. `src` is a constant whose value
is a list literal, a `let` over one, or an append of such constants (the `Rules{H}` chunk lists, or
an earlier `rule_filter_def`). The new list is built from the very terms of `src`, not printed and
parsed back, so the kernel compares it with `preB K.lw A src` by structure, and no proof depends on
this command: the filtered list is only used through equations the kernel checks (`kernel_rfl`).
-/

open Lean Elab Command Meta

namespace FourColor.FastHub

/-- The elements of a list-valued constant, through `let`, `++` and constant unfolding. -/
partial def ruleElems (e : Expr) : MetaM (Array Expr) := do
  let e := e.headBeta
  match e with
  | .letE _ _ v b _ => ruleElems (b.instantiate1 v)
  | .mdata _ b => ruleElems b
  | .const n us =>
    let some ci := (← getEnv).find? n | throwError "rule_filter_def: unknown {n}"
    let some v := ci.value? | throwError "rule_filter_def: {n} has no value"
    ruleElems (v.instantiateLevelParams ci.levelParams us)
  | _ =>
    if e.isAppOfArity ``HAppend.hAppend 6 then
      return (← ruleElems (e.getArg! 4)) ++ (← ruleElems (e.getArg! 5))
    else if e.isAppOfArity ``List.cons 3 then
      return #[e.getArg! 1] ++ (← ruleElems (e.getArg! 2))
    else if e.isAppOfArity ``List.nil 1 then
      return #[]
    else throwError "rule_filter_def: unexpected list term {e}"

/-- A natural-number literal. -/
partial def natLit (e : Expr) : MetaM Nat := do
  match e with
  | .lit (.natVal n) => return n
  | .mdata _ b => natLit b
  | .const n us =>
    let some ci := (← getEnv).find? n | throwError "rule_filter_def: unknown {n}"
    let some v := ci.value? | throwError "rule_filter_def: {n} has no value"
    natLit (v.instantiateLevelParams ci.levelParams us)
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then natLit (e.getArg! 1)
    else throwError "rule_filter_def: not a numeral {e}"

/-- The comparison code of a rule term `(part, c, m)`. -/
def ruleCode (e : Expr) : MetaM Nat := do
  let e := e.headBeta
  unless e.isAppOfArity ``Prod.mk 4 do throwError "rule_filter_def: not a rule {e}"
  let r := e.getArg! 3
  unless r.isAppOfArity ``Prod.mk 4 do throwError "rule_filter_def: not a rule {e}"
  natLit (r.getArg! 2)

syntax (name := ruleFilterDef) "rule_filter_def " ident " : " ident " at " ident " with " ident : command

@[command_elab ruleFilterDef] def elabRuleFilterDef : CommandElab := fun stx => do
  let ns ← getCurrNamespace
  let name := ns ++ stx[1].getId
  let res ← liftTermElabM do
    let resolve (i : Syntax) : TermElabM Name := do
      let c ← realizeGlobalConstNoOverloadWithInfo i
      pure c
    let src ← resolve stx[3]
    let aN ← resolve stx[5]
    let kN ← resolve stx[7]
    let A ← natLit (mkConst aN)
    -- K.lw: the first field of the `Kc` literal
    let some kci := (← getEnv).find? kN | throwError "rule_filter_def: unknown {kN}"
    let some kv := kci.value? | throwError "rule_filter_def: {kN} has no value"
    unless kv.isAppOfArity ``Kc.mk 3 do throwError "rule_filter_def: {kN} is not a Kc literal"
    let lw ← natLit (kv.getArg! 0)
    let els ← ruleElems (mkConst src)
    let mut kept := #[]
    for x in els do
      match cmpB lw A (← ruleCode x) with
      | .straddle => kept := kept.push x
      | _ => pure ()
    let ty := mkConst ``FourColor.FastHub.Rule
    let lst := kept.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc)
      (mkApp (mkConst ``List.nil [0]) ty)
    pure (mkApp (mkConst ``List [0]) ty, lst)
  let (ty, val) := res
  liftCoreM <| addDecl <| Declaration.defnDecl
    { name, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }

end FourColor.FastHub
