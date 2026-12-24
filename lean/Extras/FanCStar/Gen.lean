module

public import FanCStar.Pack
public meta import FanCStar.Pack

public meta section

/-!
# The n−4 fan: generating the closed item list in Lean

`genItems` saturates the leaf and identity items under the tree operations (insertion order, an
item is added only if no item of its kind is contained in it), drops items that another item
dominates, and records for every combination the index of a dominating item.  The command
`fan_items` runs it at elaboration time and adds the result as the definition `certS`; the
kernel checks it in `CheckA` and `CheckB` (nothing is trusted from the generator).
-/

namespace FanCStar

open Traces

def domAny (S : Array Item) (x : Val) : Bool := S.any (fun y => domV y x)

def satLoop (fuel : ℕ) (S : Array Item) (t : ℕ) : Array Item := Id.run do
  let mut S := S
  let mut t := t
  for _ in [0:fuel] do
    if h : t < S.size then
      let x := S[t]
      let mut outs : List Val := combine x x
      for s in [0:t] do
        let y := S[s]!
        outs := outs ++ combine x y ++ combine y x
      for v in outs do
        if !domAny S v then S := S.push (mkItem v)
      t := t + 1
    else break
  return S

def prune (S : Array Item) : Array Item := Id.run do
  let mut out : Array Item := #[]
  for i in [0:S.size] do
    let x := S[i]!
    let mut keep := true
    for j in [0:S.size] do
      if j != i && domV S[j]! x.val then keep := false
    if keep then out := out.push x
  return out

def firstDom (S : Array Item) (x : Val) : ℕ := Id.run do
  for i in [0:S.size] do
    if domV S[i]! x then return i
  return S.size

def withHints (S : Array Item) : Array Item :=
  S.map (fun a => { a with hint := S.toList.flatMap (fun b => (combine a b).map (firstDom S)) })

def genItems : List Item :=
  (withHints (prune (satLoop 100000 #[leafItem false, leafItem true, idItem] 0))).toList

open Lean in
def quoteItem (a : Item) : Expr :=
  let list := fun (l : List ℕ) => l.foldr (fun n e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit n) e)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
  mkAppN (mkConst ``Item.mk) #[toExpr a.seg, mkRawNatLit a.seam, mkRawNatLit a.size, mkRawNatLit a.r1, mkRawNatLit a.r2,
    mkRawNatLit a.r3, list a.js, list a.hint]

open Lean Elab Command in
/-- add `def name : List Item` with the given value -/
def emitItems (name : Name) (items : List Item) : CommandElabM Unit := do
  let item := mkConst ``Item
  let value := items.foldr (fun a e => mkApp3 (mkConst ``List.cons [0]) item (quoteItem a) e) (mkApp (mkConst ``List.nil [0]) item)
  liftCoreM <| addDecl (forceExpose := true) <| .defnDecl { name, levelParams := [], type := mkApp (mkConst ``List [0]) item, value, hints := .opaque, safety := .safe }

open Lean Elab Command in
/-- `fan_items` adds `certS`, the list computed by `genItems`. -/
elab "fan_items" : command => emitItems `FanCStar.certS genItems

open Lean Elab Command in
/-- `check_items a b` checks the items `10 a, …, 10 b - 1` as left factors, ten at a time. -/
elab "check_items " a:num b:num : command => do
  let num := fun n => Syntax.mkNumLit (toString n)
  for i in [a.getNat:b.getNat] do
    elabCommand (← `(theorem $(mkIdent (.mkSimple s!"items{i}")) : chkRange $(mkIdent `certS) $(num (10 * i)) 10 = true := by decide +kernel))

open Lean Elab Command in
/-- `join_items n` puts the checks of the first `10 n` items together. -/
elab "join_items " n:num : command => do
  let num := fun n => Syntax.mkNumLit (toString n)
  let mut p ← `(show chkRange $(mkIdent `certS) 0 0 = true from rfl)
  for i in [0:n.getNat] do
    p ← `($(mkIdent `chkRange_all) $(mkIdent `certS) $(num (10 * i)) 10 $p $(mkIdent (.mkSimple s!"items{i}")))
  elabCommand (← `(theorem $(mkIdent `items) : chkRange $(mkIdent `certS) 0 $(num (10 * n.getNat)) = true := $p))

end FanCStar
