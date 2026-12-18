import FourColorGeometry.FanCStarPack

/-!
# The n−4 fan: generating the closed item list in Lean

`genItems` saturates the leaf and identity items under the tree operations (insertion order, an
item is added only if no item of its kind is contained in it), drops items that another item
dominates, and records for every combination the index of a dominating item.  The command
`fan_cert_def` runs it at elaboration time and adds the result as the definition `certS`; the
kernel checks it in `FanCStarCk*` (nothing is trusted from the generator).
-/

namespace FourColor
namespace FanCStar
open Color

def rowsNZ (r : ℕ) : List ℕ := (List.range 57).filter (fun j => (r >>> (64 * j)) &&& ONES != 0)

def mkItem (v : Val) : Item :=
  ⟨v.seg, v.seam, v.size, v.r1, v.r2, v.r3, rowsNZ (v.r1 ||| v.r2 ||| v.r3), []⟩

def leafItem (seam : Bool) : Item :=
  mkItem ⟨true, if seam then 1 else 0, 1, leafRel c1 seam, leafRel c2 seam, leafRel c3 seam⟩

def idItem : Item := mkItem ⟨false, 0, 0, idRel, 0, 0⟩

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

open Lean Elab Command Meta in
/-- Adds `def name : List Item := <literal>`. -/
def emitItems (name : Name) (items : List Item) : CommandElabM Unit := do
  let nat (n : ℕ) : Expr := mkRawNatLit n
  let natList (l : List ℕ) : Expr :=
    l.foldr (fun n acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (nat n) acc)
      (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
  let item (a : Item) : Expr :=
    mkAppN (mkConst ``Item.mk) #[if a.seg then mkConst ``Bool.true else mkConst ``Bool.false,
      nat a.seam, nat a.size, nat a.r1, nat a.r2, nat a.r3, natList a.js, natList a.hint]
  let ty := mkApp (mkConst ``List [0]) (mkConst ``Item)
  let val := items.foldr (fun a acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Item) (item a) acc)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Item))
  liftCoreM <| addDecl <| .defnDecl {
    name := name, levelParams := [], type := ty, value := val,
    hints := .opaque, safety := .safe }

open Lean Elab Command in
/-- Adds `def certS : List Item := <literal>` computed by `genItems`. -/
elab "fan_cert_def" : command => emitItems `FourColor.FanCStar.certS genItems

end FanCStar
end FourColor
