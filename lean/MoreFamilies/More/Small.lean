module

public import Fam.Gen.Small
public meta import Fam.Gen.Small
public meta import Plan.Search

/-!
# Single members that need a contraction

`member_reduce n` and `closed_reduce c` are `member_reducible n` and `closed_reducible c` of `Fam.Gen.Small` for members where Kempe changes
alone do not repair every coloring: then a contraction is searched for, and the kernel checks it.
-/

public meta section

namespace Fam.Gen
open Lean Elab Command

def rconf (C : FCT.Dred.Conf) : Tool.RConf :=
  let F := C.faceL.toArray; let E := C.eL.toArray
  let adj := (List.range C.m).foldl (fun (A : Array (List ℕ)) y =>
    let a := F[y]!; let b := F[E[y]!]!
    if E[y]! == y || A[a + 1]!.contains (b + 1) then A else A.modify (a + 1) ((b + 1) :: ·)) (Array.replicate (C.nF + 1) [])
  { n := C.nF, r := C.k, adj }

/-- the ring faces counted from another one, in the same or the other direction -/
def turn (c : Tool.RConf) (s : ℕ) (back : Bool) : Tool.RConf × (ℕ → ℕ) :=
  let f := fun v => if v = 0 ∨ v > c.r then v else (if back then s + c.r - v else s + v) % c.r + 1
  let adj := (List.range (c.n + 1)).foldl (fun (A : Array (List ℕ)) v => A.set! (f v) ((c.adj[v]!).map f)) c.adj
  ({ c with adj }, fun v => ((List.range (c.n + 1)).find? (f · == v)).getD 0)

/-- The first contraction with at most `most` edges that leaves none of the words `live`. The search reads the ring from the place where the
colorings of the configuration itself give no word of `live`. -/
def contraction (C : FCT.Dred.Conf) (live most : ℕ) : Option (List (ℕ × ℕ)) := Id.run do
  let d := { cdata C with faceOf := #[0] ++ Array.range C.nF }
  let ok (X : List (ℕ × ℕ)) : Bool :=
    (match Plan.cert (Plan.Cf.of d) X with | .ok _ => true | .error _ => false) &&
      (Plan.qplan C.k (Plan.mergedOf d (X.map fun (a, b) => (a - 1, b - 1)))).any (·.W ≤ 16)
  for back in [false, true] do for s in [0:C.k] do
    let (c, f) := turn (rconf C) s back
    let G := Plan.Net.of c live
    if ((G.parts 0).bind G.witness).isSome then continue
    let ok := fun X => ok (X.map fun (a, b) => (f a, f b))
    for k in [1:most + 1] do
      let D := ByteArray.mk (Array.replicate (G.bin[9 * G.E.size + k]! / 8 + 1) 0)
      if let (some X, _) := G.sets ok k 0 k 0 0 D then return some (X.map fun (a, b) => (f a, f b))
    return none
  return none

/-- like `checkConf`, with a contraction where one is needed -/
def reduceConf (nm : Name) (C : FCT.Dred.Conf) : CommandElabM Unit := do
  let nC := nm ++ `conf
  let d := { cdata C with faceOf := #[0] ++ Array.range C.nF }
  liftCoreM <| addDecl (forceExpose := true)
    (.defnDecl { name := nC, levelParams := [], type := mkConst ``FCT.Dred.Conf, value := toExpr C, hints := .regular 0, safety := .safe })
  modifyEnv (addNoncomputable · nC)
  liftCoreM <| withOptions (Elab.async.set · false) do
    let (_, pf) ← FCT.Bulk.reducibleOf nm nC C (Plan.mergedOf d []) fun left => do
      if left == 0 then return FCT.Bulk.Change.none
      let some X := contraction C left 8 | throwError "{nm}: no contraction found"
      return FCT.Bulk.Change.contract (Plan.mergedOf d (X.map fun (a, b) => (a - 1, b - 1))) X
    addDecl (.thmDecl { name := nm ++ `checked, levelParams := [], type := mkApp (mkConst ``FCT.Map.Reducible) (mkConst nC), value := pf })

syntax "member_reduce" num : command
syntax "closed_reduce" ident : command
set_option hygiene false in
elab_rules : command
  | `(member_reduce $n) => do
    let s ← getSpec
    let nm := s!"small{n.getNat}"
    let ns := (← getCurrNamespace) ++ .mkSimple nm
    reduceConf ns (s.piece.conf n.getNat)
    elabCommand (← `(theorem $(idS nm) : FCT.Map.Reducible (spec.piece.conf $n) :=
      (show $(mkIdent (ns ++ `conf)) = spec.piece.conf $n by decide +kernel) ▸ $(mkIdent (ns ++ `checked))))
  | `(closed_reduce $c) => do
    let nm ← liftCoreM (realizeGlobalConstNoOverload c)
    reduceConf (nm ++ `small) (← liftCoreM (confOf nm))
    elabCommand (← `(theorem $(mkIdent (`_root_ ++ nm ++ `reducible)) : FCT.Map.Reducible $(mkIdent nm) :=
      (show $(mkIdent (nm ++ `small ++ `conf)) = $(mkIdent nm) by decide +kernel) ▸ $(mkIdent (nm ++ `small ++ `checked))))

end Fam.Gen
