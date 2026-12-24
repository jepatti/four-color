module

public import Fam.Shift
public import FCT.Ring
public meta import Fam.Shift
public meta import FCT.Bulk.RedCmd
public meta import Fam.Gen.Cmd

/-!
# Single members

`member_reducible n` proves `small{n} : FCT.Map.Reducible (P.conf n)` for one member of a family by the fixed-size check of the four color
proofs: Kempe changes repair every coloring of the ring, without a contraction. The piece is that of `spec` in the current namespace.
`closed_reducible c` does the same for a configuration `c` made by `closed`.
-/

public meta section

namespace Fam.Gen
open Lean Elab Command

deriving instance ToExpr for FCT.Dred.Conf

def cdata (C : FCT.Dred.Conf) : Tool.CData :=
  { m := C.m, nL := C.nL.toArray, niL := C.niL.toArray, eL := C.eL.toArray, faceL := C.faceL.toArray, ringL := C.ringL.toArray, nF := C.nF
    faceOf := Array.range C.nF }

unsafe def confOfU (n : Name) : CoreM FCT.Dred.Conf := do ofExcept ((← getEnv).evalConstCheck FCT.Dred.Conf {} ``FCT.Dred.Conf n)
@[implemented_by confOfU] opaque confOf (n : Name) : CoreM FCT.Dred.Conf

/-- the constants `{nm}.conf` and `{nm}.checked : Reducible {nm}.conf` for the configuration `C` -/
def checkConf (nm : Name) (C : FCT.Dred.Conf) : CommandElabM Unit := do
  let nC := nm ++ `conf
  liftCoreM <| addDecl (forceExpose := true)
    (.defnDecl { name := nC, levelParams := [], type := mkConst ``FCT.Dred.Conf, value := toExpr C, hints := .regular 0, safety := .safe })
  modifyEnv (addNoncomputable · nC)
  liftCoreM <| withOptions (Elab.async.set · false) do
    let (_, pf) ← FCT.Bulk.reducibleOf nm nC C (Plan.mergedOf (cdata C) []) fun left => do
      unless left == 0 do throwError "{nm}: Kempe changes alone do not repair every coloring"
      return FCT.Bulk.Change.none
    addDecl (.thmDecl { name := nm ++ `checked, levelParams := [], type := mkApp (mkConst ``FCT.Map.Reducible) (mkConst nC), value := pf })

syntax "member_reducible" num : command
syntax "closed_reducible" ident : command
set_option hygiene false in
elab_rules : command
  | `(member_reducible $n) => do
    let s ← getSpec
    let nm := s!"small{n.getNat}"
    let ns := (← getCurrNamespace) ++ .mkSimple nm
    checkConf ns (s.piece.conf n.getNat)
    elabCommand (← `(theorem $(idS nm) : FCT.Map.Reducible (spec.piece.conf $n) :=
      (show $(mkIdent (ns ++ `conf)) = spec.piece.conf $n by decide +kernel) ▸ $(mkIdent (ns ++ `checked))))
  | `(closed_reducible $c) => do
    let nm ← liftCoreM (realizeGlobalConstNoOverload c)
    checkConf (nm ++ `small) (← liftCoreM (confOf nm))
    elabCommand (← `(theorem $(mkIdent (`_root_ ++ nm ++ `reducible)) : FCT.Map.Reducible $(mkIdent nm) :=
      (show $(mkIdent (nm ++ `small ++ `conf)) = $(mkIdent nm) by decide +kernel) ▸ $(mkIdent (nm ++ `small ++ `checked))))

end Fam.Gen
