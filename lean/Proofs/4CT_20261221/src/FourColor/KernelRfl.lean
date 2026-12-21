import Lean

/-!
# `kernel_rfl`

`kernel_rfl name : lhs = rhs` adds the theorem `name` with proof `Eq.refl rhs`, checked by the kernel
alone (the elaborator does not try the definitional unfolding first). Used for equations whose two
sides share large subterms that the kernel compares by structure without evaluating them.
-/

open Lean Elab Command Meta

namespace FourColor

syntax (name := kernelRfl) "kernel_rfl " ident " : " term : command

@[command_elab kernelRfl] def elabKernelRfl : CommandElab := fun stx => do
  let name : Name := (← getCurrNamespace) ++ stx[1].getId
  let tyStx : TSyntax `term := ⟨stx[3]⟩
  let (ty, val) ← liftTermElabM do
    let ty ← Term.elabType tyStx
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let some (α, _, rhs) := ty.eq? | throwError "kernel_rfl: expected an equation, got {ty}"
    let u ← getLevel α
    pure (ty, mkApp2 (mkConst ``Eq.refl [u]) α rhs)
  if ty.hasMVar || ty.hasFVar then throwError "kernel_rfl: the statement has unassigned metavariables"
  liftCoreM <| addDecl <| Declaration.thmDecl { name, levelParams := [], type := ty, value := val }

end FourColor
