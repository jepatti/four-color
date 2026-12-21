import Lean

/-!
# `literal_def`

`literal_def name : Ty := term` evaluates `term`, prints the value with `repr`, parses the printed text
back and defines `name : Ty` as that literal. It replaces "Lean printed this literal, then the text was
pasted into a file" steps (the kept quiz tree, the adjacency rows and near matrices of the Lean632
configurations), so those large literals need not be stored. Whatever a file proves about the literal is
still checked by the kernel.
-/

open Lean Elab Command

namespace FourColor

syntax (name := literalDef) "literal_def " ident " : " term " := " term : command

@[command_elab literalDef] unsafe def elabLiteralDef : CommandElab := fun stx => do
  let name : TSyntax `ident := ⟨stx[1]⟩
  let ty : TSyntax `term := ⟨stx[3]⟩
  let t : TSyntax `term := ⟨stx[5]⟩
  let str ← liftTermElabM do
    let e ← `(toString (repr ($t : $ty)))
    Term.evalTerm String (mkConst ``String) e
  let lit ← match Parser.runParserCategory (← getEnv) `term str "<literal>" with
    | .ok s => pure s
    | .error e => throwError "literal_def: cannot parse the printed literal: {e}"
  elabCommand (← `(def $name : $ty := $(⟨lit⟩)))

end FourColor
