import Gen558
/-! `lake env lean --run FixPresent.lean IN PATCHES OUT`: applies case-split patches ("PATCH line n" + n lines
"rel text", see Gen558.fixPresent) to a presentation in line form. FCT558 uses it to build its hub-6 presentation:
CoqToRsst's conversion of Gonthier–Werner's present6.v with `inputs/present6.fix`. -/
def main (args : List String) : IO Unit := do
  match args with
  | [i, p, o] => match Gen558.fixPresent (← IO.FS.readFile i) (← IO.FS.readFile p) with
    | .ok t => IO.FS.writeFile o t
    | .error e => throw (IO.userError s!"{i}: {e}")
  | _ => throw (IO.userError "usage: FixPresent.lean IN PATCHES OUT")
