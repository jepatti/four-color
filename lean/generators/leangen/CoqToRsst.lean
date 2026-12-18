import GenCoqPresent
/-! `lake env lean --run CoqToRsst.lean IN OUT`: converts a Gonthier–Werner `present<n>.v` into the line form read by
GenPresent (see GenCoqPresent). -/
def main (args : List String) : IO Unit := do
  match args with
  | [i, o] => match GenCoqPresent.rsstOfCoq (← IO.FS.readFile i) with
    | .ok t => IO.FS.writeFile o t
    | .error e => throw (IO.userError s!"{i}: {e}")
  | _ => throw (IO.userError "usage: CoqToRsst.lean IN.v OUT")
