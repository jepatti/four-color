/-!
# How the checks of the families are split into files

`lake env lean --run Layout.lean` writes for each half of a family the files `Data`, `Words`, `S0`, `S1`, … and `All`. They contain no data,
only which part of the work each file does.
-/
open System

/-- the halves: family, half, number of steps, steps in one file -/
def halves : List (String × String × Nat × Nat) := [("Fan2", "Even", 8, 4), ("Fan2", "Odd", 3, 3), ("Fan3", "Even", 11, 4), ("Fan3", "Odd", 19, 3),
  ("HexTail", "Even", 8, 4), ("HexTail", "Odd", 11, 2), ("Heptagon", "Odd", 8, 4), ("Heptagon", "Even", 44, 2)]

def write (dir name : String) (l : List String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir ++ "/" ++ name ++ ".lean") ("\n".intercalate l ++ "\n")

def main : IO Unit := do
  for (fam, half, n, per) in halves do
    let dir := s!"{fam}/{half}"; let ns := s!"{fam}.{half}"
    let body (imports cmds : List String) := imports.map ("import " ++ ·) ++ ["", "open Fam", s!"namespace {ns}"] ++ cmds ++ [s!"end {ns}"]
    write dir "Data" (body ["Fam.Gen.Cmd", s!"{fam}.Spec"] ["half_data"])
    write dir "Words" (body [s!"{ns}.Data"] ["half_words"])
    let m := (n + per - 1) / per
    for j in List.range m do
      write dir s!"S{j}" (body [s!"{ns}.Data"] (((List.range n).filter (· / per == j)).map fun i => s!"half_step {i}"))
    write dir "All" (body (s!"{ns}.Words" :: (List.range m).map fun j => s!"{ns}.S{j}") ["half_all"])
