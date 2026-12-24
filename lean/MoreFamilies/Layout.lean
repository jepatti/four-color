/-!
# How the checks of the families are split into files

`lake env lean --run Layout.lean` writes for each half of a family the files `Data`, `Words`, `Cover`, `S0`, `S1`, … and `All`. They contain no data,
only which part of the work each file does.
-/
open System

/-- the halves: family, half, number of steps, steps in one file -/
def halves : List (String × String × Nat × Nat) :=
  [("HexFan", "Even", 18, 3), ("HexFan", "Odd", 26, 3), ("F7", "Even", 60, 3), ("F7", "Odd", 188, 3), ("F12", "Even", 36, 3), ("F12", "Odd", 55, 3),
   ("F19", "Even", 31, 3), ("F19", "Odd", 45, 3), ("F21", "Even", 13, 3), ("F21", "Odd", 9, 3), ("F25", "Even", 49, 3), ("F25", "Odd", 65, 3),
   ("F51", "Even", 76, 3), ("F51", "Odd", 65, 3), ("F53", "Even", 80, 3), ("F53", "Odd", 45, 3), ("F98", "Even", 49, 1), ("F98", "Odd", 45, 1),
   ("F119", "Even", 66, 1), ("F119", "Odd", 79, 1), ("F324", "Even", 21, 3), ("F324", "Odd", 42, 3), ("F326", "Even", 122, 1),
   ("F326", "Odd", 40, 3), ("F327", "Even", 120, 1), ("F327", "Odd", 53, 1)]

/-- the halves that are searched with exact ranks -/
def ranked : List (String × String) :=
  [("F7", "Even"), ("F7", "Odd"), ("F12", "Even"), ("F12", "Odd"), ("F19", "Odd"), ("F25", "Even"), ("F25", "Odd"), ("F51", "Even"), ("F51", "Odd"),
   ("F53", "Even"), ("F53", "Odd"), ("F98", "Even"), ("F98", "Odd"), ("F119", "Even"), ("F119", "Odd"), ("F324", "Even"), ("F324", "Odd"),
   ("F326", "Even"), ("F327", "Even"), ("F327", "Odd")]

def write (dir name : String) (l : List String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir ++ "/" ++ name ++ ".lean") ("\n".intercalate l ++ "\n")

def main (args : List String) : IO Unit := do
  -- `lake env lean --run Layout.lean F21 Odd 9 3` does it for one half
  let hs := match args with
    | [fam, half, n, per] => [(fam, half, n.toNat!, per.toNat!)]
    | _ => halves
  for (fam, half, n, per) in hs do
    let dir := s!"{fam}/{half}"; let ns := s!"{fam}.{half}"
    let body (imports cmds : List String) := imports.map ("import " ++ ·) ++ ["", "set_option maxRecDepth 1000000", "open Fam", s!"namespace {ns}"] ++ cmds ++ [s!"end {ns}"]
    write dir "Data" (body ["More.Big", s!"{fam}.Spec"] [if ranked.contains (fam, half) then "big_data ranked" else "big_data"])
    write dir "Words" (body [s!"{ns}.Data"] ["big_words"])
    write dir "Cover" (body [s!"{ns}.Data"] ["big_cover"])
    let m := (n + per - 1) / per
    for j in List.range m do
      write dir s!"S{j}" (body [s!"{ns}.Data"] (((List.range n).filter (· / per == j)).map fun i => s!"big_step {i}"))
    write dir "All" (body (s!"{ns}.Words" :: s!"{ns}.Cover" :: (List.range m).map fun j => s!"{ns}.S{j}") ["half_all"])
