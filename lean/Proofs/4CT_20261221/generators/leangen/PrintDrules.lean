import FourColor.DruleSplit
open FourColor

/-! Prints, for hubs 7-11, the rules each chunk of `slackDrules` (and the head rules) contributes to
`pickSourceDrules` / `pickTargetDrules`, as literal defs for the chunked rule-fork modules (`Write558`, DEFS_SPLIT).
Usage: `lake env lean --run PrintDrules.lean L` -/

def rlit (r : PRange) : String := "." ++ ((toString (repr r)).splitOn ".").getLast!

def plit : Part → String
  | .nil => "Part.nil"
  | .cons a b p => s!"(Part.cons {rlit a} {rlit b} {plit p})"
  | .cons6 a b p => s!"(Part.cons6 {rlit a} {rlit b} {plit p})"
  | .cons7 a b c p => s!"(Part.cons7 {rlit a} {rlit b} {rlit c} {plit p})"
  | .cons8 a b c d p => s!"(Part.cons8 {rlit a} {rlit b} {rlit c} {rlit d} {plit p})"

def llit (l : List Part) : String := "[" ++ ", ".intercalate (l.map plit) ++ "]"

def main (args : List String) : IO Unit := do
  let L := args[0]!.toNat!
  let k := (slackDrules.length + L - 1) / L
  IO.println s!"def dchunkL : Nat := {L}"
  IO.println s!"def dchunkK : Nat := {k}"
  for n in [7, 8, 9, 10, 11] do
    let h := symmetrizeDrules headDrules
    IO.println s!"def src{n}_h : List Part := {llit (pickSourceDrules n h)}"
    IO.println s!"def tgt{n}_h : List Part := {llit (pickTargetDrules Part.conversePart n h)}"
    for i in List.range k do
      let s := symmetrizeDrules (slackChunk L i)
      IO.println s!"def src{n}_c{i} : List Part := {llit (pickSourceDrules n s)}"
      IO.println s!"def tgt{n}_c{i} : List Part := {llit (pickTargetDrules Part.conversePart n s)}"
