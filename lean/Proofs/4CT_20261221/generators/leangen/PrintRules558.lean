import FourColor.Discharge
open FourColor

def rlit (r : PRange) : String := "." ++ ((toString (repr r)).splitOn ".").getLast!

def plit : Part → String
  | .nil => "Part.nil"
  | .cons a b p => s!"(Part.cons {rlit a} {rlit b} {plit p})"
  | .cons6 a b p => s!"(Part.cons6 {rlit a} {rlit b} {plit p})"
  | .cons7 a b c p => s!"(Part.cons7 {rlit a} {rlit b} {rlit c} {plit p})"
  | .cons8 a b c d p => s!"(Part.cons8 {rlit a} {rlit b} {rlit c} {rlit d} {plit p})"

def llit (l : List Part) : String := "[" ++ ", ".intercalate (l.map plit) ++ "]"

def main : IO Unit := do
  for n in [5, 6, 7, 8, 9, 10, 11] do
    IO.println s!"def src{n} : List Part := {llit (pickSourceDrules n theDrules)}"
    IO.println s!"def tgt{n} : List Part := {llit (pickTargetDrules Part.conversePart n theDrules)}"
