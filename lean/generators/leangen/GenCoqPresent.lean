import Std.Data.HashMap
/-! GenCoqPresent: reads a Gonthier–Werner presentation script `present<n>.v` (rocq-community/fourcolor,
CeCILL-B) and writes the same case tree in the line format that `GenPresent.parseRsst` reads
("Degree n", "L<lev> C n m", "L<lev> S rot mirror level line", "L<lev> H (i,j,b)...", "L<lev> R", "Q.E.D.").
Positions: spoke i = i, hat h[g] = n + (g - 1) (h[1] = 2n), fan j = (j + 1) n + i; "> k" = "C p (k+1)", "<= k" =
"C p (-k)". A "Similar to [*]Lx_y[r]" cites the line of the Case that follows the labelled Case in its block
(the place the case is registered) and that Case's level. The line form registers no symmetry for a Case whose
condition chain has a fan position (fan j, j ≥ 2: RSST's discharge program does the same), so a "Similar to" that cites
such a Case is written "L<lev> R"; present6.v has 9 of these and present7-11.v none. FCT558 replaces them with explicit
case splits (`Proofs/FCT558/inputs/present6.fix`, applied by FixPresent.lean). Lean only. -/
namespace GenCoqPresent
open Std

structure Stmt where
  ind : Nat
  text : String

def statements (txt : String) : Except String (Nat × Array Stmt) := do
  let lines := (txt.splitOn "\n").toArray
  let some li := lines.findIdx? (fun l => l.startsWith "Lemma exclude") | throw "no `Lemma exclude<n>`"
  let deg := (((lines[li]!.drop "Lemma exclude".length).takeWhile Char.isDigit).toString).toNat!
  let some st := lines.findIdx? (fun l => l.startsWith "Presentation") | throw "no `Presentation`"
  let mut out : Array Stmt := #[]
  let mut buf := ""; let mut ind := 0
  for n in [st + 1:lines.size] do
    let l := lines[n]!
    let t := l.trim
    if t.startsWith "Qed" then break
    if t.isEmpty then continue
    if buf.isEmpty then ind := (l.takeWhile (· == ' ')).toString.length
    buf := if buf.isEmpty then t else buf ++ " " ++ t
    if buf.endsWith "." then out := out.push ⟨ind, buf⟩; buf := ""
  unless buf.isEmpty do throw s!"unterminated statement: {buf}"
  return (deg, out)

def locBase (loc : String) : Except String Nat :=
  match loc with
  | "s" => pure 0 | "h" => pure 1 | "f1" => pure 2 | "f2" => pure 3 | "f3" => pure 4
  | _ => throw s!"bad location {loc}"

/-- "$[2]<=5 $[4]<=(-2) $[1,3]<=7 $" -> "(2,2,5) (4,4,-2) (1,3,7)" -/
def hubItems (s : String) : Except String String := do
  let mut out : Array String := #[]
  for seg in (s.splitOn "$[").drop 1 do
    match seg.splitOn "]<=" with
    | [ij, b] =>
      let b := ((b.trim.dropWhile (· == '(')).takeWhile (fun c => c != ')' && c != ' ')).toString
      let (i, j) := match ij.splitOn "," with | [i, j] => (i, j) | _ => (ij, ij)
      out := out.push s!"({i},{j},{b})"
    | _ => throw s!"bad hubcap item {seg}"
  return " ".intercalate out.toList

structure St where
  pos : Nat := 0
  out : Array String := #[]
  lab : HashMap String (Nat × Nat × Bool) := {}

partial def block (deg : Nat) (ss : Array Stmt) (ind lev : Nat) (chainFan : Bool := false) :
    StateT St (Except String) Unit := do
  let mut prevLabel : Option (String × Bool) := none
  while true do
    let s ← get
    let some stm := ss[s.pos]? | throw "unexpected end of script"
    unless stm.ind == ind do throw s!"indent {stm.ind} != {ind} at `{stm.text}`"
    set { s with pos := s.pos + 1 }
    let t := stm.text
    if t.startsWith "Pcase" then
      let (lbl, cond) := match (t.drop 5).toString.splitOn ":" with
        | [a, b] => (a.trim, b.trim) | _ => ("", "")
      let loc := (cond.takeWhile (· != '[')).toString
      let idx := (((cond.dropWhile (· != '[')).drop 1).takeWhile Char.isDigit).toString.toNat!
      let ws := ((cond.dropWhile (· != ']')).drop 1).toString.trim.splitOn " "
      let (op, k) := match ws with | [o, k] => (o, (k.dropEnd 1).toString.toNat!) | _ => ("?", 0)
      let j ← locBase loc
      let p := j * deg + (if j == 1 then (if idx > 1 then idx - 1 else deg) else idx)
      let m : Int := if op == "<=" then -(k : Int) else if op == ">" then k + 1 else 0
      if m == 0 then throw s!"bad Pcase `{t}`"
      modify fun s => { s with out := s.out.push s!"L{lev} C {p} {m}" }
      let fan := chainFan || j ≥ 2
      if let some (pl, pf) := prevLabel then
        modify fun s => { s with lab := s.lab.insert pl (lev, s.out.size + 1, pf) }
      prevLabel := if lbl.isEmpty then none else some (lbl, fan)
      block deg ss (ind + 2) (lev + 1) fan
    else
      let line ← if t == "Reducible." then pure s!"L{lev} R"
        else if t.startsWith "Hubcap " && t.endsWith " $." then
          pure s!"L{lev} H {← hubItems (t.drop 7).toString}"
        else if t.startsWith "Similar to " then
          let r := (t.drop "Similar to ".length).toString
          let mir := r.startsWith "*"
          let r := if mir then (r.drop 1).toString else r
          let lbl := (r.takeWhile (· != '[')).toString
          let rot := (((r.dropWhile (· != '[')).drop 1).takeWhile Char.isDigit).toString.toNat!
          let some (l, ln, fan) := (← get).lab.get? lbl | throw s!"unregistered label {lbl}"
          pure (if fan then s!"L{lev} R" else s!"L{lev} S {rot} {if mir then 1 else 0} {l} {ln}")
        else throw s!"bad statement `{t}`"
      modify fun s => { s with out := s.out.push line }
      return

def rsstOfCoq (txt : String) : Except String String := do
  let (deg, ss) ← statements txt
  let ((), s) ← (block deg ss 0 0).run {}
  unless s.pos == ss.size do throw "trailing statements"
  return "\n".intercalate (s!"Degree {deg}" :: s.out.toList ++ ["Q.E.D."]) ++ "\n"

end GenCoqPresent
