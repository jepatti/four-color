module

public import FCT.Rules
public meta import FCT.Rules
public meta import FCT.Cfg.Make

public section

/-!
# Lines of a share rule

A share rule adds rules that describe the whole neighborhood of the sender, a country with `n` neighbors. Such a *line* is written as a
word: first the `n` neighbors in order, starting with the receiver, then the `n` countries behind two consecutive neighbors, then three
places for every neighbor, for the further countries around it. A letter says how many neighbors the country has:
`5`, `6`, `7`, `8` that many, `9` at least 9, `a` at least 6, `b` at least 7, `c` at least 8, `d` 5 or 6, and `.` anything.
Dots at the end are left out.
-/
namespace FCT

/-- the rule of a line: a country with `n` neighbors sends one unit to its first neighbor, if the countries around it are as `w` says -/
@[expose] def shareRule (n : ℕ) (w : List (ℕ × ℕ × ℕ)) : Map.Rule := ⟨Map.stdA n, (0, n, n) :: w⟩

public meta section
open Lean Elab Command

def shareLetter (c : Char) : ℕ × ℕ :=
  match c with
  | '5' => (5, 5) | '6' => (6, 6) | '7' => (7, 7) | '8' => (8, 8) | '9' => (9, 12)
  | 'a' => (6, 12) | 'b' => (7, 12) | 'c' => (8, 12) | 'd' => (5, 6) | _ => (0, 12)

/-- the mirror image of a line that keeps the receiver -/
def mirrorLine (n : ℕ) (w : Array Char) : Array Char := Id.run do
  let g (i : ℕ) := w.getD i '.'
  let mut o := #[]
  for i in [0:n] do o := o.push (g ((n - i) % n))
  for i in [0:n] do o := o.push (g (n + (n - 1 - i)))
  for i in [0:n] do
    let j := (n - i) % n
    let (a, b) := shareLetter (g j)
    let k := if a == b then a - 5 else 0
    for q in [0:3] do o := o.push (g (2 * n + 3 * j + if q < k then k - 1 - q else q))
  return o

/-- `share_lines n "…"` defines the list `lines{n}` of the lines in the text and their mirror images. -/
syntax "share_lines" num str : command
elab_rules : command
  | `(share_lines $n $s) => do
    let k := n.getNat
    let ws := (s.getString.splitOn "\n").filterMap fun l => if l.trimAscii.isEmpty then none else
      some (Array.ofFn (n := 5 * k) fun i => (l.trimAscii.toString.toList.getD i.val '.'))
    let cond (w : Array Char) : List (ℕ × ℕ × ℕ) := w.toList.zipIdx.filterMap fun (c, i) => if c == '.' then none else some (i + 1, shareLetter c)
    let all := ws.flatMap fun w => let m := mirrorLine k w; if m == w then [cond w] else [cond w, cond m]
    FCT.Cfg.addD ((← getCurrNamespace) ++ .mkSimple s!"lines{k}") (toTypeExpr (List (List (ℕ × ℕ × ℕ)))) (toExpr all)
end
end FCT
