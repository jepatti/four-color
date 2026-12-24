module

public import Traces.Basic

@[expose] public section

/-!
# The n−4 fan automaton (vertex colors, hub color `0`)

A ring word of the n−4 fan's open set is read as vertex colors `u0 u1 … u_{k+2} n1 n2`
(edge letters move the current vertex color by `+ d`).  The single seam transition `E4 → B`
marks the place where the word closes up.
-/

namespace FanCStar

open Traces

inductive St
  | B (u0 : Color)
  | C (u0 u1 : Color)
  | M (g u : Color)
  | E1 (x need : Color)
  | E2 (y : Color)
  | E3 (y n1 : Color)
  | E4 (n2 need : Color)
deriving DecidableEq, Repr

def allC : List Color := [c0, c1, c2, c3]
def nzC : List Color := [c1, c2, c3]

/-- Number of distinct colors in a list. -/
def ncol (l : List Color) : ℕ := allC.countP (· ∈ l)

def missing (l : List Color) : Color := (allC.filter (· ∉ l)).headD c0

def vcol : St → Color
  | .B u0 => u0
  | .C _ u1 => u1
  | .M _ u => u
  | .E1 x _ => x
  | .E2 y => y
  | .E3 _ n1 => n1
  | .E4 n2 _ => n2

/-- Transitions on the next vertex color `x`; the flag marks the seam. -/
def vstep : St → Color → List (St × Bool)
  | .B u0, x => if x ≠ u0 then [(.C u0 x, false)] else []
  | .C u0 u1, x =>
    if x ≠ u1 then (nzC.filter (fun g => g ≠ x ∧ ncol [0, u0, u1, x, g] = 4)).map (fun g => (.M g x, false))
    else []
  | .M g u, x =>
    if x ≠ u then
      (nzC.filter (fun g2 => g2 ≠ x ∧ ncol [0, g, u, x, g2] = 4)).map (fun g2 => (.M g2 x, false)) ++
      (if ncol [0, g, u, x] = 4 then [(.E1 x 0, false)]
       else if ncol [0, g, u, x] = 3 then [(.E1 x (missing [0, g, u, x]), false)] else [])
    else []
  | .E1 x0 need, x => if x ≠ x0 ∧ x ≠ 0 ∧ (need = 0 ∨ x = need) then [(.E2 x, false)] else []
  | .E2 y, x => if x ≠ y then [(.E3 y x, false)] else []
  | .E3 y n1, x =>
    if x ≠ n1 then
      (let r := nzC.filter (fun c => c ∉ [y, n1, x])
       match r with
       | [] => [(.E4 x 0, false)]
       | [c] => [(.E4 x c, false)]
       | _ => [])
    else []
  | .E4 n2 need, x => if x ≠ n2 ∧ x ≠ 0 ∧ (need = 0 ∨ x = need) then [(.B x, true)] else []

/-- Breadth-first list of the reachable states. -/
def bfs : ℕ → List St → List St → List St
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | fuel + 1, seen, q :: fr =>
    let nxt := (allC.flatMap (fun x => (vstep q x).map Prod.fst)).foldl
      (fun (acc : List St × List St) q2 => if q2 ∈ acc.1 then acc else (acc.1 ++ [q2], acc.2 ++ [q2]))
      (seen, fr)
    bfs fuel nxt.1 nxt.2

def sts : List St := bfs 200 [.B c1, .B c2, .B c3] [.B c1, .B c2, .B c3]

end FanCStar
