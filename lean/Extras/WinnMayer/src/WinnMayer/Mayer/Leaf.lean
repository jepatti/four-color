import WinnMayer.Mayer.HubMaxM
import WinnMayer.Mayer.Used
import WinnMayer.QuizTree
import WinnMayer.LiteralDef

/-!
# Computable leaf tests of the Mayer-case search

`spokeR j p`, `hatR j p`, `fanR t j p`: the range a part gives to a location of its subpart `j`.
`maxBad p`: some location is forced to arity at least 8.
`adjBad p`: two adjacent locations are forced to arity at least 7 (hub–spoke, consecutive spokes,
a spoke and either hat beside it, a spoke and its fans).
-/

set_option maxRecDepth 100000

namespace FourColor.WinnMayer.Mayer

open FourColor

def spokeR (j : ℕ) (p : Part) : PRange :=
  match p.drop j with
  | .cons s _ _ => s | .cons6 .. => .pr66 | .cons7 .. => .pr77 | .cons8 .. => .pr88 | .nil => .pr59

def hatR (j : ℕ) (p : Part) : PRange :=
  match p.drop j with
  | .cons _ h _ => h | .cons6 h _ _ => h | .cons7 h _ _ _ => h | .cons8 h _ _ _ _ => h | .nil => .pr59

/-- Fan `t` (1, 2, 3) of subpart `j`, when the part records it. -/
def fanR (t j : ℕ) (p : Part) : PRange :=
  match t, p.drop j with
  | 1, .cons6 _ f _ => f | 1, .cons7 _ f _ _ => f | 1, .cons8 _ f _ _ _ => f
  | 2, .cons7 _ _ f _ => f | 2, .cons8 _ _ f _ _ => f
  | 3, .cons8 _ _ _ f _ => f
  | _, _ => .pr59

def big (k : ℕ) (r : PRange) : Bool := decide (k ≤ r.lo)

def maxBad (p : Part) : Bool :=
  (List.range p.size).any fun j =>
    big 8 (spokeR j p) || big 8 (hatR j p) || big 8 (fanR 1 j p) || big 8 (fanR 2 j p) || big 8 (fanR 3 j p)

def adjBad (p : Part) : Bool :=
  (decide (p.size = 7) && (List.range p.size).any fun j => big 7 (spokeR j p)) ||
  (List.range p.size).any fun j =>
    big 7 (spokeR j p) &&
      (big 7 (spokeR ((j + 1) % p.size) p) || big 7 (hatR j p) || big 7 (hatR ((j + 1) % p.size) p) ||
        big 7 (fanR 1 j p) || big 7 (fanR 2 j p) || big 7 (fanR 3 j p))

literal_def mayerQuizTree : QuizTree := cfquizTree mayerUsed

/-- The reducibility test of this proof, plus the two hypothesis tests. -/
def mredp (p : Part) : Bool := redpart mayerQuizTree p || maxBad p || adjBad p

/-- Best bound `b ∈ [lo, hi]` for the net transfer at index `j`. -/
def okB (n j : ℕ) (p : Part) (b : ℤ) : Bool :=
  MhubcapFit mredp (MdruleFork Part.conversePart n) p (.one j b .nil)

/-- Smallest passing bound, searching down from a bound that always passes. -/
def bestB (n j : ℕ) (p : Part) : Option ℤ :=
  let rf := MdruleFork Part.conversePart n
  let q := MhubcapRot n j p
  let b0 : ℤ := (rf.target.filter fun r => q.cmp r != .disjoint).length
  let rec go : ℕ → ℤ → ℤ
    | 0, b => b
    | k + 1, b => if okB n j p (b - 1) then go k (b - 1) else b
  if okB n j p b0 then some (go 30 b0) else none

end FourColor.WinnMayer.Mayer
