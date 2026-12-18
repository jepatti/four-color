import FourColorGeometry.SymT.LabCheck
import FourColorGeometry.SymT.WheelExt

/-!
# The two color automata of the A9 step

* `ustepB` / `uaccB`: the universal 5/6 wheel automaton (`SymT.WheelExt`) with a start state `none`;
* `wstepA` / `waccA`: the A9 contract words in frame order, `B pC B (x B)^m pA a` with `B = 0`, `a = 1`,
  tagged private vertices; the parity bit counts tags in the `x` region.

The generator `GenA9` builds the same automata on `Nat` keys; the kernel checks its labels against these
definitions (`labOKb`, `labComplb`), so a mismatch only makes the build fail.
-/

namespace FourColor
namespace SymT

open _root_.List Color

/-- the universal wheel automaton as a Boolean step relation; `none` = start -/
def ustepB : Option US → Color → Bool → Option US → Bool
  | none, c, t, some s' => !t && decide (s'.k0 = c ∧ s'.f = s'.f0 ∧ s'.np = false ∧ s'.f0 ≠ s'.h ∧ s'.f0 ≠ c)
  | some s, c, t, some s' => decide (UStepP s c t s')
  | _, _, _, none => false

def uaccB : Option US → Bool
  | none => false
  | some s => decide (UAccP s)

/-- states of the A9 contract-word automaton -/
inductive WS
  | s0 | s1 | s2
  | x (b : Bool)
  | c (b : Bool)
  | a (b : Bool)
  | e (b : Bool)
deriving DecidableEq, Repr

def wstepA : WS → Color → Bool → List WS
  | .s0, col, t => if col = c0 ∧ t = false then [.s1] else []
  | .s1, col, t => if col ≠ c0 ∧ t = true then [.s2] else []
  | .s2, col, t => if col = c0 ∧ t = false then [.x false] else []
  | .x b, col, t => if col = c0 then [] else [.c (xor b t), .a (xor b (!t))]
  | .c b, col, t => if col = c0 ∧ t = false then [.x b] else []
  | .a b, col, t => if col = c1 ∧ t = false then [.e b] else []
  | .e _, _, _ => []

def waccA (par : Bool) : WS → Bool
  | .e b => b == par
  | _ => false

end SymT
end FourColor
