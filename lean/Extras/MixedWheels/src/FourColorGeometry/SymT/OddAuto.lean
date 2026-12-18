import FourColorGeometry.SymT.LabCheck
import FourColorGeometry.SymT.A9Auto
import FourColorGeometry.SymT.OddC.Live

/-!
# The color automata of the odd-hub game, on colors

`OddCls` defines the class automata on `Nat` colors; here they read `Color`s:

* `cstepL i` : the color automaton of class `i` (start key `0`, accepting key `1`);
* `gstepB i` / `gaccB` : the target automaton of class `i`'s Kempe step: the universal wheel automaton (`ustepB`,
  keys `< OFF` decoded by `udecL`) together with the six color permutations of every landing class of `i`
  (key `OddCls.ckey p j q`: permutation `p`, class `j`, class key `q`).

The generator `GenOdd` builds the same automata on `Nat` keys; the kernel checks its labels against these
definitions.
-/

namespace FourColor
namespace SymT
namespace Odd

open _root_.List Color

def colN : Color → ℕ
  | c0 => 0 | c1 => 1 | c2 => 2 | c3 => 3

def natC (n : ℕ) : Color := if n = 0 then c0 else if n = 1 then c1 else if n = 2 then c2 else c3

/-- the universal automaton's state of a key (inverse of `GenA9.uenc`) -/
def udecL (k : ℕ) : Option US :=
  if k = 0 then none else
    some ⟨natC ((k - 1) % 4), natC ((k - 1) / 4 % 4), natC ((k - 1) / 16 % 4), natC ((k - 1) / 64 % 4),
      (k - 1) / 256 == 1⟩

/-- the permutation with index `p` (order of `OddCls.permN`) -/
def permOf : ℕ → EdgePerm
  | 0 => .e123 | 1 => .e132 | 2 => .e213 | 3 => .e231 | 4 => .e312 | _ => .e321

theorem colN_perm : ∀ p < 6, ∀ c : Color, colN ((permOf p)⁻¹ c) = OddCls.permN (OddCls.invP p) (colN c) := by
  decide

/-- the color automaton of class `i` -/
def cstepL (i k : ℕ) (c : Color) (t : Bool) : List ℕ := OddCls.cstepN OddC.liveL i k (colN c) t

/-- class `i`'s automaton with colors renamed so that its skip letter is `c1` (the solver's step uses split 0) -/
def cstepR (i k : ℕ) (c : Color) (t : Bool) : List ℕ := cstepL i k ((permOf (OddCls.rho i))⁻¹ c) t

/-- the target automaton of class `i` -/
def gstepB (i k : ℕ) (c : Color) (t : Bool) (k' : ℕ) : Bool :=
  if k' < OddCls.OFF then decide (k < OddCls.OFF) && ustepB (udecL k) c t (udecL k')
  else
    (OddCls.land i).contains ((k' - OddCls.OFF) / 6 % 16) &&
      (if k = 0 then (cstepL ((k' - OddCls.OFF) / 6 % 16) 0 ((permOf ((k' - OddCls.OFF) % 6))⁻¹ c) t).contains
          ((k' - OddCls.OFF) / 96)
       else decide (OddCls.OFF ≤ k) && ((k - OddCls.OFF) % 6 == (k' - OddCls.OFF) % 6) &&
         ((k - OddCls.OFF) / 6 % 16 == (k' - OddCls.OFF) / 6 % 16) &&
         (cstepL ((k' - OddCls.OFF) / 6 % 16) ((k - OddCls.OFF) / 96) ((permOf ((k' - OddCls.OFF) % 6))⁻¹ c) t).contains
           ((k' - OddCls.OFF) / 96))

def gaccB (k : ℕ) : Bool := if k < OddCls.OFF then uaccB (udecL k) else (k - OddCls.OFF) / 96 == 1

end Odd
end SymT
end FourColor
