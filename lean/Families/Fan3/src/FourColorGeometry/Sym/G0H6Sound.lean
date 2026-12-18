import FourColorGeometry.Sym.G0H6
/-!
# H6 link: the extension automaton `G0H6.V0` only accepts ring words that extend into H6(n)

H6(n), hub degree n = k + 6, frame order (the stretch first): ring letters `q_0 .. q_(k-1)` then
`p0 .. p7` (= `q_k .. q_(k+7)`).  Inner vertices: hub `h`, `A` (next to h, B, C, D, E), the hexagons `B`
(next to h, p2, p3, p4, C) and `C` (next to p4, p5, p6, D), the fives `D` (p6, p7, E) and `E` (p7, F_0, h), and the
run fives `F_0 .. F_(k-1)` (all next to h; `q_i` between `F_i` and `F_(i+1)`; `F_0` next to p7, `F_(k-1)` next to
`q_(k-1)` and p0).  `Ext6 w`: some coloring of the inner vertices is proper on every inner edge and agrees with `w`.
-/
namespace FourColor.Sym.H6Link
open FourColor Color FourColor.Sym

/-- the chain of run fives (as for F7): from five `f`, ring letters `u` each between the current and the next five -/
inductive FiveRun (h : Color) : Color → List Color → Color → Prop
  | nil (f : Color) : FiveRun h f [] f
  | cons {f f2 f' c : Color} {u : List Color} : c ≠ f → f2 ≠ h → f2 ≠ f → f2 ≠ c →
      FiveRun h f2 u f' → FiveRun h f (c :: u) f'

/-- ring word `w` extends to a proper coloring of the inner vertices of H6 -/
def Ext6 (w : List Color) : Prop :=
  ∃ (h a b c d e f0 fk y p0 p1 p2 p3 p4 p5 p6 p7 : Color) (u : List Color),
    w = u ++ y :: [p0, p1, p2, p3, p4, p5, p6, p7] ∧ f0 ≠ h ∧ FiveRun h f0 u fk ∧ y ≠ fk ∧
    p0 ≠ fk ∧ p0 ≠ h ∧ p1 ≠ h ∧ p2 ≠ h ∧ b ≠ h ∧ p2 ≠ b ∧ p3 ≠ b ∧ p4 ≠ b ∧ c ≠ b ∧ p4 ≠ c ∧
    p5 ≠ c ∧ p6 ≠ c ∧ d ≠ c ∧ p6 ≠ d ∧ p7 ≠ d ∧ p7 ≠ f0 ∧ e ≠ d ∧ e ≠ h ∧ e ≠ f0 ∧ p7 ≠ e ∧
    a ≠ h ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e

inductive St
  | S | R (h f0 f : Color) | T0 (h f0 f : Color) | T1 (h f0 : Color) | T2 (h f0 : Color) | T3 (h f0 b : Color)
  | T4 (h f0 b : Color) | T5 (h f0 b c : Color) | T6 (h f0 b c : Color) | T7 (h f0 b c d : Color) | ACC
  deriving DecidableEq

def allC : List Color := [c0, c1, c2, c3]

/-- one transition of the extension automaton -/
def stepB : St → Color → St → Bool
  | .S, c, .R h f0 f2 => decide (f0 ≠ h ∧ f2 ≠ h ∧ f2 ≠ f0 ∧ c ≠ f0 ∧ c ≠ f2)
  | .R h f0 f, c, .R h' f0' f2 => decide (h' = h ∧ f0' = f0 ∧ c ≠ f ∧ f2 ≠ h ∧ f2 ≠ f ∧ c ≠ f2)
  | .R h f0 f, c, .T0 h' f0' f' => decide (h' = h ∧ f0' = f0 ∧ f' = f ∧ c ≠ f)
  | .T0 h f0 f, c, .T1 h' f0' => decide (h' = h ∧ f0' = f0 ∧ c ≠ f ∧ c ≠ h)
  | .T1 h f0, c, .T2 h' f0' => decide (h' = h ∧ f0' = f0 ∧ c ≠ h)
  | .T2 h f0, c, .T3 h' f0' b => decide (h' = h ∧ f0' = f0 ∧ c ≠ h ∧ b ≠ h ∧ b ≠ c)
  | .T3 h f0 b, c, .T4 h' f0' b' => decide (h' = h ∧ f0' = f0 ∧ b' = b ∧ c ≠ b)
  | .T4 h f0 b, c, .T5 h' f0' b' cc => decide (h' = h ∧ f0' = f0 ∧ b' = b ∧ c ≠ b ∧ cc ≠ b ∧ cc ≠ c)
  | .T5 h f0 b cc, c, .T6 h' f0' b' cc' => decide (h' = h ∧ f0' = f0 ∧ b' = b ∧ cc' = cc ∧ c ≠ cc)
  | .T6 h f0 b cc, c, .T7 h' f0' b' cc' d =>
      decide (h' = h ∧ f0' = f0 ∧ b' = b ∧ cc' = cc ∧ c ≠ cc ∧ d ≠ cc ∧ d ≠ c)
  | .T7 h f0 b cc d, c, .ACC => decide (c ≠ d ∧ c ≠ f0) &&
      allC.any fun e => decide (e ≠ d ∧ e ≠ h ∧ e ≠ f0 ∧ c ≠ e) &&
        allC.any fun a => decide (a ≠ h ∧ a ≠ b ∧ a ≠ cc ∧ a ≠ d ∧ a ≠ e)
  | _, _, _ => false

def RunS : St → List Color → St → Prop
  | p, [], q => p = q
  | p, c :: u, q => ∃ m, stepB p c m = true ∧ RunS m u q

def names : List St := [.S, (.R c0 c1 c2), (.R c0 c1 c3), (.R c0 c2 c1), (.R c0 c2 c3), (.R c0 c3 c1), (.R c0 c3 c2), (.R c1 c2 c3), (.R c1 c3 c2), (.R c2 c1 c3), (.R c2 c3 c1), (.R c3 c1 c2), (.R c3 c2 c1), (.R c1 c0 c2), (.R c1 c0 c3), (.R c1 c2 c0), (.R c1 c3 c0), (.R c2 c0 c3), (.R c2 c3 c0), (.R c3 c0 c2), (.R c3 c2 c0), (.R c2 c0 c1), (.R c2 c1 c0), (.R c3 c0 c1), (.R c3 c1 c0), (.R c0 c1 c1), (.T0 c0 c1 c2), (.T0 c0 c1 c3), (.R c0 c2 c2), (.T0 c0 c2 c1), (.T0 c0 c2 c3), (.R c0 c3 c3), (.T0 c0 c3 c1), (.T0 c0 c3 c2), (.R c1 c2 c2), (.T0 c1 c2 c3), (.R c1 c3 c3), (.T0 c1 c3 c2), (.R c2 c1 c1), (.T0 c2 c1 c3), (.R c2 c3 c3), (.T0 c2 c3 c1), (.R c3 c1 c1), (.T0 c3 c1 c2), (.R c3 c2 c2), (.T0 c3 c2 c1), (.T0 c1 c0 c2), (.R c1 c0 c0), (.T0 c1 c0 c3), (.T0 c1 c2 c0), (.T0 c1 c3 c0), (.T0 c2 c0 c3), (.R c2 c0 c0), (.T0 c2 c3 c0), (.T0 c3 c0 c2), (.R c3 c0 c0), (.T0 c3 c2 c0), (.T0 c2 c0 c1), (.T0 c2 c1 c0), (.T0 c3 c0 c1), (.T0 c3 c1 c0), (.T0 c0 c1 c1), (.T1 c0 c1), (.T0 c0 c2 c2), (.T1 c0 c2), (.T0 c0 c3 c3), (.T1 c0 c3), (.T0 c1 c2 c2), (.T1 c1 c2), (.T0 c1 c3 c3), (.T1 c1 c3), (.T0 c2 c1 c1), (.T1 c2 c1), (.T0 c2 c3 c3), (.T1 c2 c3), (.T0 c3 c1 c1), (.T1 c3 c1), (.T0 c3 c2 c2), (.T1 c3 c2), (.T1 c1 c0), (.T0 c1 c0 c0), (.T1 c2 c0), (.T0 c2 c0 c0), (.T1 c3 c0), (.T0 c3 c0 c0), (.T2 c0 c1), (.T2 c0 c2), (.T2 c0 c3), (.T2 c1 c2), (.T2 c1 c3), (.T2 c2 c1), (.T2 c2 c3), (.T2 c3 c1), (.T2 c3 c2), (.T2 c1 c0), (.T2 c2 c0), (.T2 c3 c0), (.T3 c0 c1 c2), (.T3 c0 c1 c3), (.T3 c0 c1 c1), (.T3 c0 c2 c2), (.T3 c0 c2 c3), (.T3 c0 c2 c1), (.T3 c0 c3 c2), (.T3 c0 c3 c3), (.T3 c0 c3 c1), (.T3 c1 c2 c2), (.T3 c1 c2 c3), (.T3 c1 c2 c0), (.T3 c1 c3 c2), (.T3 c1 c3 c3), (.T3 c1 c3 c0), (.T3 c2 c1 c1), (.T3 c2 c1 c3), (.T3 c2 c1 c0), (.T3 c2 c3 c1), (.T3 c2 c3 c3), (.T3 c2 c3 c0), (.T3 c3 c1 c1), (.T3 c3 c1 c2), (.T3 c3 c1 c0), (.T3 c3 c2 c1), (.T3 c3 c2 c2), (.T3 c3 c2 c0), (.T3 c1 c0 c2), (.T3 c1 c0 c3), (.T3 c1 c0 c0), (.T3 c2 c0 c1), (.T3 c2 c0 c3), (.T3 c2 c0 c0), (.T3 c3 c0 c1), (.T3 c3 c0 c2), (.T3 c3 c0 c0), (.T4 c0 c1 c2), (.T4 c0 c1 c3), (.T4 c0 c1 c1), (.T4 c0 c2 c2), (.T4 c0 c2 c3), (.T4 c0 c2 c1), (.T4 c0 c3 c2), (.T4 c0 c3 c3), (.T4 c0 c3 c1), (.T4 c1 c2 c2), (.T4 c1 c2 c3), (.T4 c1 c2 c0), (.T4 c1 c3 c2), (.T4 c1 c3 c3), (.T4 c1 c3 c0), (.T4 c2 c1 c1), (.T4 c2 c1 c3), (.T4 c2 c1 c0), (.T4 c2 c3 c1), (.T4 c2 c3 c3), (.T4 c2 c3 c0), (.T4 c3 c1 c1), (.T4 c3 c1 c2), (.T4 c3 c1 c0), (.T4 c3 c2 c1), (.T4 c3 c2 c2), (.T4 c3 c2 c0), (.T4 c1 c0 c2), (.T4 c1 c0 c3), (.T4 c1 c0 c0), (.T4 c2 c0 c1), (.T4 c2 c0 c3), (.T4 c2 c0 c0), (.T4 c3 c0 c1), (.T4 c3 c0 c2), (.T4 c3 c0 c0), (.T5 c0 c1 c2 c1), (.T5 c0 c1 c2 c3), (.T5 c0 c1 c2 c0), (.T5 c0 c1 c3 c1), (.T5 c0 c1 c3 c2), (.T5 c0 c1 c3 c0), (.T5 c0 c1 c1 c2), (.T5 c0 c1 c1 c3), (.T5 c0 c1 c1 c0), (.T5 c0 c2 c2 c1), (.T5 c0 c2 c2 c3), (.T5 c0 c2 c2 c0), (.T5 c0 c2 c3 c1), (.T5 c0 c2 c3 c2), (.T5 c0 c2 c3 c0), (.T5 c0 c2 c1 c2), (.T5 c0 c2 c1 c3), (.T5 c0 c2 c1 c0), (.T5 c0 c3 c2 c1), (.T5 c0 c3 c2 c3), (.T5 c0 c3 c2 c0), (.T5 c0 c3 c3 c1), (.T5 c0 c3 c3 c2), (.T5 c0 c3 c3 c0), (.T5 c0 c3 c1 c2), (.T5 c0 c3 c1 c3), (.T5 c0 c3 c1 c0), (.T5 c1 c2 c2 c1), (.T5 c1 c2 c2 c3), (.T5 c1 c2 c2 c0), (.T5 c1 c2 c3 c1), (.T5 c1 c2 c3 c2), (.T5 c1 c2 c3 c0), (.T5 c1 c2 c0 c2), (.T5 c1 c2 c0 c3), (.T5 c1 c2 c0 c1), (.T5 c1 c3 c2 c1), (.T5 c1 c3 c2 c3), (.T5 c1 c3 c2 c0), (.T5 c1 c3 c3 c1), (.T5 c1 c3 c3 c2), (.T5 c1 c3 c3 c0), (.T5 c1 c3 c0 c2), (.T5 c1 c3 c0 c3), (.T5 c1 c3 c0 c1), (.T5 c2 c1 c1 c2), (.T5 c2 c1 c1 c3), (.T5 c2 c1 c1 c0), (.T5 c2 c1 c3 c1), (.T5 c2 c1 c3 c2), (.T5 c2 c1 c3 c0), (.T5 c2 c1 c0 c2), (.T5 c2 c1 c0 c3), (.T5 c2 c1 c0 c1), (.T5 c2 c3 c1 c2), (.T5 c2 c3 c1 c3), (.T5 c2 c3 c1 c0), (.T5 c2 c3 c3 c1), (.T5 c2 c3 c3 c2), (.T5 c2 c3 c3 c0), (.T5 c2 c3 c0 c2), (.T5 c2 c3 c0 c3), (.T5 c2 c3 c0 c1), (.T5 c3 c1 c1 c2), (.T5 c3 c1 c1 c3), (.T5 c3 c1 c1 c0), (.T5 c3 c1 c2 c1), (.T5 c3 c1 c2 c3), (.T5 c3 c1 c2 c0), (.T5 c3 c1 c0 c2), (.T5 c3 c1 c0 c3), (.T5 c3 c1 c0 c1), (.T5 c3 c2 c1 c2), (.T5 c3 c2 c1 c3), (.T5 c3 c2 c1 c0), (.T5 c3 c2 c2 c1), (.T5 c3 c2 c2 c3), (.T5 c3 c2 c2 c0), (.T5 c3 c2 c0 c2), (.T5 c3 c2 c0 c3), (.T5 c3 c2 c0 c1), (.T5 c1 c0 c2 c1), (.T5 c1 c0 c2 c3), (.T5 c1 c0 c2 c0), (.T5 c1 c0 c3 c1), (.T5 c1 c0 c3 c2), (.T5 c1 c0 c3 c0), (.T5 c1 c0 c0 c2), (.T5 c1 c0 c0 c3), (.T5 c1 c0 c0 c1), (.T5 c2 c0 c1 c2), (.T5 c2 c0 c1 c3), (.T5 c2 c0 c1 c0), (.T5 c2 c0 c3 c1), (.T5 c2 c0 c3 c2), (.T5 c2 c0 c3 c0), (.T5 c2 c0 c0 c2), (.T5 c2 c0 c0 c3), (.T5 c2 c0 c0 c1), (.T5 c3 c0 c1 c2), (.T5 c3 c0 c1 c3), (.T5 c3 c0 c1 c0), (.T5 c3 c0 c2 c1), (.T5 c3 c0 c2 c3), (.T5 c3 c0 c2 c0), (.T5 c3 c0 c0 c2), (.T5 c3 c0 c0 c3), (.T5 c3 c0 c0 c1), (.T6 c0 c1 c2 c1), (.T6 c0 c1 c2 c3), (.T6 c0 c1 c2 c0), (.T6 c0 c1 c3 c1), (.T6 c0 c1 c3 c2), (.T6 c0 c1 c3 c0), (.T6 c0 c1 c1 c2), (.T6 c0 c1 c1 c3), (.T6 c0 c1 c1 c0), (.T6 c0 c2 c2 c1), (.T6 c0 c2 c2 c3), (.T6 c0 c2 c2 c0), (.T6 c0 c2 c3 c1), (.T6 c0 c2 c3 c2), (.T6 c0 c2 c3 c0), (.T6 c0 c2 c1 c2), (.T6 c0 c2 c1 c3), (.T6 c0 c2 c1 c0), (.T6 c0 c3 c2 c1), (.T6 c0 c3 c2 c3), (.T6 c0 c3 c2 c0), (.T6 c0 c3 c3 c1), (.T6 c0 c3 c3 c2), (.T6 c0 c3 c3 c0), (.T6 c0 c3 c1 c2), (.T6 c0 c3 c1 c3), (.T6 c0 c3 c1 c0), (.T6 c1 c2 c2 c1), (.T6 c1 c2 c2 c3), (.T6 c1 c2 c2 c0), (.T6 c1 c2 c3 c1), (.T6 c1 c2 c3 c2), (.T6 c1 c2 c3 c0), (.T6 c1 c2 c0 c2), (.T6 c1 c2 c0 c3), (.T6 c1 c2 c0 c1), (.T6 c1 c3 c2 c1), (.T6 c1 c3 c2 c3), (.T6 c1 c3 c2 c0), (.T6 c1 c3 c3 c1), (.T6 c1 c3 c3 c2), (.T6 c1 c3 c3 c0), (.T6 c1 c3 c0 c2), (.T6 c1 c3 c0 c3), (.T6 c1 c3 c0 c1), (.T6 c2 c1 c1 c2), (.T6 c2 c1 c1 c3), (.T6 c2 c1 c1 c0), (.T6 c2 c1 c3 c1), (.T6 c2 c1 c3 c2), (.T6 c2 c1 c3 c0), (.T6 c2 c1 c0 c2), (.T6 c2 c1 c0 c3), (.T6 c2 c1 c0 c1), (.T6 c2 c3 c1 c2), (.T6 c2 c3 c1 c3), (.T6 c2 c3 c1 c0), (.T6 c2 c3 c3 c1), (.T6 c2 c3 c3 c2), (.T6 c2 c3 c3 c0), (.T6 c2 c3 c0 c2), (.T6 c2 c3 c0 c3), (.T6 c2 c3 c0 c1), (.T6 c3 c1 c1 c2), (.T6 c3 c1 c1 c3), (.T6 c3 c1 c1 c0), (.T6 c3 c1 c2 c1), (.T6 c3 c1 c2 c3), (.T6 c3 c1 c2 c0), (.T6 c3 c1 c0 c2), (.T6 c3 c1 c0 c3), (.T6 c3 c1 c0 c1), (.T6 c3 c2 c1 c2), (.T6 c3 c2 c1 c3), (.T6 c3 c2 c1 c0), (.T6 c3 c2 c2 c1), (.T6 c3 c2 c2 c3), (.T6 c3 c2 c2 c0), (.T6 c3 c2 c0 c2), (.T6 c3 c2 c0 c3), (.T6 c3 c2 c0 c1), (.T6 c1 c0 c2 c1), (.T6 c1 c0 c2 c3), (.T6 c1 c0 c2 c0), (.T6 c1 c0 c3 c1), (.T6 c1 c0 c3 c2), (.T6 c1 c0 c3 c0), (.T6 c1 c0 c0 c2), (.T6 c1 c0 c0 c3), (.T6 c1 c0 c0 c1), (.T6 c2 c0 c1 c2), (.T6 c2 c0 c1 c3), (.T6 c2 c0 c1 c0), (.T6 c2 c0 c3 c1), (.T6 c2 c0 c3 c2), (.T6 c2 c0 c3 c0), (.T6 c2 c0 c0 c2), (.T6 c2 c0 c0 c3), (.T6 c2 c0 c0 c1), (.T6 c3 c0 c1 c2), (.T6 c3 c0 c1 c3), (.T6 c3 c0 c1 c0), (.T6 c3 c0 c2 c1), (.T6 c3 c0 c2 c3), (.T6 c3 c0 c2 c0), (.T6 c3 c0 c0 c2), (.T6 c3 c0 c0 c3), (.T6 c3 c0 c0 c1), (.T7 c0 c1 c2 c1 c0), (.T7 c0 c1 c2 c3 c2), (.T7 c0 c1 c2 c3 c0), (.T7 c0 c1 c2 c0 c2), (.T7 c0 c1 c2 c0 c3), (.T7 c0 c1 c2 c0 c1), (.T7 c0 c1 c3 c1 c0), (.T7 c0 c1 c3 c2 c3), (.T7 c0 c1 c3 c2 c0), (.T7 c0 c1 c3 c0 c2), (.T7 c0 c1 c3 c0 c3), (.T7 c0 c1 c3 c0 c1), (.T7 c0 c1 c1 c2 c1), (.T7 c0 c1 c1 c2 c0), (.T7 c0 c1 c1 c3 c1), (.T7 c0 c1 c1 c3 c0), (.T7 c0 c1 c1 c0 c1), (.T7 c0 c2 c2 c1 c2), (.T7 c0 c2 c2 c1 c0), (.T7 c0 c2 c2 c3 c2), (.T7 c0 c2 c2 c3 c0), (.T7 c0 c2 c2 c0 c2), (.T7 c0 c2 c3 c1 c3), (.T7 c0 c2 c3 c1 c0), (.T7 c0 c2 c3 c2 c0), (.T7 c0 c2 c3 c0 c2), (.T7 c0 c2 c3 c0 c3), (.T7 c0 c2 c3 c0 c1), (.T7 c0 c2 c1 c2 c0), (.T7 c0 c2 c1 c3 c1), (.T7 c0 c2 c1 c3 c0), (.T7 c0 c2 c1 c0 c2), (.T7 c0 c2 c1 c0 c3), (.T7 c0 c2 c1 c0 c1), (.T7 c0 c3 c2 c1 c2), (.T7 c0 c3 c2 c1 c0), (.T7 c0 c3 c2 c3 c0), (.T7 c0 c3 c2 c0 c2), (.T7 c0 c3 c2 c0 c3), (.T7 c0 c3 c2 c0 c1), (.T7 c0 c3 c3 c1 c3), (.T7 c0 c3 c3 c1 c0), (.T7 c0 c3 c3 c2 c3), (.T7 c0 c3 c3 c2 c0), (.T7 c0 c3 c3 c0 c3), (.T7 c0 c3 c1 c2 c1), (.T7 c0 c3 c1 c2 c0), (.T7 c0 c3 c1 c3 c0), (.T7 c0 c3 c1 c0 c2), (.T7 c0 c3 c1 c0 c3), (.T7 c0 c3 c1 c0 c1), (.T7 c1 c2 c2 c1 c2), (.T7 c1 c2 c2 c3 c1), (.T7 c1 c2 c2 c3 c2), (.T7 c1 c2 c2 c0 c2), (.T7 c1 c2 c2 c0 c1), (.T7 c1 c2 c3 c1 c2), (.T7 c1 c2 c3 c1 c3), (.T7 c1 c2 c3 c1 c0), (.T7 c1 c2 c3 c2 c1), (.T7 c1 c2 c3 c0 c3), (.T7 c1 c2 c3 c0 c1), (.T7 c1 c2 c0 c2 c1), (.T7 c1 c2 c0 c3 c1), (.T7 c1 c2 c0 c3 c0), (.T7 c1 c2 c0 c1 c2), (.T7 c1 c2 c0 c1 c3), (.T7 c1 c2 c0 c1 c0), (.T7 c1 c3 c2 c1 c2), (.T7 c1 c3 c2 c1 c3), (.T7 c1 c3 c2 c1 c0), (.T7 c1 c3 c2 c3 c1), (.T7 c1 c3 c2 c0 c2), (.T7 c1 c3 c2 c0 c1), (.T7 c1 c3 c3 c1 c3), (.T7 c1 c3 c3 c2 c1), (.T7 c1 c3 c3 c2 c3), (.T7 c1 c3 c3 c0 c3), (.T7 c1 c3 c3 c0 c1), (.T7 c1 c3 c0 c2 c1), (.T7 c1 c3 c0 c2 c0), (.T7 c1 c3 c0 c3 c1), (.T7 c1 c3 c0 c1 c2), (.T7 c1 c3 c0 c1 c3), (.T7 c1 c3 c0 c1 c0), (.T7 c2 c1 c1 c2 c1), (.T7 c2 c1 c1 c3 c1), (.T7 c2 c1 c1 c3 c2), (.T7 c2 c1 c1 c0 c2), (.T7 c2 c1 c1 c0 c1), (.T7 c2 c1 c3 c1 c2), (.T7 c2 c1 c3 c2 c1), (.T7 c2 c1 c3 c2 c3), (.T7 c2 c1 c3 c2 c0), (.T7 c2 c1 c3 c0 c2), (.T7 c2 c1 c3 c0 c3), (.T7 c2 c1 c0 c2 c1), (.T7 c2 c1 c0 c2 c3), (.T7 c2 c1 c0 c2 c0), (.T7 c2 c1 c0 c3 c2), (.T7 c2 c1 c0 c3 c0), (.T7 c2 c1 c0 c1 c2), (.T7 c2 c3 c1 c2 c1), (.T7 c2 c3 c1 c2 c3), (.T7 c2 c3 c1 c2 c0), (.T7 c2 c3 c1 c3 c2), (.T7 c2 c3 c1 c0 c2), (.T7 c2 c3 c1 c0 c1), (.T7 c2 c3 c3 c1 c2), (.T7 c2 c3 c3 c1 c3), (.T7 c2 c3 c3 c2 c3), (.T7 c2 c3 c3 c0 c2), (.T7 c2 c3 c3 c0 c3), (.T7 c2 c3 c0 c2 c1), (.T7 c2 c3 c0 c2 c3), (.T7 c2 c3 c0 c2 c0), (.T7 c2 c3 c0 c3 c2), (.T7 c2 c3 c0 c1 c2), (.T7 c2 c3 c0 c1 c0), (.T7 c3 c1 c1 c2 c1), (.T7 c3 c1 c1 c2 c3), (.T7 c3 c1 c1 c3 c1), (.T7 c3 c1 c1 c0 c3), (.T7 c3 c1 c1 c0 c1), (.T7 c3 c1 c2 c1 c3), (.T7 c3 c1 c2 c3 c1), (.T7 c3 c1 c2 c3 c2), (.T7 c3 c1 c2 c3 c0), (.T7 c3 c1 c2 c0 c2), (.T7 c3 c1 c2 c0 c3), (.T7 c3 c1 c0 c2 c3), (.T7 c3 c1 c0 c2 c0), (.T7 c3 c1 c0 c3 c1), (.T7 c3 c1 c0 c3 c2), (.T7 c3 c1 c0 c3 c0), (.T7 c3 c1 c0 c1 c3), (.T7 c3 c2 c1 c2 c3), (.T7 c3 c2 c1 c3 c1), (.T7 c3 c2 c1 c3 c2), (.T7 c3 c2 c1 c3 c0), (.T7 c3 c2 c1 c0 c3), (.T7 c3 c2 c1 c0 c1), (.T7 c3 c2 c2 c1 c2), (.T7 c3 c2 c2 c1 c3), (.T7 c3 c2 c2 c3 c2), (.T7 c3 c2 c2 c0 c2), (.T7 c3 c2 c2 c0 c3), (.T7 c3 c2 c0 c2 c3), (.T7 c3 c2 c0 c3 c1), (.T7 c3 c2 c0 c3 c2), (.T7 c3 c2 c0 c3 c0), (.T7 c3 c2 c0 c1 c3), (.T7 c3 c2 c0 c1 c0), (.T7 c1 c0 c2 c1 c2), (.T7 c1 c0 c2 c1 c3), (.T7 c1 c0 c2 c1 c0), (.T7 c1 c0 c2 c3 c1), (.T7 c1 c0 c2 c3 c2), (.T7 c1 c0 c2 c0 c1), (.T7 c1 c0 c3 c1 c2), (.T7 c1 c0 c3 c1 c3), (.T7 c1 c0 c3 c1 c0), (.T7 c1 c0 c3 c2 c1), (.T7 c1 c0 c3 c2 c3), (.T7 c1 c0 c3 c0 c1), (.T7 c1 c0 c0 c2 c1), (.T7 c1 c0 c0 c2 c0), (.T7 c1 c0 c0 c3 c1), (.T7 c1 c0 c0 c3 c0), (.T7 c1 c0 c0 c1 c0), (.T7 c2 c0 c1 c2 c1), (.T7 c2 c0 c1 c2 c3), (.T7 c2 c0 c1 c2 c0), (.T7 c2 c0 c1 c3 c1), (.T7 c2 c0 c1 c3 c2), (.T7 c2 c0 c1 c0 c2), (.T7 c2 c0 c3 c1 c2), (.T7 c2 c0 c3 c1 c3), (.T7 c2 c0 c3 c2 c1), (.T7 c2 c0 c3 c2 c3), (.T7 c2 c0 c3 c2 c0), (.T7 c2 c0 c3 c0 c2), (.T7 c2 c0 c0 c2 c0), (.T7 c2 c0 c0 c3 c2), (.T7 c2 c0 c0 c3 c0), (.T7 c2 c0 c0 c1 c2), (.T7 c2 c0 c0 c1 c0), (.T7 c3 c0 c1 c2 c1), (.T7 c3 c0 c1 c2 c3), (.T7 c3 c0 c1 c3 c1), (.T7 c3 c0 c1 c3 c2), (.T7 c3 c0 c1 c3 c0), (.T7 c3 c0 c1 c0 c3), (.T7 c3 c0 c2 c1 c2), (.T7 c3 c0 c2 c1 c3), (.T7 c3 c0 c2 c3 c1), (.T7 c3 c0 c2 c3 c2), (.T7 c3 c0 c2 c3 c0), (.T7 c3 c0 c2 c0 c3), (.T7 c3 c0 c0 c2 c3), (.T7 c3 c0 c0 c2 c0), (.T7 c3 c0 c0 c3 c0), (.T7 c3 c0 c0 c1 c3), (.T7 c3 c0 c0 c1 c0), .ACC]
def nm (i : ℕ) : St := names.getD i .ACC

/-- every edge of the exported automaton is a transition of the named one -/
theorem simB : G0H6.V0.E.all (fun e => stepB (nm e.1) e.2.1 (nm e.2.2)) = true := by decide +kernel

theorem nm0 : nm 0 = .S := by decide +kernel
theorem nmACC : nm 589 = .ACC := by decide +kernel

theorem sim {a b : ℕ} {u : List Color} (h : Run G0H6.V0.E a u b) : RunS (nm a) u (nm b) := by
  induction u generalizing a with
  | nil => exact congrArg nm h
  | cons c u ih =>
    obtain ⟨m, hm, hr⟩ := h
    exact ⟨nm m, (List.all_eq_true.1 simB _ hm), ih hr⟩

theorem acc_runS {w : List Color} (h : G0H6.V0.Acc w) : RunS .S w .ACC := by
  obtain ⟨s, hs, f, hf, hr⟩ := h
  have h0 : s = 0 := by simpa [G0H6.V0] using hs
  have h1 : f = 589 := by simpa [G0H6.V0] using hf
  subst h0; subst h1
  rw [← nm0, ← nmACC]
  exact sim hr

theorem sS {c : Color} {m : St} (e : stepB .S c m = true) :
    ∃ h f0 f2, m = .R h f0 f2 ∧ f0 ≠ h ∧ f2 ≠ h ∧ f2 ≠ f0 ∧ c ≠ f0 ∧ c ≠ f2 := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sR {h f0 f c : Color} {m : St} (e : stepB (.R h f0 f) c m = true) :
    (∃ f2, m = .R h f0 f2 ∧ c ≠ f ∧ f2 ≠ h ∧ f2 ≠ f ∧ c ≠ f2) ∨ (m = .T0 h f0 f ∧ c ≠ f) := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT0 {h f0 f c : Color} {m : St} (e : stepB (.T0 h f0 f) c m = true) :
    m = .T1 h f0 ∧ c ≠ f ∧ c ≠ h := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT1 {h f0 c : Color} {m : St} (e : stepB (.T1 h f0) c m = true) : m = .T2 h f0 ∧ c ≠ h := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT2 {h f0 c : Color} {m : St} (e : stepB (.T2 h f0) c m = true) :
    ∃ b, m = .T3 h f0 b ∧ c ≠ h ∧ b ≠ h ∧ b ≠ c := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT3 {h f0 b c : Color} {m : St} (e : stepB (.T3 h f0 b) c m = true) : m = .T4 h f0 b ∧ c ≠ b := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT4 {h f0 b c : Color} {m : St} (e : stepB (.T4 h f0 b) c m = true) :
    ∃ cc, m = .T5 h f0 b cc ∧ c ≠ b ∧ cc ≠ b ∧ cc ≠ c := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT5 {h f0 b cc c : Color} {m : St} (e : stepB (.T5 h f0 b cc) c m = true) :
    m = .T6 h f0 b cc ∧ c ≠ cc := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT6 {h f0 b cc c : Color} {m : St} (e : stepB (.T6 h f0 b cc) c m = true) :
    ∃ d, m = .T7 h f0 b cc d ∧ c ≠ cc ∧ d ≠ cc ∧ d ≠ c := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT7 {h f0 b cc d c : Color} {m : St} (e : stepB (.T7 h f0 b cc d) c m = true) :
    m = .ACC ∧ c ≠ d ∧ c ≠ f0 ∧ ∃ e a, e ≠ d ∧ e ≠ h ∧ e ≠ f0 ∧ c ≠ e ∧
      a ≠ h ∧ a ≠ b ∧ a ≠ cc ∧ a ≠ d ∧ a ≠ e := by
  cases m
  case ACC =>
    simp only [stepB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at e
    obtain ⟨⟨h1, h2⟩, ee, -, ⟨a1, a2, a3, a4⟩, aa, -, b1, b2, b3, b4, b5⟩ := e
    exact ⟨rfl, h1, h2, ee, aa, a1, a2, a3, a4, b1, b2, b3, b4, b5⟩
  all_goals simp [stepB] at e
theorem sACC {c : Color} {m : St} : stepB .ACC c m = false := by cases m <;> rfl

theorem runS_acc_nil {u : List Color} (H : RunS .ACC u .ACC) : u = [] := by
  match u, H with
  | [], _ => rfl
  | _ :: _, ⟨_, e, _⟩ => simp [sACC] at e

/-- the tail: from `T0 h f0 f` exactly nine letters (`y`, then p0..p7) to acceptance -/
theorem tail_sound {h f0 f : Color} {u : List Color} (H : RunS (.T0 h f0 f) u .ACC) :
    ∃ (y p0 p1 p2 p3 p4 p5 p6 p7 a b c d e : Color), u = [p0, p1, p2, p3, p4, p5, p6, p7] ∧
      p0 ≠ f ∧ p0 ≠ h ∧ p1 ≠ h ∧ p2 ≠ h ∧ b ≠ h ∧ p2 ≠ b ∧ p3 ≠ b ∧ p4 ≠ b ∧ c ≠ b ∧ p4 ≠ c ∧
      p5 ≠ c ∧ p6 ≠ c ∧ d ≠ c ∧ p6 ≠ d ∧ p7 ≠ d ∧ p7 ≠ f0 ∧ e ≠ d ∧ e ≠ h ∧ e ≠ f0 ∧ p7 ≠ e ∧
      a ≠ h ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e := by
  match u, H with
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 :: u8,
      ⟨m1, e1, m2, e2, m3, e3, m4, e4, m5, e5, m6, e6, m7, e7, m8, e8, H8⟩ =>
    obtain ⟨rfl, a1, a2⟩ := sT0 e1
    obtain ⟨rfl, b1⟩ := sT1 e2
    obtain ⟨b, rfl, c1, c2, c3⟩ := sT2 e3
    obtain ⟨rfl, d1⟩ := sT3 e4
    obtain ⟨cc, rfl, f1, f2, f3⟩ := sT4 e5
    obtain ⟨rfl, g1⟩ := sT5 e6
    obtain ⟨d, rfl, k1, k2, k3⟩ := sT6 e7
    obtain ⟨rfl, l1, l2, e, a, m1', m2', m3', m4', n1, n2, n3, n4, n5⟩ := sT7 e8
    obtain rfl := runS_acc_nil H8
    exact ⟨c0, p0, p1, p2, p3, p4, p5, p6, p7, a, b, cc, d, e, rfl, a1, a2, b1, c1, c2, c3.symm, d1, f1, f2, f3.symm,
      g1, k1, k2, k3.symm, l1, l2, m1', m2', m3', m4', n1, n2, n3, n4, n5⟩
  | [], H => cases H
  | [_], ⟨_, e1, H1⟩ => obtain ⟨rfl, -⟩ := sT0 e1; cases H1
  | [_, _], ⟨_, e1, _, e2, H2⟩ => obtain ⟨rfl, -⟩ := sT0 e1; obtain ⟨rfl, -⟩ := sT1 e2; cases H2
  | [_, _, _], ⟨_, e1, _, e2, _, e3, H3⟩ =>
    obtain ⟨rfl, -⟩ := sT0 e1; obtain ⟨rfl, -⟩ := sT1 e2; obtain ⟨_, rfl, -⟩ := sT2 e3; cases H3
  | [_, _, _, _], ⟨_, e1, _, e2, _, e3, _, e4, H4⟩ =>
    obtain ⟨rfl, -⟩ := sT0 e1; obtain ⟨rfl, -⟩ := sT1 e2; obtain ⟨_, rfl, -⟩ := sT2 e3
    obtain ⟨rfl, -⟩ := sT3 e4; cases H4
  | [_, _, _, _, _], ⟨_, e1, _, e2, _, e3, _, e4, _, e5, H5⟩ =>
    obtain ⟨rfl, -⟩ := sT0 e1; obtain ⟨rfl, -⟩ := sT1 e2; obtain ⟨_, rfl, -⟩ := sT2 e3
    obtain ⟨rfl, -⟩ := sT3 e4; obtain ⟨_, rfl, -⟩ := sT4 e5; cases H5
  | [_, _, _, _, _, _], ⟨_, e1, _, e2, _, e3, _, e4, _, e5, _, e6, H6⟩ =>
    obtain ⟨rfl, -⟩ := sT0 e1; obtain ⟨rfl, -⟩ := sT1 e2; obtain ⟨_, rfl, -⟩ := sT2 e3
    obtain ⟨rfl, -⟩ := sT3 e4; obtain ⟨_, rfl, -⟩ := sT4 e5; obtain ⟨rfl, -⟩ := sT5 e6; cases H6
  | [_, _, _, _, _, _, _], ⟨_, e1, _, e2, _, e3, _, e4, _, e5, _, e6, _, e7, H7⟩ =>
    obtain ⟨rfl, -⟩ := sT0 e1; obtain ⟨rfl, -⟩ := sT1 e2; obtain ⟨_, rfl, -⟩ := sT2 e3
    obtain ⟨rfl, -⟩ := sT3 e4; obtain ⟨_, rfl, -⟩ := sT4 e5; obtain ⟨rfl, -⟩ := sT5 e6
    obtain ⟨_, rfl, -⟩ := sT6 e7; cases H7

/-- the run of fives: from `R h f0 f` to acceptance -/
theorem run_sound {h f0 : Color} : ∀ {f : Color} {u : List Color}, RunS (.R h f0 f) u .ACC →
    ∃ (u' : List Color) (y fk p0 p1 p2 p3 p4 p5 p6 p7 a b c d e : Color),
      u = u' ++ y :: [p0, p1, p2, p3, p4, p5, p6, p7] ∧ FiveRun h f u' fk ∧ y ≠ fk ∧
      p0 ≠ fk ∧ p0 ≠ h ∧ p1 ≠ h ∧ p2 ≠ h ∧ b ≠ h ∧ p2 ≠ b ∧ p3 ≠ b ∧ p4 ≠ b ∧ c ≠ b ∧ p4 ≠ c ∧
      p5 ≠ c ∧ p6 ≠ c ∧ d ≠ c ∧ p6 ≠ d ∧ p7 ≠ d ∧ p7 ≠ f0 ∧ e ≠ d ∧ e ≠ h ∧ e ≠ f0 ∧ p7 ≠ e ∧
      a ≠ h ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e
  | f, [], H => by cases H
  | f, c :: u, ⟨m, e, H⟩ => by
    rcases sR e with ⟨f2, rfl, hc, a1, a2, a3⟩ | ⟨rfl, hc⟩
    · obtain ⟨u', y, fk, p0, p1, p2, p3, p4, p5, p6, p7, a, b, cc, d, e', rfl, hr, rest⟩ := run_sound H
      exact ⟨c :: u', y, fk, p0, p1, p2, p3, p4, p5, p6, p7, a, b, cc, d, e', rfl, .cons hc a1 a2 a3.symm hr, rest⟩
    · obtain ⟨-, p0, p1, p2, p3, p4, p5, p6, p7, a, b, cc, d, e', rfl, r⟩ := tail_sound H
      exact ⟨[], c, f, p0, p1, p2, p3, p4, p5, p6, p7, a, b, cc, d, e', rfl, .nil f, hc, r⟩

/-- **Link.** Every word accepted by `G0H6.V0` extends into the inner vertices of H6. -/
theorem g0_ext6 {w : List Color} (hw : G0H6.V0.Acc w) : Ext6 w := by
  match w, acc_runS hw with
  | q0 :: w1, ⟨m1, e1, H1⟩ =>
    obtain ⟨h, f0, f2, rfl, a1, a2, a3, a4, a5⟩ := sS e1
    obtain ⟨u, y, fk, p0, p1, p2, p3, p4, p5, p6, p7, a, b, c, d, e, rfl, hr, r⟩ := run_sound H1
    exact ⟨h, a, b, c, d, e, f0, fk, y, p0, p1, p2, p3, p4, p5, p6, p7, q0 :: u, rfl, a1,
      .cons a4 a2 a3 a5.symm hr, r⟩
  | [], H => cases H

end FourColor.Sym.H6Link

