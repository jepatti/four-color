import FourColorGeometry.MW.MWCtr
import FourColorGeometry.MW.MWName
import FourColorGeometry.Franklin.FrFinal

/-! # Mixed wheels: the spider contract

Legs (left to right from `w_0`): `w_0` is a leg; face `i + 1` is a leg iff its left corner
(position `2 + Sp i`) is an outer corner (even) and face `i` is not a leg.  Feet of a leg: its
even (outer corner) ring neighbors.  Contract edges: hub–leg and leg–foot. -/

namespace FourColor
namespace MW

open _root_.List

/-- leg flags -/
def legB (mid : List Bool) (last : Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => (Sp mid last i % 2 == 0) && !legB mid last i

instance (mid : List Bool) (last : Bool) (R i x : ℕ) : Decidable (WAdj mid last R i x) := by
  unfold WAdj; infer_instance

/-- spider edges, one orientation (`R` ring size, `n` hub degree) -/
def SpE (mid : List Bool) (last : Bool) (R n x y : ℕ) : Prop :=
  R ≤ y ∧ y < R + n ∧ legB mid last (y - R) = true ∧
    (x = R + n ∨ (x < R ∧ x % 2 = 0 ∧ WAdj mid last R (y - R) x))

instance (mid : List Bool) (last : Bool) (R n x y : ℕ) : Decidable (SpE mid last R n x y) := by
  unfold SpE; infer_instance

def SpS (mid : List Bool) (last : Bool) (R n x y : ℕ) : Prop :=
  SpE mid last R n x y ∨ SpE mid last R n y x

instance (mid : List Bool) (last : Bool) (R n x y : ℕ) : Decidable (SpS mid last R n x y) := by
  unfold SpS; infer_instance

/-- contract: indices of spider edges in the kernel edge list -/
def mwCC (mid : List Bool) (last : Bool) : List ℕ :=
  (range (mwC mid last).length).filter fun t =>
    decide (SpS mid last (rq mid last + 1) (mid.length + 2)
      ((mwC mid last).getD t (0, 0)).1 ((mwC mid last).getD t (0, 0)).2)

/-- **The mixed wheel with its spider contract.** -/
def cfMW (mid : List Bool) (last : Bool) : Config := ⟨false, mwCC mid last, mwProg mid last⟩

/-- exempt faces: the hexagons among the wheel faces -/
def mwEx (mid : List Bool) (last : Bool) : List ℕ :=
  ((range (mid.length + 2)).filter fun i => (true :: mid ++ [last]).getD i false).map
    (rq mid last + 1 + ·)

end MW
end FourColor

namespace FourColor.MW
open _root_.List
def faces (bs : List Bool) : List Bool := bs.flatMap fun b => if b then [true] else [false, false]
def chk (bs : List Bool) : Bool × Bool × Bool × ℕ :=
  let ds := faces bs; let mid := ds.tail.dropLast; let l := ds.getLast?.getD true
  let cf := cfMW mid l; let cp := cf.prog
  let rows := adjRows cp; let N := cprsize cp + cpksize cp
  (liftCheckB5X cf rows (nearMatrix5 (cprsize cp) N rows) (mwEx mid l),
   cpradius2 cp (cpksize cp), (ringAr cp).all (fun a => 3 ≤ a && a ≤ 6), cf.contract.length)
end FourColor.MW
