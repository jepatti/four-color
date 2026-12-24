module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# Maps from darts: the statement layer

Everything a reader needs to trust to read our map-level theorems. No proofs here, only
definitions, each with a plain-English gloss.

A **map** is a finite set of *darts* with three permutations `e` (edge), `n` (node) and
`f` (face) such that `n (f (e x)) = x` for every dart. Think of a dart as one side of one
edge end; `f` walks round a face, `n` round a vertex, `e` crosses the edge. This is the
"hypermap" of Gonthier and Werner's formal proof of the four color theorem.
-/

namespace FCT

open Equiv

universe u v

/-- A map: three permutations of the darts whose composite `n ∘ f ∘ e` is the identity. -/
structure Map (D : Type u) where
  e : Perm D
  n : Perm D
  f : Perm D
  nfe : ∀ x, n (f (e x)) = x

namespace Map

variable {D : Type u} (M : Map D)

/-- The number of orbits (cycles) of a permutation. -/
noncomputable def orbits (p : Perm D) : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid p))

/-- Two darts are linked when one is the image of the other under `e`, `n` or `f`. -/
def Link (x y : D) : Prop := y = M.e x ∨ y = M.n x ∨ y = M.f x

/-- The number of connected components. -/
noncomputable def components : ℕ :=
  Nat.card (Quotient (⟨Relation.EqvGen M.Link, Relation.EqvGen.is_equivalence _⟩ : Setoid D))

/-- **Planar**: Euler's formula holds, `darts + 2 · components = edges + vertices + faces`
(counting orbits of `e`, `n` and `f`). -/
def Planar : Prop := Nat.card D + 2 * M.components = orbits M.e + orbits M.n + orbits M.f

/-- **Bridgeless**: no edge has the same face on both sides. -/
def Bridgeless : Prop := ∀ x, ¬ M.f.SameCycle x (M.e x)

/-- **Plain**: every edge has exactly two darts (`e` is an involution with no fixed dart). -/
def Plain : Prop := ∀ x, M.e (M.e x) = x ∧ M.e x ≠ x

/-- **Precubic**: every vertex has at most three darts. -/
def Precubic : Prop := ∀ x, Function.minimalPeriod M.n x ≤ 3

/-- The number of darts (sides) of the face through `x`. -/
noncomputable def faceSize (x : D) : ℕ := Function.minimalPeriod M.f x

/-- A **coloring of the faces** with four colors: constant round each face, different on
the two sides of every edge. -/
def Coloring (k : D → Fin 4) : Prop := ∀ x, k (M.f x) = k x ∧ k (M.e x) ≠ k x

/-- Four-colorable: some four-coloring of the faces exists. -/
def FourColorable : Prop := ∃ k, M.Coloring k

/-- A **minimal counterexample**: planar, bridgeless, plain and precubic, not
four-colorable, and every such map with fewer darts is four-colorable. -/
def MinCounterexample {D : Type v} [Finite D] (M : Map D) : Prop :=
  M.Planar ∧ M.Bridgeless ∧ M.Plain ∧ M.Precubic ∧ ¬ M.FourColorable ∧
    ∀ {D' : Type v} [Finite D'] (M' : Map D'),
      M'.Planar → M'.Bridgeless → M'.Plain → M'.Precubic → Nat.card D' < Nat.card D →
        M'.FourColorable

end Map

/-- **The four color theorem for maps**: every planar bridgeless map is four-colorable. -/
def FourColorStatement : Prop :=
  ∀ {D : Type} [Finite D] (M : Map D), M.Planar → M.Bridgeless → M.FourColorable

end FCT
