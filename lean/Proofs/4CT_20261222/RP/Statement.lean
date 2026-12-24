module

public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# The four color theorem for maps in the real plane: the statement

A literal transcription of Gonthier's `realplane.v`, definitions only, so that our final theorem can be read against his
`four_color` (`fourcolor.v`) line by line. Names follow his, in `CamelCase` where Lean needs a structure.

Source: G. Gonthier and B. Werner, *The Four Color Theorem*, Coq (now Rocq) development, rocq-community/fourcolor,
file `theories/proof/realplane.v` at commit `c1d6b1c`. Copyright Microsoft Corporation and Inria, distributed under the terms of CeCILL-B;
so is this transcription. The license is in `LICENSE.CeCILL-B` in this folder.

Gonthier states the theorem for an arbitrary model of the reals; we use Mathlib's `ℝ` (every
model is isomorphic to it, his `realcategorical.v`). His `point` is a pair of reals, a
`region` is a predicate on points and a `map` is a relation between points, whose classes
(when it is a partial equivalence relation) are the regions of the map.
-/

namespace RP

/-- A point of the real plane. -/
abbrev Point := ℝ × ℝ

/-- Point sets ("regions" in the common, not the topological, sense). -/
def Region := Point → Prop

/-- Maps are relations between points; proper maps are partial equivalence relations, and
`m z` is the region of `z`. -/
def PMap := Point → Region

/-- An open interval `(x, y)` of reals. -/
structure Interval where
  lo : ℝ
  hi : ℝ

/-- An open rectangle: a product of two open intervals. -/
structure Rectangle where
  hspan : Interval
  vspan : Interval

def inInterval (s : Interval) : ℝ → Prop := fun t => s.lo < t ∧ t < s.hi

def inRectangle (rr : Rectangle) : Region := fun z => inInterval rr.hspan z.1 ∧ inInterval rr.vspan z.2

/-! Elementary set theory for the plane. -/

def union (r1 r2 : Region) : Region := fun z => r1 z ∨ r2 z

def intersect (r1 r2 : Region) : Region := fun z => r1 z ∧ r2 z

def Nonempty (r : Region) : Prop := ∃ z : Point, r z

def Subregion (r1 r2 : Region) : Prop := ∀ z : Point, r1 z → r2 z

def Meet (r1 r2 : Region) : Prop := Nonempty (intersect r1 r2)

/-- A plain map: a partial equivalence relation, whose classes are the regions of the map. -/
structure PlainMap (m : PMap) : Prop where
  map_sym : ∀ z1 z2, m z1 z2 → m z2 z1
  map_trans : ∀ z1 z2, m z1 z2 → Subregion (m z2) (m z1)

/-- The region covered by a map. -/
def cover (m : PMap) : Region := fun z => m z z

/-- Each region of `m1` is included in a region of `m2`. -/
def Submap (m1 m2 : PMap) : Prop := ∀ z, Subregion (m1 z) (m2 z)

/-- `m` has at most `n` regions. -/
def AtMostRegions (n : ℕ) (m : PMap) : Prop :=
  ∃ f : ℕ → Point, ∀ z, cover m z → ∃ i : ℕ, i < n ∧ m (f i) z

/-! Elementary topology. -/

def Open (r : Region) : Prop :=
  ∀ z, r z → ∃ u : Rectangle, inRectangle u z ∧ Subregion (inRectangle u) r

def closure (r : Region) : Region :=
  fun z => ∀ u, Open u → u z → Meet r u

def Connected (r : Region) : Prop :=
  ∀ u v, Open u → Open v → Subregion r (union u v) → Meet u r → Meet v r → Meet u v

/-- A simple map: plain, with open and connected regions. -/
structure SimpleMap (m : PMap) : Prop where
  simple_map_plain : PlainMap m
  simple_map_open : ∀ z, Open (m z)
  simple_map_connected : ∀ z, Connected (m z)

/-- A simple map with finitely many regions. -/
structure FiniteSimpleMap (m : PMap) : Prop where
  finite_simple_map_simple : SimpleMap m
  finite_simple_map_finite : ∃ n, AtMostRegions n m

/-! Borders, corners, adjacency and coloring. -/

/-- The common border of the regions of `z1` and `z2`. -/
def border (m : PMap) (z1 z2 : Point) : Region :=
  intersect (closure (m z1)) (closure (m z2))

/-- The regions of `m` whose closure contains `z`. -/
def cornerMap (m : PMap) (z : Point) : PMap :=
  fun z1 z2 => m z1 z2 ∧ closure (m z1) z

/-- Points in the closure of at most two regions. -/
def notCorner (m : PMap) : Region :=
  fun z => AtMostRegions 2 (cornerMap m z)

/-- Two regions are adjacent when they are different and share a non-corner border point. -/
def Adjacent (m : PMap) (z1 z2 : Point) : Prop :=
  ¬ m z1 z2 ∧ Meet (notCorner m) (border m z1 z2)

/-- `k` colors `m`: `k` is a plain map (its regions are the color classes) covering the points
of `m`, constant on each region of `m`, and different on adjacent regions. -/
structure Coloring (m k : PMap) : Prop where
  coloring_plain : PlainMap k
  coloring_cover : Subregion (cover k) (cover m)
  coloring_consistent : Submap m k
  coloring_adjacent : ∀ z1 z2, Adjacent m z1 z2 → ¬ k z1 z2

/-- `m` can be colored with at most `n` colors. -/
def ColorableWith (n : ℕ) (m : PMap) : Prop :=
  ∃ k, Coloring m k ∧ AtMostRegions n k

/-- **The four color theorem** (Gonthier's `four_color`): every simple map in the real plane
can be colored with four colors. -/
def FourColorTheorem : Prop := ∀ m : PMap, SimpleMap m → ColorableWith 4 m

end RP
