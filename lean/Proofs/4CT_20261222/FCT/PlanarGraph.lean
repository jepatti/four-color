module

public import FCT.Map
public import FCT.Perm.SwapCycles
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

/-!
# The four color theorem for planar graphs (vertex colorings)

A corollary of the map form, for Mathlib's `SimpleGraph`.

A **combinatorial embedding** of a graph is a rotation system: a permutation `rot` of the
darts (ordered adjacent pairs) that keeps the tail vertex of each dart and cycles through all
darts leaving that vertex, i.e. a cyclic order of the neighbors around every vertex. Its faces
are the cycles of `rot ∘ symm`. The embedding is **planar** when Euler's formula holds:

  `#darts + 2 · #components = #edges + #faces + #(vertices with a neighbor)`,

that is `V − E + F = 2` per connected component (`#darts = 2E`). This is the classical
Heffter–Edmonds description of a graph drawn on the sphere or plane. (The equivalence with
"drawn in the plane without crossings" is a theorem of topology that is not formalized here.)

`colorable_four_of_planar`: a finite graph with a planar embedding is 4-colorable.
Proof: the dual map (faces = vertices of the graph) is planar and bridgeless because the graph
has no loops; a face coloring of that map is a vertex coloring of the graph.
-/

namespace FCT.Graph

open Equiv Function FCT

variable {V : Type} {G : SimpleGraph V}

/-- A rotation system: a cyclic order of the darts around each vertex. -/
structure RotationSystem (G : SimpleGraph V) where
  /-- next dart around the same tail vertex -/
  rot : Perm G.Dart
  fst_rot : ∀ d, (rot d).fst = d.fst
  /-- the darts at one vertex form a single cycle -/
  cyclic : ∀ d d' : G.Dart, d.fst = d'.fst → rot.SameCycle d d'

/-- Reversing a dart, as a permutation. -/
def flip (G : SimpleGraph V) : Perm G.Dart :=
  ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm, SimpleGraph.Dart.symm_involutive,
    SimpleGraph.Dart.symm_involutive⟩

/-- The dual map of an embedding: edges are the edges of `G`, faces are the vertices of `G`
(cycles of `rot`), nodes are the faces of the embedding (cycles of `rot ∘ symm`). -/
def RotationSystem.toMap (E : RotationSystem G) : Map G.Dart :=
  ⟨flip G, (E.rot * flip G)⁻¹, E.rot, fun x => by simp [Perm.mul_apply]⟩

/-- Euler's formula for the embedding: `2E + 2c = E + F + V'`. -/
def RotationSystem.Planar (E : RotationSystem G) : Prop := E.toMap.Planar

/-- Written out: darts, components, edges, faces of the embedding, vertices with a neighbor. -/
theorem RotationSystem.planar_iff (E : RotationSystem G) :
    E.Planar ↔ Nat.card G.Dart + 2 * E.toMap.components =
      Map.orbits (flip G) + Map.orbits (E.rot * flip G)⁻¹ + Map.orbits E.rot := Iff.rfl

instance [Finite V] : Finite G.Dart :=
  Finite.of_injective (fun d : G.Dart => d.toProd) fun a b h => (SimpleGraph.Dart.ext_iff a b).2 h

/-- **Four color theorem, planar graph form.** -/
theorem colorable_four_of_planar [Finite V] (h4 : FourColorStatement) (E : RotationSystem G)
    (hP : E.Planar) : G.Colorable 4 := by
  classical
  have hfst : ∀ x y : G.Dart, E.rot.SameCycle x y → x.fst = y.fst := fun x y h =>
    sameCycle_rec E.rot (R := fun x y : G.Dart => x.fst = y.fst)
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun z => (E.fst_rot z).symm) h
  have hB : E.toMap.Bridgeless := by
    intro x hx
    have := hfst _ _ hx
    exact G.ne_of_adj x.adj this
  obtain ⟨k, hk⟩ := h4 E.toMap hP hB
  have hcyc : ∀ x y : G.Dart, E.rot.SameCycle x y → k x = k y := fun x y h =>
    sameCycle_rec E.rot (R := fun x y : G.Dart => k x = k y)
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun z => ((hk z).1).symm) h
  let c : V → Fin 4 := fun v => if h : ∃ d : G.Dart, d.fst = v then k h.choose else 0
  have hc : ∀ d : G.Dart, c d.fst = k d := by
    intro d
    have hex : ∃ d' : G.Dart, d'.fst = d.fst := ⟨d, rfl⟩
    simp only [c, hex, ↓reduceDIte]
    exact hcyc _ _ (E.cyclic _ _ hex.choose_spec)
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro v w hvw
  have h1 : c v = k ⟨(v, w), hvw⟩ := hc ⟨(v, w), hvw⟩
  have h2 : c w = k (SimpleGraph.Dart.symm ⟨(v, w), hvw⟩) :=
    hc (SimpleGraph.Dart.symm ⟨(v, w), hvw⟩)
  have h3 : k (SimpleGraph.Dart.symm ⟨(v, w), hvw⟩) ≠ k ⟨(v, w), hvw⟩ := (hk ⟨(v, w), hvw⟩).2
  intro heq
  exact h3 (by rw [← h1, ← h2]; exact heq.symm)

end FCT.Graph
