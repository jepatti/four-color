module

public import FCT.PlanarGraph
public import FCT.Iso
public import FCT.Adjacent
public import FCT.Expand
public import FCT.KempeRing
public import FCT.Controls.Statement

@[expose] public section

/-!
# Planar graph form ⇔ map form

`graph_iff_map`: "every finite graph with a planar rotation system is 4-colorable" is
equivalent to `FourColorStatement` (every planar bridgeless map has a 4-coloring of its faces).

* `→` (this file): the **face graph** of a map whose edges have two darts, no bridge, and in
  which two faces share at most one edge, has a rotation system whose dual map is the original
  map up to relabeling the darts, hence planar. A vertex coloring of the face graph is a face
  coloring of the map. A minimal counterexample has these properties (`one_edge`), so the
  graph form rules it out (`fourColor_of_noGood`).
* `←`: `colorable_four_of_planar` (FCT/PlanarGraph.lean).

Control: the face graph of the tetrahedron map is planar and not 3-colorable, so the graph
statement is not vacuous and 4 cannot be lowered.
-/

namespace FCT.Graph

open Equiv Function FCT

/-- **Four color theorem, planar graph form** (rotation systems). -/
def GraphStatement : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (E : RotationSystem G), E.Planar → G.Colorable 4

/-- Planarity is invariant under relabeling the darts. -/
theorem planar_congr {D D' : Type} [Finite D] [Finite D'] (φ : D ≃ D') (M : Map D) (M' : Map D')
    (he : ∀ x, φ (M.e x) = M'.e (φ x)) (hn : ∀ x, φ (M.n x) = M'.n (φ x))
    (hf : ∀ x, φ (M.f x) = M'.f (φ x)) : M.Planar ↔ M'.Planar := by
  unfold Map.Planar
  rw [Nat.card_congr φ, Map.components_eq, Map.components_eq, ncomp_congr φ _ _ _ _ _ _ he hn hf,
    Map.orbits_eq, Map.orbits_eq, Map.orbits_eq, Map.orbits_eq, Map.orbits_eq, Map.orbits_eq,
    ncyc_congr φ _ _ he, ncyc_congr φ _ _ hn, ncyc_congr φ _ _ hf]

namespace FaceGraph

variable {D : Type} (M : Map D)

/-- Faces of `M`. -/
abbrev V := Quotient (Perm.SameCycle.setoid M.f)

/-- Two darts lie on one face. -/
def face (x : D) : V M := Quotient.mk _ x

/-- Two faces share at most one edge. -/
def OneEdge : Prop := ∀ a c, M.f.SameCycle a c → M.f.SameCycle (M.e a) (M.e c) → a = c

theorem face_eq {x y : D} : face M x = face M y ↔ M.f.SameCycle x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem face_f (x : D) : face M (M.f x) = face M x :=
  (face_eq M).2 (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _))

/-- The face graph: faces adjacent when they meet along an edge. -/
def graph (hp : M.Plain) (hb : M.Bridgeless) : SimpleGraph (V M) where
  Adj A B := ∃ x, face M x = A ∧ face M (M.e x) = B
  symm := ⟨by
    rintro A B ⟨x, rfl, rfl⟩
    exact ⟨M.e x, rfl, by rw [(hp x).1]⟩⟩
  loopless := ⟨by
    rintro A ⟨x, rfl, h⟩
    exact hb x ((face_eq M).1 h.symm)⟩

variable {M}
variable (hp : M.Plain) (hb : M.Bridgeless)

/-- The dart of the face graph crossing the edge of `x`, from the face of `x`. -/
def dart (x : D) : (graph M hp hb).Dart := ⟨(face M x, face M (M.e x)), ⟨x, rfl, rfl⟩⟩

theorem dart_bij (h1 : OneEdge M) : Bijective (dart hp hb) := by
  constructor
  · intro a c h
    have h' := congrArg SimpleGraph.Dart.toProd h
    simp only [dart, Prod.mk.injEq] at h'
    exact h1 a c ((face_eq M).1 h'.1) ((face_eq M).1 h'.2)
  · rintro ⟨⟨A, B⟩, x, hA, hB⟩
    exact ⟨x, (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext hA hB)⟩

variable (h1 : OneEdge M)

/-- Darts of `M` ≃ darts of its face graph. -/
noncomputable def phi : D ≃ (graph M hp hb).Dart := Equiv.ofBijective _ (dart_bij hp hb h1)

theorem phi_apply (x : D) : phi hp hb h1 x = dart hp hb x := rfl

/-- The rotation system: `f` transported to the face graph. -/
noncomputable def rotSys [Finite D] : RotationSystem (graph M hp hb) where
  rot := ((phi hp hb h1).symm.trans M.f).trans (phi hp hb h1)
  fst_rot := by
    intro d
    obtain ⟨x, rfl⟩ := (phi hp hb h1).surjective d
    show (dart hp hb (M.f ((phi hp hb h1).symm (phi hp hb h1 x)))).fst = (dart hp hb x).fst
    rw [Equiv.symm_apply_apply]
    exact face_f M x
  cyclic := by
    intro d d' hd
    obtain ⟨x, rfl⟩ := (phi hp hb h1).surjective d
    obtain ⟨y, rfl⟩ := (phi hp hb h1).surjective d'
    have hxy : M.f.SameCycle x y := (face_eq M).1 hd
    exact (sameCycle_congr (phi hp hb h1) M.f _ (fun z => by simp) x y).1 hxy

theorem phi_f [Finite D] (x : D) :
    phi hp hb h1 (M.f x) = (rotSys hp hb h1).toMap.f (phi hp hb h1 x) := by
  show _ = ((phi hp hb h1).symm.trans M.f).trans (phi hp hb h1) _
  simp

theorem phi_e [Finite D] (x : D) :
    phi hp hb h1 (M.e x) = (rotSys hp hb h1).toMap.e (phi hp hb h1 x) := by
  show dart hp hb (M.e x) = SimpleGraph.Dart.symm (dart hp hb x)
  apply SimpleGraph.Dart.ext
  simp only [dart, SimpleGraph.Dart.symm_toProd, Prod.swap_prod_mk, (hp x).1]

theorem phi_n [Finite D] (x : D) :
    phi hp hb h1 (M.n x) = (rotSys hp hb h1).toMap.n (phi hp hb h1 x) := by
  show _ = ((rotSys hp hb h1).rot * flip (graph M hp hb))⁻¹ _
  rw [Perm.eq_inv_iff_eq, Perm.mul_apply]
  have h2 := phi_e hp hb h1 (M.n x)
  have h3 := phi_f hp hb h1 (M.e (M.n x))
  change _ = flip (graph M hp hb) _ at h2
  change _ = (rotSys hp hb h1).rot _ at h3
  rw [← h2, ← h3, Map.f_e_eq, Equiv.symm_apply_apply]

theorem planar_iff [Finite D] : (rotSys hp hb h1).Planar ↔ M.Planar :=
  (planar_congr (phi hp hb h1) M _ (phi_e hp hb h1) (phi_n hp hb h1) (phi_f hp hb h1)).symm

/-- A vertex coloring of the face graph is a face coloring of the map. -/
theorem fourColorable_of_colorable (hc : (graph M hp hb).Colorable 4) : M.FourColorable := by
  obtain ⟨C⟩ := hc
  refine ⟨fun x => C (face M x), fun x => ⟨by simp only [face_f], ?_⟩⟩
  exact (C.valid ⟨x, rfl, rfl⟩).symm

end FaceGraph

/-- **Graph form ⇒ map form.** -/
theorem map_of_graph (h : GraphStatement) : FourColorStatement := by
  apply fourColor_of_noGood
  intro D _ _ G hP hp hb hc hn hmin hnc
  have h1 : FaceGraph.OneEdge G := fun a c ha hc' =>
    Map.one_edge hp hP hb hmin hc hn hnc ha hc'
  have hP' := (FaceGraph.planar_iff hp hb h1).2 hP
  exact hnc (FaceGraph.fourColorable_of_colorable hp hb (h _ _ _ hP'))

/-- **Graph form ⇔ map form.** -/
theorem graph_iff_map : GraphStatement ↔ FourColorStatement :=
  ⟨map_of_graph, fun h4 _ _ _ E hP => colorable_four_of_planar h4 E hP⟩

/-! ## Control: the tetrahedron's face graph is planar and needs four colors -/

section Control
open FCT.Controls.Stmt

private def lab : Fin 12 → Fin 4 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3]

private theorem lab_of_sc {x y : Fin 12} (h : k4.f.SameCycle x y) : lab x = lab y :=
  sameCycle_rec k4.f (R := fun x y => lab x = lab y) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    (by decide +kernel) h

private theorem sc_of_lab {x y : Fin 12} (h : lab x = lab y) : k4.f.SameCycle x y := by
  have key : ∀ x : Fin 12, k4.f.SameCycle ((![0, 3, 6, 9] : Fin 4 → Fin 12) (lab x)) x := by
    intro x
    have hd : (⇑k4.f)^[(![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2] : Fin 12 → ℕ) x]
        ((![0, 3, 6, 9] : Fin 4 → Fin 12) (lab x)) = x := by revert x; decide +kernel
    have := sameCycle_iter (σ := k4.f) ((![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2] : Fin 12 → ℕ) x)
      ((![0, 3, 6, 9] : Fin 4 → Fin 12) (lab x))
    rwa [hd] at this
  exact ((key x).symm.trans (h ▸ key y))

theorem k4_plain : k4.Plain := by unfold Map.Plain; decide +kernel

theorem k4_oneEdge : FaceGraph.OneEdge k4 := by
  have hd : ∀ a c : Fin 12, lab a = lab c → lab (k4.e a) = lab (k4.e c) → a = c := by
    decide +kernel
  exact fun a c h1 h2 => hd a c (lab_of_sc h1) (lab_of_sc h2)

/-- **Control.** Some finite graph has a planar rotation system and is not 3-colorable. -/
theorem exists_planar_not_three :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (E : RotationSystem G),
      E.Planar ∧ ¬ G.Colorable 3 := by
  refine ⟨_, inferInstance, FaceGraph.graph k4 k4_plain k4_bridgeless,
    FaceGraph.rotSys k4_plain k4_bridgeless k4_oneEdge,
    (FaceGraph.planar_iff _ _ _).2 k4_planar, ?_⟩
  rintro ⟨C⟩
  have hfin : ∀ g : Fin 4 → Fin 3, ∃ x : Fin 12, g (lab x) = g (lab (k4.e x)) := by
    decide +kernel
  obtain ⟨x, hx⟩ := hfin fun i => C (FaceGraph.face k4 ((![0, 3, 6, 9] : Fin 4 → Fin 12) i))
  have hrep : ∀ y : Fin 12, FaceGraph.face k4 ((![0, 3, 6, 9] : Fin 4 → Fin 12) (lab y)) =
      FaceGraph.face k4 y := fun y => (FaceGraph.face_eq k4).2 (sc_of_lab (by revert y; decide +kernel))
  simp only [hrep] at hx
  exact C.valid ⟨x, rfl, rfl⟩ hx

end Control

end FCT.Graph
