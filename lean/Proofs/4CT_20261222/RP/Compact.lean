module

public import RP.Statement
public import Mathlib.Combinatorics.SimpleGraph.Finsubgraph

@[expose] public section

/-!
# From finite maps to all maps (compactness), and coloring functions

* `colorable_of_fn`: a color function constant on regions and different on adjacent regions
  gives a `Coloring` with at most four colors in Gonthier's sense (a plain map `k`).
* `colorFn_of_finite`: if every simple map with finitely many regions has such a color
  function, so does every simple map. Compactness in the form of Mathlib's
  `SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom` on the adjacency graph of points;
  a finite subgraph is colored through the sub-map made of the regions of its points.
(Gonthier's `finitize.v` does this step by an
explicit enumeration of grid points and minimal colorings.)
-/

namespace RP

open Classical

/-! ### Plain maps -/

section Plain

variable {m : PMap} (hm : PlainMap m)
include hm

theorem cover_left {z z' : Point} (h : m z z') : cover m z :=
  hm.map_trans z z' h z (hm.map_sym z z' h)

theorem cover_right {z z' : Point} (h : m z z') : cover m z' :=
  cover_left hm (hm.map_sym z z' h)

theorem region_eq {z z' : Point} (h : m z z') : m z = m z' := by
  funext y
  exact propext ⟨fun hy => hm.map_trans z' z (hm.map_sym z z' h) y hy,
    fun hy => hm.map_trans z z' h y hy⟩

end Plain

/-! ### Elementary topology facts -/

/-- A rectangle round a point. -/
def box (z : Point) : Rectangle := ⟨⟨z.1 - 1, z.1 + 1⟩, ⟨z.2 - 1, z.2 + 1⟩⟩

theorem mem_box (z : Point) : inRectangle (box z) z := by
  simp [inRectangle, inInterval, box]

theorem open_rect (u : Rectangle) : Open (inRectangle u) :=
  fun _ hz => ⟨u, hz, fun _ h => h⟩

theorem nonempty_of_closure {r : Region} {z : Point} (h : closure r z) : Nonempty r := by
  obtain ⟨y, hy, -⟩ := h _ (open_rect (box z)) (mem_box z)
  exact ⟨y, hy⟩

theorem open_congr {r r' : Region} (h : ∀ y, r y ↔ r' y) (hr : Open r) : Open r' := by
  intro z hz
  obtain ⟨u, hu, hsub⟩ := hr z ((h z).2 hz)
  exact ⟨u, hu, fun y hy => (h y).1 (hsub y hy)⟩

theorem connected_congr {r r' : Region} (h : ∀ y, r y ↔ r' y) (hr : Connected r) :
    Connected r' := by
  intro u v hu hv hsub hur hvr
  refine hr u v hu hv (fun y hy => hsub y ((h y).1 hy)) ?_ ?_
  · obtain ⟨y, h1, h2⟩ := hur; exact ⟨y, h1, (h y).2 h2⟩
  · obtain ⟨y, h1, h2⟩ := hvr; exact ⟨y, h1, (h y).2 h2⟩

theorem closure_congr {r r' : Region} (h : ∀ y, r y ↔ r' y) {z : Point} (hc : closure r z) :
    closure r' z := by
  intro u hu huz
  obtain ⟨y, h1, h2⟩ := hc u hu huz
  exact ⟨y, (h y).1 h1, h2⟩

/-! ### Adjacency -/

section Adj

variable {m : PMap} (hm : PlainMap m)
include hm

theorem adjacent_cover {z z' : Point} (h : Adjacent m z z') : cover m z ∧ cover m z' := by
  obtain ⟨-, p, -, h1, h2⟩ := h
  obtain ⟨y, hy⟩ := nonempty_of_closure h1
  obtain ⟨y', hy'⟩ := nonempty_of_closure h2
  exact ⟨cover_left hm hy, cover_left hm hy'⟩

theorem adjacent_symm {z z' : Point} (h : Adjacent m z z') : Adjacent m z' z := by
  obtain ⟨h1, p, h2, h3, h4⟩ := h
  exact ⟨fun h => h1 (hm.map_sym _ _ h), p, h2, h4, h3⟩

/-- Adjacency only depends on the two regions. -/
theorem adjacent_congr {z1 z2 w1 w2 : Point} (h1 : m z1 w1) (h2 : m z2 w2)
    (h : Adjacent m z1 z2) : Adjacent m w1 w2 := by
  have e1 := region_eq hm h1
  have e2 := region_eq hm h2
  obtain ⟨hn, p, hp, hb⟩ := h
  refine ⟨fun hw => hn ?_, p, hp, ?_⟩
  · have a1 : m z1 w2 := hm.map_trans z1 w1 h1 w2 hw
    exact hm.map_trans z1 w2 a1 z2 (hm.map_sym _ _ h2)
  · unfold border at hb ⊢; rw [← e1, ← e2]; exact hb

end Adj

/-! ### Color functions -/

/-- A four-coloring as a function: constant on regions, different on adjacent regions. -/
def ColorFn (m : PMap) (c : Point → Fin 4) : Prop :=
  (∀ z z', m z z' → c z = c z') ∧ (∀ z z', Adjacent m z z' → c z ≠ c z')

theorem colorable_of_fn {m : PMap} (hm : PlainMap m) {c : Point → Fin 4} (hc : ColorFn m c) :
    ColorableWith 4 m := by
  let k : PMap := fun z1 z2 => cover m z1 ∧ cover m z2 ∧ c z1 = c z2
  refine ⟨k, ⟨⟨fun z1 z2 h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun z1 z2 h y hy =>
    ⟨h.1, hy.2.1, h.2.2.trans hy.2.2⟩⟩, fun z h => h.1,
    fun z y hy => ⟨cover_left hm hy, cover_right hm hy, hc.1 z y hy⟩,
    fun z1 z2 h hk => hc.2 z1 z2 h hk.2.2⟩, ?_⟩
  refine ⟨fun i => if h : ∃ z, cover m z ∧ (c z).val = i then h.choose else (0, 0), ?_⟩
  intro z hz
  refine ⟨(c z).val, (c z).2, ?_⟩
  have h : ∃ w, cover m w ∧ (c w).val = (c z).val := ⟨z, hz.1, rfl⟩
  simp only [dite_eq_left h]
  exact ⟨h.choose_spec.1, hz.1, Fin.ext h.choose_spec.2⟩

/-! ### Sub-maps made of some regions -/

/-- The regions of `m` that contain a point of `P`. -/
def subMap (m : PMap) (P : Point → Prop) : PMap := fun z z' => m z z' ∧ ∃ w, P w ∧ m w z

section Sub

variable {m : PMap} (hm : PlainMap m) (P : Point → Prop)
include hm

theorem subMap_plain : PlainMap (subMap m P) where
  map_sym z1 z2 h := ⟨hm.map_sym _ _ h.1, by
    obtain ⟨w, hw, hwz⟩ := h.2
    exact ⟨w, hw, hm.map_trans w z1 hwz z2 h.1⟩⟩
  map_trans z1 z2 h y hy := ⟨hm.map_trans z1 z2 h.1 y hy.1, h.2⟩

theorem subMap_region {z : Point} (hz : ∃ w, P w ∧ m w z) (y : Point) :
    m z y ↔ subMap m P z y :=
  ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩

theorem subMap_simple (hs : SimpleMap m) : SimpleMap (subMap m P) where
  simple_map_plain := subMap_plain hm P
  simple_map_open z := by
    by_cases hz : ∃ w, P w ∧ m w z
    · exact open_congr (subMap_region hm P hz) (hs.simple_map_open z)
    · intro y hy; exact absurd hy.2 hz
  simple_map_connected z := by
    by_cases hz : ∃ w, P w ∧ m w z
    · exact connected_congr (subMap_region hm P hz) (hs.simple_map_connected z)
    · intro u v _ _ _ hur
      obtain ⟨y, -, hy⟩ := hur
      exact absurd hy.2 hz

/-- Adjacency survives in a sub-map that keeps both regions. -/
theorem subMap_adjacent {z1 z2 : Point} (h1 : P z1) (h2 : P z2) (h : Adjacent m z1 z2) :
    Adjacent (subMap m P) z1 z2 := by
  have k1 : ∃ w, P w ∧ m w z1 := ⟨z1, h1, (adjacent_cover hm h).1⟩
  have k2 : ∃ w, P w ∧ m w z2 := ⟨z2, h2, (adjacent_cover hm h).2⟩
  obtain ⟨hn, p, hp, hb1, hb2⟩ := h
  refine ⟨fun h' => hn h'.1, p, ?_, closure_congr (subMap_region hm P k1) hb1,
    closure_congr (subMap_region hm P k2) hb2⟩
  obtain ⟨f, hf⟩ := hp
  refine ⟨f, fun z hz => ?_⟩
  obtain ⟨hzz, hcl⟩ := hz
  have kz := hzz.2
  obtain ⟨i, hi, hmi, hcli⟩ := hf z ⟨hzz.1, closure_congr (fun y => (subMap_region hm P kz y).symm) hcl⟩
  have kf : ∃ w, P w ∧ m w (f i) := by
    obtain ⟨w, hw, hwz⟩ := kz
    exact ⟨w, hw, hm.map_trans w z hwz (f i) (hm.map_sym _ _ hmi)⟩
  exact ⟨i, hi, ⟨hmi, kf⟩, closure_congr (subMap_region hm P kf) hcli⟩

end Sub

/-! ### Compactness -/

/-- **From finite maps to all maps.** -/
theorem colorFn_of_finite (hfin : ∀ m, FiniteSimpleMap m → ∃ c, ColorFn m c) (m : PMap)
    (hs : SimpleMap m) : ∃ c, ColorFn m c := by
  have hm := hs.simple_map_plain
  let Γ : SimpleGraph {z // cover m z} :=
    { Adj := fun a b => Adjacent m a.1 b.1
      symm := ⟨fun a b h => adjacent_symm hm h⟩
      loopless := ⟨fun a h => h.1 a.2⟩ }
  obtain ⟨φ⟩ : _root_.Nonempty (Γ →g (⊤ : SimpleGraph (Fin 4))) := by
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro G' hfinG
    let P : Point → Prop := fun z => ∃ v ∈ G'.verts, v.1 = z
    let l : List {z // cover m z} := hfinG.toFinset.toList
    have hl : ∀ v, v ∈ G'.verts ↔ v ∈ l := fun v => by simp [l]
    have hfs : FiniteSimpleMap (subMap m P) := by
      refine ⟨subMap_simple hm P hs, l.length,
        fun i => if h : i < l.length then (l.get ⟨i, h⟩).1 else (0, 0), ?_⟩
      intro z hz
      obtain ⟨w, ⟨v, hv, rfl⟩, hvz⟩ := hz.2
      obtain ⟨⟨i, hi⟩, hget⟩ := List.mem_iff_get.1 ((hl v).1 hv)
      refine ⟨i, hi, ?_⟩
      simp only [dite_eq_left hi, hget]
      exact ⟨hvz, v.1, ⟨v, hv, rfl⟩, v.2⟩
    let c' := (hfin _ hfs).choose
    have hc' : ColorFn (subMap m P) c' := (hfin _ hfs).choose_spec
    exact
      { toFun := fun v => c' v.1.1
        map_rel' := by
          intro a b hab
          have hadj : Adjacent m a.1.1 b.1.1 := G'.adj_sub hab
          exact hc'.2 _ _ (subMap_adjacent hm P ⟨a.1, a.2, rfl⟩ ⟨b.1, b.2, rfl⟩ hadj) }
  let rep : Point → Point := fun z => Classical.epsilon (m z)
  have hrep : ∀ z, cover m z → m z (rep z) := fun z hz => Classical.epsilon_spec (p := m z) ⟨z, hz⟩
  refine ⟨fun z => if h : cover m z then φ ⟨rep z, cover_right hm (hrep z h)⟩ else 0, ?_, ?_⟩
  · intro z z' h
    have hz := cover_left hm h
    have hz' := cover_right hm h
    simp only [dite_eq_left hz, dite_eq_left hz']
    have : rep z = rep z' := by simp only [rep, region_eq hm h]
    congr 2
  · intro z z' h
    obtain ⟨hz, hz'⟩ := adjacent_cover hm h
    simp only [dite_eq_left hz, dite_eq_left hz']
    have hadj : Adjacent m (rep z) (rep z') := adjacent_congr hm (hrep z hz) (hrep z' hz') h
    exact φ.map_rel (show Γ.Adj ⟨rep z, _⟩ ⟨rep z', _⟩ from hadj)

end RP
