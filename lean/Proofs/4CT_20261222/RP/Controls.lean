module

public import RP.Statement
public import RP.Compact
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

@[expose] public section

/-!
# Negative controls for the real-plane statement

`RP.FourColorTheorem` must not be vacuous: there are simple maps with adjacent regions, so the
same statement with one color is false. We also link Gonthier's rectangle topology to
Mathlib's: his `Open` sets are open, and Mathlib-preconnected sets are `Connected` in his sense.
-/

namespace RP

open Set

/-- Gonthier-open sets are open in the product topology. -/
theorem isOpen_of_open {r : Region} (h : Open r) : IsOpen {z | r z} := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨u, hu, hsub⟩ := h z hz
  refine ⟨Ioo u.hspan.lo u.hspan.hi ×ˢ Ioo u.vspan.lo u.vspan.hi, fun y hy => hsub y ?_,
    isOpen_Ioo.prod isOpen_Ioo, ?_⟩
  · exact ⟨⟨hy.1.1, hy.1.2⟩, ⟨hy.2.1, hy.2.2⟩⟩
  · exact ⟨⟨hu.1.1, hu.1.2⟩, ⟨hu.2.1, hu.2.2⟩⟩

/-- Mathlib-preconnected sets are connected in Gonthier's sense. -/
theorem connected_of_isPreconnected {r : Region} (h : IsPreconnected {z | r z}) : Connected r := by
  intro u v hu hv hsub ⟨x, hx⟩ ⟨y, hy⟩
  rw [isPreconnected_iff_subset_of_disjoint] at h
  by_contra hne
  have hdis : {z | r z} ∩ ({z | u z} ∩ {z | v z}) = ∅ := by
    ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    exact fun ⟨_, a, b⟩ => hne ⟨z, a, b⟩
  rcases h _ _ (isOpen_of_open hu) (isOpen_of_open hv) (fun z hz => hsub z hz) hdis with h1 | h1
  · exact hne ⟨y, h1 hy.2, hy.1⟩
  · exact hne ⟨x, hx.1, h1 hx.2⟩

/-- Open half planes are Gonthier-open. -/
theorem open_right : Open (fun z : Point => 0 < z.1) := by
  intro z hz
  refine ⟨⟨⟨0, z.1 + 1⟩, ⟨z.2 - 1, z.2 + 1⟩⟩, ⟨⟨hz, by linarith⟩, by linarith, by linarith⟩,
    fun y hy => hy.1.1⟩

theorem open_left : Open (fun z : Point => z.1 < 0) := by
  intro z hz
  refine ⟨⟨⟨z.1 - 1, 0⟩, ⟨z.2 - 1, z.2 + 1⟩⟩, ⟨⟨by linarith, hz⟩, by linarith, by linarith⟩,
    fun y hy => hy.1.2⟩

/-- The two-half-planes map: `x > 0` and `x < 0`. -/
def halves : PMap := fun z1 z2 => (0 < z1.1 ∧ 0 < z2.1) ∨ (z1.1 < 0 ∧ z2.1 < 0)

theorem halves_plain : PlainMap halves where
  map_sym := fun _ _ h => h.elim (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => Or.inr ⟨h.2, h.1⟩)
  map_trans := fun z1 z2 h z h' => by
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl ⟨h.1, h'.2⟩
    · exact absurd h'.1 (by linarith [h.2])
    · exact absurd h'.1 (by linarith [h.2])
    · exact Or.inr ⟨h.1, h'.2⟩

theorem halves_simple : SimpleMap halves where
  simple_map_plain := halves_plain
  simple_map_open := by
    intro z y hy
    rcases hy with h | h
    · obtain ⟨u, hu, hs⟩ := open_right y h.2
      exact ⟨u, hu, fun w hw => Or.inl ⟨h.1, hs w hw⟩⟩
    · obtain ⟨u, hu, hs⟩ := open_left y h.2
      exact ⟨u, hu, fun w hw => Or.inr ⟨h.1, hs w hw⟩⟩
  simple_map_connected := by
    intro z
    apply connected_of_isPreconnected
    rcases lt_trichotomy z.1 0 with h | h | h
    · have : {y : Point | halves z y} = {y | y.1 < 0} := by
        ext y; simp only [halves, mem_setOf_eq]
        constructor
        · rintro (⟨a, _⟩ | ⟨_, b⟩)
          · linarith
          · exact b
        · exact fun hy => Or.inr ⟨h, hy⟩
      rw [this]
      exact (convex_halfSpace_lt (f := Prod.fst) (LinearMap.fst ℝ ℝ ℝ).isLinear (0:ℝ)).isPreconnected
    · have : {y : Point | halves z y} = ∅ := by
        ext y; simp only [halves, mem_setOf_eq, mem_empty_iff_false, iff_false, h, lt_irrefl]
        tauto
      rw [this]; exact isPreconnected_empty
    · have : {y : Point | halves z y} = {y | 0 < y.1} := by
        ext y; simp only [halves, mem_setOf_eq]
        constructor
        · rintro (⟨_, b⟩ | ⟨a, _⟩)
          · exact b
          · linarith
        · exact fun hy => Or.inl ⟨h, hy⟩
      rw [this]
      exact (convex_halfSpace_gt (f := Prod.fst) (LinearMap.fst ℝ ℝ ℝ).isLinear (0:ℝ)).isPreconnected

/-- The origin is in the closure of both half planes. -/
theorem origin_closure (s : ℝ) (hs : s = 1 ∨ s = -1) :
    closure (halves (s, 0)) (0, 0) := by
  intro u hu h0
  obtain ⟨r, hr, hsub⟩ := hu _ h0
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hr
  set t := min (r.hspan.hi / 2) (-r.hspan.lo / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  rcases hs with rfl | rfl
  · refine ⟨(t, 0), Or.inl ⟨one_pos, ht⟩, hsub _ ⟨⟨by linarith, ?_⟩, b1, b2⟩⟩
    have := min_le_left (r.hspan.hi / 2) (-r.hspan.lo / 2); linarith
  · refine ⟨(-t, 0), Or.inr ⟨by norm_num, by linarith⟩, hsub _ ⟨⟨?_, by linarith⟩, b1, b2⟩⟩
    have := min_le_right (r.hspan.hi / 2) (-r.hspan.lo / 2); linarith

theorem halves_adjacent : Adjacent halves (1, 0) (-1, 0) := by
  refine ⟨?_, (0, 0), ?_, origin_closure 1 (Or.inl rfl), origin_closure (-1) (Or.inr rfl)⟩
  · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> norm_num at h
  · refine ⟨fun i => if i = 0 then (1, 0) else (-1, 0), fun z hz => ?_⟩
    rcases hz.1 with h | h
    · exact ⟨0, by norm_num, Or.inl ⟨by norm_num, h.2⟩, origin_closure 1 (Or.inl rfl)⟩
    · exact ⟨1, by norm_num, Or.inr ⟨by norm_num, h.2⟩, origin_closure (-1) (Or.inr rfl)⟩

/-- **Negative control.** The real-plane statement with one color in place of four is false,
so `ColorableWith` and `SimpleMap` are not vacuous. -/
theorem not_oneColor : ¬ ∀ m : PMap, SimpleMap m → ColorableWith 1 m := by
  intro h
  obtain ⟨k, hk, f, hf⟩ := h halves halves_simple
  have c1 : k (1, 0) (1, 0) := hk.coloring_consistent _ _ (Or.inl ⟨one_pos, one_pos⟩)
  have c2 : k (-1, 0) (-1, 0) :=
    hk.coloring_consistent _ _ (Or.inr ⟨by norm_num, by norm_num⟩)
  obtain ⟨i, hi, h1⟩ := hf _ c1
  obtain ⟨j, hj, h2⟩ := hf _ c2
  have hij : i = j := by omega
  subst hij
  have := hk.coloring_plain.map_trans _ _ (hk.coloring_plain.map_sym _ _ h1) _ h2
  exact hk.coloring_adjacent _ _ halves_adjacent this

/-! ## Four mutually adjacent regions: three colors are not enough -/

/-- Mathlib-open sets are Gonthier-open. -/
theorem open_of_isOpen {r : Region} (h : IsOpen {z | r z}) : Open r := by
  intro z hz
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h z hz
  refine ⟨⟨⟨z.1 - ε, z.1 + ε⟩, ⟨z.2 - ε, z.2 + ε⟩⟩,
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, fun y hy => hb ?_⟩
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hy
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A point is in the closure of `r` when `r` contains the points `p + t • d`, `0 < t < 1/2`,
for a direction `d` of sup norm at most one. -/
theorem closure_of_dir {r : Region} (p d : Point) (hd1 : |d.1| ≤ 1) (hd2 : |d.2| ≤ 1)
    (h : ∀ t : ℝ, 0 < t → t < 1 / 2 → r (p.1 + t * d.1, p.2 + t * d.2)) : closure r p := by
  intro u hu hp
  obtain ⟨w, ⟨⟨a1, a2⟩, b1, b2⟩, hsub⟩ := hu p hp
  obtain ⟨G, hG0, g1, g2, g3, g4, g5⟩ : ∃ G : ℝ, 0 < G ∧ G ≤ 1 / 4 ∧ G ≤ p.1 - w.hspan.lo ∧
      G ≤ w.hspan.hi - p.1 ∧ G ≤ p.2 - w.vspan.lo ∧ G ≤ w.vspan.hi - p.2 :=
    ⟨min (min (1 / 4) (min (p.1 - w.hspan.lo) (w.hspan.hi - p.1)))
      (min (p.2 - w.vspan.lo) (w.vspan.hi - p.2)),
      lt_min (lt_min (by norm_num) (lt_min (by linarith) (by linarith)))
        (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have ht : 0 < G / 2 := half_pos hG0
  have e1 : |G / 2 * d.1| < G := by
    rw [abs_mul, abs_of_pos ht]; nlinarith [abs_nonneg d.1]
  have e2 : |G / 2 * d.2| < G := by
    rw [abs_mul, abs_of_pos ht]; nlinarith [abs_nonneg d.2]
  rw [abs_lt] at e1 e2
  refine ⟨_, h (G / 2) ht (by linarith), hsub _ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩

/-- A point is outside the closure of `r` when a rectangle around it misses `r`. -/
theorem not_closure_of_rect {r : Region} {p : Point} (u : Rectangle) (hp : inRectangle u p)
    (h : ∀ y, inRectangle u y → ¬ r y) : ¬ closure r p := by
  intro hc
  obtain ⟨y, hy, hy'⟩ := hc _ (open_rect u) hp
  exact h y hy' hy

/-- The four regions. -/
def quad : Fin 4 → Region
  | 0 => fun z => z.2 < 0 ∧ z.1 < 2
  | 1 => fun z => 0 < z.2 ∧ z.2 < 1 ∧ z.1 < 0
  | 2 => fun z => 0 < z.2 ∧ z.2 < 1 ∧ 0 < z.1 ∧ z.1 < 2
  | 3 => fun z => 1 < z.2 ∨ 2 < z.1

theorem quad_disj {i j : Fin 4} {z : Point} (hi : quad i z) (hj : quad j z) : i = j := by
  fin_cases i <;> fin_cases j <;> simp only [quad] at hi hj <;> first | rfl |
    (exfalso; cases hi <;> cases hj <;> (try simp_all) <;> linarith)

/-- The map whose regions are the four `quad` regions. -/
def quadMap : PMap := fun z1 z2 => ∃ i, quad i z1 ∧ quad i z2

theorem quadMap_plain : PlainMap quadMap where
  map_sym := fun _ _ ⟨i, a, b⟩ => ⟨i, b, a⟩
  map_trans := fun _ _ ⟨i, a, b⟩ z ⟨j, c, d⟩ => ⟨i, a, quad_disj b c ▸ d⟩

theorem quadMap_eq {i : Fin 4} {z : Point} (h : quad i z) (y : Point) : quadMap z y ↔ quad i y :=
  ⟨fun ⟨j, a, b⟩ => quad_disj a h ▸ b, fun hy => ⟨i, h, hy⟩⟩

theorem quadMap_empty {z : Point} (h : ¬ ∃ i, quad i z) (y : Point) : quadMap z y ↔ False :=
  ⟨fun ⟨i, a, _⟩ => h ⟨i, a⟩, False.elim⟩

theorem quad_isOpen (i : Fin 4) : IsOpen {z | quad i z} := by
  fin_cases i <;> simp only [quad, setOf_and, setOf_or]
  · exact (isOpen_lt continuous_snd continuous_const).inter (isOpen_lt continuous_fst continuous_const)
  · exact (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter (isOpen_lt continuous_fst continuous_const))
  · exact (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)))
  · exact (isOpen_lt continuous_const continuous_snd).union (isOpen_lt continuous_const continuous_fst)

theorem quad_conn (i : Fin 4) : IsPreconnected {z | quad i z} := by
  have L1 := (LinearMap.fst ℝ ℝ ℝ).isLinear
  have L2 := (LinearMap.snd ℝ ℝ ℝ).isLinear
  fin_cases i <;> simp only [quad, setOf_and, setOf_or]
  · exact ((convex_halfSpace_lt L2 (0:ℝ)).inter (convex_halfSpace_lt L1 (2:ℝ))).isPreconnected
  · exact ((convex_halfSpace_gt L2 (0:ℝ)).inter ((convex_halfSpace_lt L2 (1:ℝ)).inter
      (convex_halfSpace_lt L1 (0:ℝ)))).isPreconnected
  · exact ((convex_halfSpace_gt L2 (0:ℝ)).inter ((convex_halfSpace_lt L2 (1:ℝ)).inter
      ((convex_halfSpace_gt L1 (0:ℝ)).inter (convex_halfSpace_lt L1 (2:ℝ))))).isPreconnected
  · exact IsPreconnected.union ((3:ℝ), (3:ℝ)) (by show (1:ℝ) < 3; norm_num)
      (by show (2:ℝ) < 3; norm_num) (convex_halfSpace_gt L2 (1:ℝ)).isPreconnected
      (convex_halfSpace_gt L1 (2:ℝ)).isPreconnected

theorem quadMap_simple : SimpleMap quadMap where
  simple_map_plain := quadMap_plain
  simple_map_open := by
    intro z
    by_cases h : ∃ i, quad i z
    · obtain ⟨i, hi⟩ := h
      exact open_congr (fun y => (quadMap_eq hi y).symm) (open_of_isOpen (quad_isOpen i))
    · exact fun y hy => ((quadMap_empty h y).1 hy).elim
  simple_map_connected := by
    intro z
    by_cases h : ∃ i, quad i z
    · obtain ⟨i, hi⟩ := h
      exact connected_congr (fun y => (quadMap_eq hi y).symm)
        (connected_of_isPreconnected (quad_conn i))
    · intro u v _ _ _ ⟨y, _, hy⟩
      exact ((quadMap_empty h y).1 hy).elim

/-- A point of each region. -/
noncomputable def qc : Fin 4 → Point := ![(0, -1), (-1, 1 / 2), (1, 1 / 2), (0, 2)]

theorem qc_mem (i : Fin 4) : quad i (qc i) := by
  fin_cases i <;> simp [quad, qc] <;> norm_num

/-- Adjacency of two of the regions from a border point `p`, a rectangle around `p` that only
the two regions meet, and directions from `p` into each of them. -/
theorem quad_adj {i j : Fin 4} (hij : i ≠ j) (p : Point) (u : Rectangle) (hp : inRectangle u p)
    (hu : ∀ k, k ≠ i → k ≠ j → ∀ y, inRectangle u y → ¬ quad k y)
    (ci : closure (quad i) p) (cj : closure (quad j) p) : Adjacent quadMap (qc i) (qc j) := by
  have ei : quadMap (qc i) = quad i := funext fun y => propext (quadMap_eq (qc_mem i) y)
  have ej : quadMap (qc j) = quad j := funext fun y => propext (quadMap_eq (qc_mem j) y)
  refine ⟨fun h => hij (quad_disj ((quadMap_eq (qc_mem i) _).1 h) (qc_mem j)), p, ?_,
    by rw [ei]; exact ci, by rw [ej]; exact cj⟩
  refine ⟨fun a => if a = 0 then qc i else qc j, fun z ⟨⟨k, hk, _⟩, hcl⟩ => ?_⟩
  have ek : quadMap z = quad k := funext fun y => propext (quadMap_eq hk y)
  rw [ek] at hcl
  by_cases hki : k = i
  · subst hki
    exact ⟨0, by norm_num, (quadMap_eq (qc_mem k) z).2 hk, by simp only [ite_eq_left]; rw [ei]; exact ci⟩
  by_cases hkj : k = j
  · subst hkj
    exact ⟨1, by norm_num, (quadMap_eq (qc_mem k) z).2 hk, by simp only [one_ne_zero, if_false]; rw [ej]; exact cj⟩
  exact (not_closure_of_rect u hp (hu k hki hkj) hcl).elim

theorem quad_all_adj : ∀ i j : Fin 4, i ≠ j → Adjacent quadMap (qc i) (qc j) := by
  have key : ∀ i j : Fin 4, i < j → Adjacent quadMap (qc i) (qc j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    -- 0-1 at (-1, 0)
    · refine quad_adj (by decide) (-1, 0) ⟨⟨-3/2, -1/2⟩, ⟨-1/2, 1/2⟩⟩ ⟨⟨by norm_num, by norm_num⟩,
        by norm_num, by norm_num⟩ ?_ (closure_of_dir _ (0, -1) (by simp) (by simp) ?_)
        (closure_of_dir _ (0, 1) (by simp) (by simp) ?_)
      · intro k h0 h1 y ⟨⟨a, b⟩, c, d⟩; fin_cases k <;> simp_all [quad] <;> (try intros) <;> (try refine ⟨?_, ?_⟩) <;> linarith
      · intro t h1 h2; simp only [quad]; constructor <;> linarith
      · intro t h1 h2; simp only [quad]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    -- 0-2 at (1, 0)
    · refine quad_adj (by decide) (1, 0) ⟨⟨1/2, 3/2⟩, ⟨-1/2, 1/2⟩⟩ ⟨⟨by norm_num, by norm_num⟩,
        by norm_num, by norm_num⟩ ?_ (closure_of_dir _ (0, -1) (by simp) (by simp) ?_)
        (closure_of_dir _ (0, 1) (by simp) (by simp) ?_)
      · intro k h0 h1 y ⟨⟨a, b⟩, c, d⟩; fin_cases k <;> simp_all [quad] <;> (try intros) <;> (try refine ⟨?_, ?_⟩) <;> linarith
      · intro t h1 h2; simp only [quad]; constructor <;> linarith
      · intro t h1 h2; simp only [quad]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    -- 0-3 at (2, -1)
    · refine quad_adj (by decide) (2, -1) ⟨⟨3/2, 5/2⟩, ⟨-3/2, -1/2⟩⟩ ⟨⟨by norm_num, by norm_num⟩,
        by norm_num, by norm_num⟩ ?_ (closure_of_dir _ (-1, 0) (by simp) (by simp) ?_)
        (closure_of_dir _ (1, 0) (by simp) (by simp) ?_)
      · intro k h0 h1 y ⟨⟨a, b⟩, c, d⟩; fin_cases k <;> simp_all [quad] <;> (try intros) <;> (try refine ⟨?_, ?_⟩) <;> linarith
      · intro t h1 h2; simp only [quad]; constructor <;> linarith
      · intro t h1 h2; simp only [quad]; right; linarith
    -- 1-2 at (0, 1/2)
    · refine quad_adj (by decide) (0, 1/2) ⟨⟨-1/2, 1/2⟩, ⟨1/4, 3/4⟩⟩ ⟨⟨by norm_num, by norm_num⟩,
        by norm_num, by norm_num⟩ ?_ (closure_of_dir _ (-1, 0) (by simp) (by simp) ?_)
        (closure_of_dir _ (1, 0) (by simp) (by simp) ?_)
      · intro k h0 h1 y ⟨⟨a, b⟩, c, d⟩; fin_cases k <;> simp_all [quad] <;> (try intros) <;> (try refine ⟨?_, ?_⟩) <;> linarith
      · intro t h1 h2; simp only [quad]; refine ⟨?_, ?_, ?_⟩ <;> linarith
      · intro t h1 h2; simp only [quad]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    -- 1-3 at (-1, 1)
    · refine quad_adj (by decide) (-1, 1) ⟨⟨-3/2, -1/2⟩, ⟨1/2, 3/2⟩⟩ ⟨⟨by norm_num, by norm_num⟩,
        by norm_num, by norm_num⟩ ?_ (closure_of_dir _ (0, -1) (by simp) (by simp) ?_)
        (closure_of_dir _ (0, 1) (by simp) (by simp) ?_)
      · intro k h0 h1 y ⟨⟨a, b⟩, c, d⟩; fin_cases k <;> simp_all [quad] <;> (try intros) <;> (try refine ⟨?_, ?_⟩) <;> linarith
      · intro t h1 h2; simp only [quad]; refine ⟨?_, ?_, ?_⟩ <;> linarith
      · intro t h1 h2; simp only [quad]; left; linarith
    -- 2-3 at (1, 1)
    · refine quad_adj (by decide) (1, 1) ⟨⟨1/2, 3/2⟩, ⟨1/2, 3/2⟩⟩ ⟨⟨by norm_num, by norm_num⟩,
        by norm_num, by norm_num⟩ ?_ (closure_of_dir _ (0, -1) (by simp) (by simp) ?_)
        (closure_of_dir _ (0, 1) (by simp) (by simp) ?_)
      · intro k h0 h1 y ⟨⟨a, b⟩, c, d⟩; fin_cases k <;> simp_all [quad] <;> (try intros) <;> (try refine ⟨?_, ?_⟩) <;> linarith
      · intro t h1 h2; simp only [quad]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · intro t h1 h2; simp only [quad]; left; linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · have := key j i h
    refine ⟨fun hm => this.1 (quadMap_plain.map_sym _ _ hm), ?_⟩
    obtain ⟨p, hp, h1, h2⟩ := this.2
    exact ⟨p, hp, h2, h1⟩

/-- **Negative control.** The real-plane statement with three colors in place of four is
false: `quadMap` has four mutually adjacent regions. -/
theorem not_threeColor : ¬ ∀ m : PMap, SimpleMap m → ColorableWith 3 m := by
  intro h
  obtain ⟨k, hk, f, hf⟩ := h quadMap quadMap_simple
  have cov : ∀ i, k (qc i) (qc i) := fun i =>
    hk.coloring_consistent _ _ ⟨i, qc_mem i, qc_mem i⟩
  choose g hg hgk using fun i => hf _ (cov i)
  have : ∃ i j : Fin 4, i ≠ j ∧ g i = g j := by
    by_contra hc
    push Not at hc
    have inj : Function.Injective (fun i : Fin 4 => (⟨g i, hg i⟩ : Fin 3)) := fun i j e => by
      by_contra hne; exact hc i j hne (Fin.mk.inj_iff.1 e)
    simpa using Fintype.card_le_of_injective _ inj
  obtain ⟨i, j, hij, e⟩ := this
  have hkij := hk.coloring_plain.map_trans _ _ (hk.coloring_plain.map_sym _ _ (hgk i)) _
    (e ▸ hgk j)
  exact hk.coloring_adjacent _ _ (quad_all_adj i j hij) hkij

end RP
