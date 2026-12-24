module

public import RP.Pixels

@[expose] public section

/-!
# Regions of a finite map, adjacency points and the boxes around them

For a simple map `m` whose regions are listed (with repetitions) by `f : ℕ → Point`, `i < n`:

* `idx z`: the least index of the region of `z`; `Canon a`: `a` is the least index of its
  region. Different canonical indices are different regions.
* `PairOK a b`: canonical `a < b` with adjacent regions; `pt a b` a non-corner border point.
* `pt_avoid`: no other region has `pt a b` in its closure (three closures cannot meet at a
  non-corner point); `pt_ne`: different pairs have different points.
* `sqr p N`: the open square of half-side `1/(N+1)` round `p`; small squares round `pt a b`
  miss every other region, and squares round different points are disjoint.
(Gonthier's `discretize.v` has the same first
steps: enumerate regions and adjacencies, pick border points, isolate them in boxes.)
-/

namespace RP

open Classical

section Setup

variable {m : PMap} {n : ℕ} {f : ℕ → Point}

/-- The least index of the region of `z`. -/
noncomputable def idx (m : PMap) (n : ℕ) (f : ℕ → Point) (z : Point) : ℕ :=
  if h : ∃ i, i < n ∧ m (f i) z then Nat.find h else 0

theorem idx_spec (hf : ∀ z, cover m z → ∃ i < n, m (f i) z) {z : Point} (hz : cover m z) :
    idx m n f z < n ∧ m (f (idx m n f z)) z := by
  have h : ∃ i, i < n ∧ m (f i) z := hf z hz
  simp only [idx, dite_eq_left h]
  exact Nat.find_spec h

theorem idx_congr (hm : PlainMap m) {z z' : Point} (h : m z z') : idx m n f z = idx m n f z' := by
  have e : ∀ i, m (f i) z ↔ m (f i) z' := fun i =>
    ⟨fun hi => hm.map_trans _ _ hi z' h, fun hi => hm.map_trans _ _ hi z (hm.map_sym _ _ h)⟩
  simp only [idx]
  have e2 : (∃ i, i < n ∧ m (f i) z) ↔ (∃ i, i < n ∧ m (f i) z') :=
    ⟨fun ⟨i, h1, h2⟩ => ⟨i, h1, (e i).1 h2⟩, fun ⟨i, h1, h2⟩ => ⟨i, h1, (e i).2 h2⟩⟩
  by_cases hz : ∃ i, i < n ∧ m (f i) z
  · have hz' := e2.1 hz
    rw [dite_eq_left hz, dite_eq_left hz']
    congr 1
    funext i
    exact propext (and_congr_right fun _ => e i)
  · rw [dite_eq_right hz, dite_eq_right (fun h => hz (e2.2 h))]

/-- `a` is the least index of its (nonempty) region. -/
def Canon (m : PMap) (n : ℕ) (f : ℕ → Point) (a : ℕ) : Prop :=
  cover m (f a) ∧ idx m n f (f a) = a

theorem canon_idx (hm : PlainMap m) (hf : ∀ z, cover m z → ∃ i < n, m (f i) z) {z : Point}
    (hz : cover m z) : Canon m n f (idx m n f z) := by
  obtain ⟨-, h⟩ := idx_spec hf hz
  exact ⟨cover_left hm (hm.map_sym _ _ h) |> fun _ => cover_left hm h, by
    rw [idx_congr hm h]⟩

theorem canon_lt (hf : ∀ z, cover m z → ∃ i < n, m (f i) z) {a : ℕ} (ha : Canon m n f a) : a < n := by
  have := (idx_spec hf ha.1).1; rwa [ha.2] at this

/-- Different canonical indices are different regions. -/
theorem canon_ne (hm : PlainMap m) {a b : ℕ} (ha : Canon m n f a) (hb : Canon m n f b)
    (h : m (f a) (f b)) : a = b := by
  rw [← ha.2, ← hb.2]; exact idx_congr hm h

/-- Adjacent canonical pairs, smaller index first. -/
def PairOK (m : PMap) (n : ℕ) (f : ℕ → Point) (a b : ℕ) : Prop :=
  Canon m n f a ∧ Canon m n f b ∧ a < b ∧ Adjacent m (f a) (f b)

/-- A non-corner border point of an adjacent pair. -/
noncomputable def pt (m : PMap) (n : ℕ) (f : ℕ → Point) (a b : ℕ) : Point :=
  if h : PairOK m n f a b then h.2.2.2.2.choose else (0, 0)

theorem pt_spec {a b : ℕ} (h : PairOK m n f a b) :
    notCorner m (pt m n f a b) ∧ closure (m (f a)) (pt m n f a b) ∧
      closure (m (f b)) (pt m n f a b) := by
  simp only [pt, dite_eq_left h]
  exact h.2.2.2.2.choose_spec

/-- Three different regions cannot have a non-corner point in all their closures. -/
theorem three_closures (hm : PlainMap m) {p z1 z2 z3 : Point} (hp : notCorner m p)
    (h1 : cover m z1) (h2 : cover m z2) (h3 : cover m z3)
    (c1 : closure (m z1) p) (c2 : closure (m z2) p) (c3 : closure (m z3) p)
    (n12 : ¬ m z1 z2) (n13 : ¬ m z1 z3) (n23 : ¬ m z2 z3) : False := by
  obtain ⟨g, hg⟩ := hp
  obtain ⟨i1, hi1, g1, -⟩ := hg z1 ⟨h1, c1⟩
  obtain ⟨i2, hi2, g2, -⟩ := hg z2 ⟨h2, c2⟩
  obtain ⟨i3, hi3, g3, -⟩ := hg z3 ⟨h3, c3⟩
  have same : ∀ {i j : ℕ} {u v : Point}, i = j → m (g i) u → m (g j) v → m u v := by
    intro i j u v hij hu hv
    subst hij
    exact hm.map_trans u (g i) (hm.map_sym _ _ hu) v hv
  by_cases e12 : i1 = i2
  · exact n12 (same e12 g1 g2)
  by_cases e13 : i1 = i3
  · exact n13 (same e13 g1 g3)
  have e23 : i2 = i3 := by omega
  exact n23 (same e23 g2 g3)

theorem pt_avoid (hm : PlainMap m) {a b k : ℕ} (h : PairOK m n f a b) (hk : Canon m n f k)
    (hka : k ≠ a) (hkb : k ≠ b) : ¬ closure (m (f k)) (pt m n f a b) := by
  intro hc
  obtain ⟨hp, ca, cb⟩ := pt_spec h
  obtain ⟨ha, hb, hab, hadj⟩ := h
  exact three_closures hm hp ha.1 hb.1 hk.1 ca cb hc hadj.1
    (fun e => hka (canon_ne hm ha hk e).symm) (fun e => hkb (canon_ne hm hb hk e).symm)

theorem pt_ne (hm : PlainMap m) {a b a' b' : ℕ} (h : PairOK m n f a b) (h' : PairOK m n f a' b')
    (hne : ¬ (a = a' ∧ b = b')) : pt m n f a b ≠ pt m n f a' b' := by
  intro e
  obtain ⟨hp, ca, cb⟩ := pt_spec h
  obtain ⟨-, ca', cb'⟩ := pt_spec h'
  rw [← e] at ca' cb'
  obtain ⟨ha, hb, hab, hadj⟩ := h
  obtain ⟨ha', hb', hab', hadj'⟩ := h'
  have ne : ∀ {i j : ℕ}, Canon m n f i → Canon m n f j → i ≠ j → ¬ m (f i) (f j) :=
    fun hi hj hij e => hij (canon_ne hm hi hj e)
  -- one of a', b' is neither a nor b
  by_cases h1 : a' = a ∨ a' = b
  · by_cases h2 : b' = a ∨ b' = b
    · apply hne; omega
    · exact three_closures hm hp ha.1 hb.1 hb'.1 ca cb cb' hadj.1
        (ne ha hb' (by omega)) (ne hb hb' (by omega))
  · exact three_closures hm hp ha.1 hb.1 ha'.1 ca cb ca' hadj.1
      (ne ha ha' (by omega)) (ne hb ha' (by omega))

end Setup

/-! ### Small squares -/

/-- The open square of half-side `1/(N+1)` round `p`. -/
noncomputable def sqr (p : Point) (N : ℕ) : Rectangle :=
  ⟨⟨p.1 - 1 / (N + 1), p.1 + 1 / (N + 1)⟩, ⟨p.2 - 1 / (N + 1), p.2 + 1 / (N + 1)⟩⟩

theorem mem_sqr (p : Point) (N : ℕ) : inRectangle (sqr p N) p := by
  have : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  simp only [inRectangle, inInterval, sqr]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Every rectangle round `p` contains all small enough squares round `p`. -/
theorem sqr_sub {p : Point} {u : Rectangle} (hu : inRectangle u p) :
    ∃ N0, ∀ N ≥ N0, Subregion (inRectangle (sqr p N)) (inRectangle u) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hu
  set ε := min (min (p.1 - u.hspan.lo) (u.hspan.hi - p.1)) (min (p.2 - u.vspan.lo) (u.vspan.hi - p.2))
  have hε : 0 < ε := by simp only [ε, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
  refine ⟨N0, fun N hN y hy => ?_⟩
  have hNr : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : 1 / ((N : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).1 hN0
    nlinarith
  have e1 : ε ≤ p.1 - u.hspan.lo := le_trans (min_le_left _ _) (min_le_left _ _)
  have e2 : ε ≤ u.hspan.hi - p.1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have e3 : ε ≤ p.2 - u.vspan.lo := le_trans (min_le_right _ _) (min_le_left _ _)
  have e4 : ε ≤ u.vspan.hi - p.2 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
  simp only [sqr] at h1 h2 h3 h4
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Small squares round a point outside the closure of `r` miss `r`. -/
theorem sqr_avoid {r : Region} {p : Point} (h : ¬ closure r p) :
    ∃ N0, ∀ N ≥ N0, ∀ y, inRectangle (sqr p N) y → ¬ r y := by
  simp only [closure, not_forall] at h
  obtain ⟨u, hu, hup, hm⟩ := h
  obtain ⟨v, hv, hvu⟩ := hu p hup
  obtain ⟨N0, hN0⟩ := sqr_sub hv
  exact ⟨N0, fun N hN y hy hr => hm ⟨y, hr, hvu y (hN0 N hN y hy)⟩⟩

/-- Small squares round two different points are disjoint. -/
theorem sqr_disjoint {p q : Point} (h : p ≠ q) :
    ∃ N0, ∀ N ≥ N0, ∀ y, inRectangle (sqr p N) y → ¬ inRectangle (sqr q N) y := by
  have hd : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra hc; push Not at hc; exact h (Prod.ext hc.1 hc.2)
  set d := max |p.1 - q.1| |p.2 - q.2|
  have hdp : 0 < d := by
    rcases hd with h1 | h1
    · exact lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 h1)) (le_max_left _ _)
    · exact lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 h1)) (le_max_right _ _)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / d)
  refine ⟨N0, fun N hN y hy hy' => ?_⟩
  have hNr : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have hsmall : 2 / ((N : ℝ) + 1) < d := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hdp).1 hN0
    nlinarith
  have hs : 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) := by ring
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hy
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hy'
  simp only [sqr] at a1 a2 a3 a4 b1 b2 b3 b4
  have : |p.1 - q.1| < d ∧ |p.2 - q.2| < d := by
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  rcases max_choice |p.1 - q.1| |p.2 - q.2| with e | e <;> simp only [d] at this <;>
    rw [e] at this <;> linarith [this.1, this.2]

end RP
