module

public import Lemmas.Fan4

@[expose] public section

/-!
# The n−4 fan as a graph

A configuration is given here by its faces `V`, the relation `E` of touching faces and the list `ring` of its ring faces in order.

* `two_extension`: a configuration is D-reducible exactly if its 2-extension is, on any graph.
* `fan4_not_dred_graph`: the hub of size `n` with `n - 4` pentagons in a row is not D-reducible, for every `n ≥ 5`. The graph
  `Fan` is written out edge by edge.
-/

namespace Traces

open List Fam

section graph

variable {V W : Type*}

/-- the color sums round the ring of the colorings of the whole configuration -/
def Extends (E : V → V → Prop) (ring : List V) (t : List Color) : Prop :=
  ∃ col : V → Color, (∀ a b, E a b → col a ≠ col b) ∧ t = trace (ring.map col)

/-- every coloring of the ring can be led by Kempe chains to one that extends -/
def DRedGraph (E : V → V → Prop) (ring : List V) : Prop := DRed ring.length (Extends E ring)

/-- a map that keeps touching faces touching pulls colorings back -/
theorem Extends.comap {E : V → V → Prop} {F : W → W → Prop} (f : V → W) (hf : ∀ a b, E a b → F (f a) (f b)) {ring : List V}
    {t : List Color} (h : Extends F (ring.map f) t) : Extends E ring t := by
  obtain ⟨col, hc, rfl⟩ := h
  exact ⟨col ∘ f, fun a b e => hc _ _ (hf a b e), by rw [map_map]⟩

theorem dredGraph_iff {E : V → V → Prop} {F : W → W → Prop} (f : V → W) (g : W → V) (hf : ∀ a b, E a b → F (f a) (f b))
    (hg : ∀ a b, F a b → E (g a) (g b)) {r : List V} {s : List W} (hr : r.map f = s) (hs : s.map g = r) :
    DRedGraph E r ↔ DRedGraph F s := by
  have : Extends E r = Extends F s := funext fun t => propext
    ⟨fun h => Extends.comap g hg (by rwa [hs]), fun h => Extends.comap f hf (by rwa [hr])⟩
  rw [DRedGraph, DRedGraph, this, ← hr, length_map]

theorem trace_rotate (l : List Color) (j : ℕ) : trace (l.rotate j) = (trace l).rotate j := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [trace]
    · simp [trace, steps, rotate_singleton]
    · have h : trace (b :: (l ++ [a])) = steps b (l ++ [a]) ++ [a + b] := by
        rw [trace_cons, append_assoc]
        exact steps_append b a l [b]
      rw [rotate_cons_succ, cons_append, ih, h, trace_cons a, cons_append, steps, rotate_cons_succ]

theorem extends_rotate (E : V → V → Prop) (r : List V) (j : ℕ) : Extends E (r.rotate j) = rotSet j (Extends E r) := by
  funext t
  apply propext
  constructor
  · rintro ⟨col, hc, rfl⟩
    exact ⟨_, ⟨col, hc, rfl⟩, by rw [map_rotate, trace_rotate]⟩
  · rintro ⟨_, ⟨col, hc, rfl⟩, rfl⟩
    exact ⟨col, hc, by rw [map_rotate, trace_rotate]⟩

theorem dredGraph_rotate (E : V → V → Prop) (r : List V) (j : ℕ) : DRedGraph E (r.rotate j) ↔ DRedGraph E r := by
  rw [DRedGraph, DRedGraph, length_rotate, extends_rotate]
  exact ⟨dred_of_rotSet j, dred_rotSet j⟩

/-- the 2-extension at the ring face `v0` between `v1` and `v4`: two new ring faces `x = inr false` and `y = inr true` cover `v0` -/
inductive Ext (E : V → V → Prop) (v1 v0 v4 : V) : V ⊕ Bool → V ⊕ Bool → Prop
  | old {a b} : E a b → Ext E v1 v0 v4 (.inl a) (.inl b)
  | v1x : Ext E v1 v0 v4 (.inl v1) (.inr false)
  | v0x : Ext E v1 v0 v4 (.inl v0) (.inr false)
  | xy : Ext E v1 v0 v4 (.inr false) (.inr true)
  | v0y : Ext E v1 v0 v4 (.inl v0) (.inr true)
  | yv4 : Ext E v1 v0 v4 (.inr true) (.inl v4)

/-- the ring of the 2-extension -/
def extRing (v1 v4 : V) (l : List V) : List (V ⊕ Bool) := .inl v1 :: .inr false :: .inr true :: .inl v4 :: l.map .inl

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem r0_of_colors : ∀ u v w x y : Color, u ≠ v → v ≠ w → u ≠ x → v ≠ x → x ≠ y → v ≠ y → y ≠ w →
    r0 (u + v) (v + w) (u + x) (x + y) (y + w) = true := by decide

theorem colors_of_r0 : ∀ u v w p q r : Color, r0 (u + v) (v + w) p q r = true →
    u ≠ u + p ∧ v ≠ u + p ∧ u + p ≠ u + p + q ∧ v ≠ u + p + q ∧ u + p + q ≠ w ∧
      p = u + (u + p) ∧ q = u + p + (u + p + q) ∧ r = u + p + q + w := by decide

theorem extends_ext {E : V → V → Prop} {v1 v0 v4 : V} (h1 : E v1 v0) (h4 : E v0 v4) (l : List V) :
    Extends (Ext E v1 v0 v4) (extRing v1 v4 l) = ext2 (Extends E (v1 :: v0 :: v4 :: l)) := by
  funext t
  apply propext
  constructor
  · rintro ⟨col, hc, rfl⟩
    refine ⟨_, _, _, _, _, _, rfl, r0_of_colors _ (col (.inl v0)) _ _ _ (hc _ _ (.old h1)) (hc _ _ (.old h4)) (hc _ _ .v1x) (hc _ _ .v0x)
      (hc _ _ .xy) (hc _ _ .v0y) (hc _ _ .yv4), col ∘ .inl, fun a b e => hc _ _ (.old e), ?_⟩
    simp only [map_map, map_cons]
    rfl
  · rintro ⟨a, b, p, q, r, t, rfl, hr, col, hc, e⟩
    have e' : a = col v1 + col v0 ∧ b = col v0 + col v4 ∧ t = steps (col v4) (l.map col ++ [col v1]) := by
      simpa only [map_cons, trace_cons, cons_append, steps, cons.injEq] using e
    obtain ⟨rfl, rfl, rfl⟩ := e'
    obtain ⟨n1, n2, n3, n4, n5, e1, e2, e3⟩ := colors_of_r0 _ _ _ _ _ _ hr
    refine ⟨Sum.elim col fun z => if z then col v1 + p + q else col v1 + p, ?_, ?_⟩
    · rintro _ _ (e | _ | _ | _ | _ | _)
      · exact hc _ _ e
      exacts [n1, n2, n3, n4, n5]
    · simp only [extRing, map_cons, map_map, trace_cons, cons_append, steps, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, ite_true,
        Bool.false_eq_true, ite_false, ← e1, ← e2, ← e3]

/-- **Stromquist's 2-extension theorem** (1975), on any graph: covering a ring face `v0` by two new ring faces does not change whether
the configuration is D-reducible. -/
theorem two_extension {E : V → V → Prop} {v1 v0 v4 : V} (h1 : E v1 v0) (h4 : E v0 v4) (l : List V) :
    DRedGraph E (v1 :: v0 :: v4 :: l) ↔ DRedGraph (Ext E v1 v0 v4) (extRing v1 v4 l) := by
  rw [DRedGraph, DRedGraph, extends_ext h1 h4]
  simpa [extRing] using stromquist_two_extension' (Extends E (v1 :: v0 :: v4 :: l)) (l.length + 1)

end graph

/-! ### The fan -/

/-- the faces: pentagons `v 0, v 1, …`, ring faces `r 0, r 1, …`, the hub, and the two ring faces `c`, `d` that only the hub touches -/
inductive Face
  | v (i : ℕ)
  | r (i : ℕ)
  | hub
  | c
  | d

open Face

/-- pentagons `v 0, …, v m` in a row, with ring `r 0, …, r (m+3), hub` -/
inductive Row (m : ℕ) : Face → Face → Prop
  | next {i} : i < m → Row m (v i) (v (i + 1))
  | hub {i} : i ≤ m → Row m (v i) hub
  | first : Row m (v 0) (r 0)
  | near {i} : i ≤ m → Row m (r (i + 1)) (v i)
  | far {i} : i ≤ m → Row m (v i) (r (i + 2))
  | last : Row m (v m) (r (m + 3))
  | ring {i} : i < m + 3 → Row m (r i) (r (i + 1))
  | ringLast : Row m (r (m + 3)) .hub
  | ringFirst : Row m .hub (r 0)

/-- the hub inside: it touches the pentagons `v 0, …, v m` and the ring faces `r (m+3), c, d, r 0`, so it has `m + 5` neighbors -/
inductive Fan (m : ℕ) : Face → Face → Prop
  | row {a b} : Row m a b → Fan m a b
  | rc : Fan m (r (m + 3)) c
  | hc : Fan m hub c
  | cd : Fan m c d
  | hd : Fan m hub d
  | dr : Fan m d (r 0)

/-- the ring of the row, from `r (m+2)` on -/
def rowRing (m : ℕ) : List Face := r (m + 2) :: r (m + 3) :: hub :: (range (m + 2)).map r

/-- the ring of the fan -/
def fanRing (m : ℕ) : List Face := r (m + 3) :: c :: d :: (range (m + 3)).map r

theorem fanRing_length (m : ℕ) : (fanRing m).length = m + 6 := by simp [fanRing]

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem pent_of_colors : ∀ x0 x1 x2 x3 h y : Color, y ≠ x0 → y ≠ x1 → y ≠ x2 → y ≠ x3 → y ≠ h → x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x3 → x3 ≠ h →
    h ≠ x0 → pentB (trace [x2, x3, h, x0, x1]) = true := by decide +kernel

theorem DRed.mono {m : ℕ} {P Q : List Color → Prop} (h : DRed m P) (hPQ : ∀ t, P t → Q t) : DRed m Q :=
  fun κ hκ => (h κ hκ).mono hPQ

theorem row_zero : ¬ DRedGraph (Row 0) (rowRing 0) := fun h => pent_not_dred <| h.mono <| by
  rintro _ ⟨col, hc, rfl⟩
  exact pent_of_colors _ _ _ _ _ (col (v 0)) (hc _ _ .first) (hc _ _ (.near le_rfl)).symm (hc _ _ (.far le_rfl)) (hc _ _ .last)
    (hc _ _ (.hub le_rfl)) (hc _ _ (.ring (i := 0) (by omega))) (hc _ _ (.ring (i := 1) (by omega))) (hc _ _ (.ring (i := 2) (by omega))) (hc _ _ .ringLast)
    (hc _ _ .ringFirst)

/-- the names in the row of `m + 2` pentagons, as names in the 2-extension of the row of `m + 1` -/
def up (m : ℕ) : Face → Face ⊕ Bool
  | v i => if i = m + 1 then .inl (r (m + 3)) else .inl (v i)
  | r i => if i = m + 3 then .inr false else if i = m + 4 then .inr true else .inl (r i)
  | x => .inl x

def down (m : ℕ) : Face ⊕ Bool → Face
  | .inl (r i) => if i = m + 3 then v (m + 1) else r i
  | .inl x => x
  | .inr false => r (m + 3)
  | .inr true => r (m + 4)

theorem row_succ (m : ℕ) : DRedGraph (Row (m + 1)) (rowRing (m + 1)) ↔ DRedGraph (Row m) (rowRing m) := by
  rw [show rowRing m = r (m + 2) :: r (m + 3) :: hub :: (range (m + 2)).map r from rfl,
    two_extension (E := Row m) (.ring (by omega)) .ringLast, ← dredGraph_rotate _ (rowRing (m + 1)) (m + 5)]
  have hr : (rowRing (m + 1)).rotate (m + 5) = r (m + 2) :: r (m + 3) :: r (m + 4) :: hub :: (range (m + 2)).map r := by
    rw [rowRing, range_succ, map_append]
    have := rotate_append_length_eq (r (m + 3) :: r (m + 4) :: hub :: (range (m + 2)).map r) [r (m + 2)]
    simpa using this
  rw [hr]
  refine dredGraph_iff (up m) (down m) ?_ ?_ ?_ ?_
  · have hv : ∀ i ≤ m, up m (v i) = .inl (v i) := fun i hi => ite_eq_right (by omega)
    have hv' : up m (v (m + 1)) = .inl (r (m + 3)) := ite_eq_left rfl
    have hr : ∀ i ≤ m + 2, up m (r i) = .inl (r i) := fun i hi => by simp [up, show i ≠ m + 3 by omega, show i ≠ m + 4 by omega]
    have hx : up m (r (m + 3)) = .inr false := ite_eq_left rfl
    have hy : up m (r (m + 4)) = .inr true := by simp [up]
    rintro _ _ (h | h | _ | h | h | _ | h | _ | _)
    · rename_i i
      obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.mp h
      · rw [hv _ h.le, hv _ h]; exact .old (.next h)
      · rw [hv _ le_rfl, hv']; exact .old .last
    · obtain h | rfl := Nat.le_succ_iff.mp h
      · rw [hv _ h]; exact .old (.hub h)
      · rw [hv']; exact .old .ringLast
    · rw [hv _ (by omega), hr _ (by omega)]; exact .old .first
    · obtain h | rfl := Nat.le_succ_iff.mp h
      · rw [hr _ (by omega), hv _ h]; exact .old (.near h)
      · rw [hr _ le_rfl, hv']; exact .old (.ring (by omega))
    · obtain h | rfl := Nat.le_succ_iff.mp h
      · rw [hv _ h, hr _ (by omega)]; exact .old (.far h)
      · rw [hv', hx]; exact .v0x
    · rw [hv', hy]; exact .v0y
    · rename_i i
      obtain h | rfl | rfl : i < m + 2 ∨ i = m + 2 ∨ i = m + 3 := by omega
      · rw [hr _ (by omega), hr _ (by omega)]; exact .old (.ring (by omega))
      · rw [hr _ le_rfl, hx]; exact .v1x
      · rw [hx, hy]; exact .xy
    · rw [hy]; exact .yv4
    · rw [hr _ (by omega)]; exact .old .ringFirst
  · have hr : ∀ i ≤ m + 2, down m (.inl (r i)) = r i := fun i hi => ite_eq_right (by omega)
    have hv : down m (.inl (r (m + 3))) = v (m + 1) := ite_eq_left rfl
    rintro _ _ ((h | h | _ | h | h | _ | h | _ | _) | _ | _ | _ | _ | _)
    · exact .next (by omega)
    · exact .hub (by omega)
    · rw [hr _ (by omega)]; exact .first
    · rw [hr _ (by omega)]; exact .near (by omega)
    · rw [hr _ (by omega)]; exact .far (by omega)
    · rw [hv]; exact .next (by omega)
    · rename_i i
      obtain h | rfl : i < m + 2 ∨ i = m + 2 := by omega
      · rw [hr _ (by omega), hr _ (by omega)]; exact .ring (by omega)
      · rw [hr _ le_rfl, hv]; exact .near le_rfl
    · rw [hv]; exact .hub le_rfl
    · rw [hr _ (by omega)]; exact .ringFirst
    · rw [hr _ le_rfl]; exact .ring (by omega)
    · rw [hv]; exact .far le_rfl
    · exact .ring (by omega)
    · rw [hv]; exact .last
    · exact .ringLast
  · have : ∀ i ∈ range (m + 2), up m (r i) = .inl (r i) := fun i hi => by
      have := mem_range.mp hi
      simp [up, show i ≠ m + 3 by omega, show i ≠ m + 4 by omega]
    simpa [extRing, up] using this
  · have : ∀ i ∈ range (m + 2), down m (.inl (r i)) = r i := fun i hi => by
      have := mem_range.mp hi
      simp [down, show i ≠ m + 3 by omega]
    simpa [extRing, down] using this

theorem row_not_dred : ∀ m, ¬ DRedGraph (Row m) (rowRing m)
  | 0 => row_zero
  | m + 1 => by rw [row_succ]; exact row_not_dred m

/-- the names in the fan, as names in the 2-extension of the row at the hub -/
def cover : Face → Face ⊕ Bool
  | c => .inr false
  | d => .inr true
  | x => .inl x

theorem fan_iff (m : ℕ) : DRedGraph (Fan m) (fanRing m) ↔ DRedGraph (Row m) (rowRing m) := by
  have hr : (rowRing m).rotate 1 = r (m + 3) :: hub :: r 0 :: (range (m + 2)).map fun i => r (i + 1) := by
    rw [rowRing, rotate_cons_succ, rotate_zero]
    conv_lhs => rw [range_succ_eq_map (n := m + 1)]
    conv_rhs => rw [range_succ (n := m + 1)]
    simp
  rw [← dredGraph_rotate _ (rowRing m) 1, hr, two_extension .ringLast .ringFirst]
  refine dredGraph_iff cover (Sum.elim id fun z => if z then d else c) ?_ ?_ ?_ ?_
  · rintro _ _ (h | _ | _ | _ | _ | _)
    · cases h <;> exact .old (by constructor <;> assumption)
    all_goals constructor
  · rintro _ _ (h | _ | _ | _ | _ | _)
    exacts [.row h, .rc, .hc, .cd, .hd, .dr]
  · simp [fanRing, extRing, cover, range_succ_eq_map (n := m + 2)]
  · simp [fanRing, extRing, range_succ_eq_map (n := m + 2)]

/-- **The n−4 fan is not D-reducible, for every hub size `n = m + 5`.** -/
theorem fan4_not_dred_graph (m : ℕ) : ¬ DRedGraph (Fan m) (fanRing m) :=
  fun h => row_not_dred m ((fan_iff m).mp h)

end Traces
