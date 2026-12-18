import WinnMayer.Euler

/-!
# Words on darts, conservation by re-indexing, Euler's total charge

Stage 1 of the Lean replay of the no-6s discharging (Heesch 1972 style, 17 configurations).

* `Letter`, `Word`, `Hypermap.applyW` : words in `edge`, `node`, `face` and their inverses act
  on darts as permutations (`Hypermap.wordPerm`).
* `sum_moves` : a family of moves "dart `x` hands `τ i x` to dart `w i x`" keeps the total
  charge, for any words: the receiving side is a re-indexing by a permutation.
* `sum_dartCharge` : in a minimal counter-example whose faces all have arity 5 or 7, the dart
  charge `42` (arity 5) / `-30` (arity 7) sums to `2520 > 0` (Euler).
No injectivity of words is used anywhere.
-/

namespace FourColor.WinnMayer.Heesch.Dis

open FourColor FourColor.Hypermap

inductive Letter | e | n | f | ei | ni | fi
  deriving DecidableEq, Repr, Inhabited

abbrev Word := List Letter

variable {D : Type} (G : Hypermap D)

/-- The permutation of one letter. -/
def letterPerm : Letter → Equiv.Perm D
  | .e => G.edge | .n => G.node | .f => G.face
  | .ei => G.edge⁻¹ | .ni => G.node⁻¹ | .fi => G.face⁻¹

/-- A word acts left to right: `wordPerm [a, b] x = b (a x)`. -/
def wordPerm : Word → Equiv.Perm D
  | [] => 1
  | a :: w => wordPerm w * letterPerm G a

/-- The dart reached from `x` by following the word `w`. -/
def applyW (w : Word) (x : D) : D := wordPerm G w x

@[simp] theorem applyW_nil (x : D) : applyW G [] x = x := rfl
@[simp] theorem applyW_cons (a : Letter) (w : Word) (x : D) :
    applyW G (a :: w) x = applyW G w (letterPerm G a x) := rfl

theorem applyW_append (u v : Word) (x : D) :
    applyW G (u ++ v) x = applyW G v (applyW G u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => simp [ih]

/-- **Conservation.** Moves `τ i x` from `x` to `applyW (w i) x` keep the total charge. -/
theorem sum_moves [Fintype D] {ι : Type} (s : Finset ι) (c : D → ℤ) (w : ι → Word)
    (τ : ι → D → ℤ) :
    (∑ x, (c x - ∑ i ∈ s, τ i x + ∑ i ∈ s, τ i ((wordPerm G (w i)).symm x))) = ∑ x, c x := by
  have h : ∀ i, (∑ x, τ i ((wordPerm G (w i)).symm x)) = ∑ x, τ i x := fun i =>
    Equiv.sum_comp (wordPerm G (w i)).symm (τ i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_comm (s := Finset.univ) (t := s)]
  simp [h]

/-! ## Euler -/

/-- Dart charge: a face of arity `a` spreads `210 (6 - a)` evenly over its darts. -/
noncomputable def dartCharge [Finite D] (x : D) : ℤ :=
  if G.arity x = 5 then 42 else if G.arity x = 7 then -30 else 0

/-- Sum over all darts of a face-invariant function, face by face. -/
theorem sum_eq_sum_faces [Fintype D] [DecidableEq D] {r : List D} (hs : G.Simple r)
    (hc : ∀ x : D, G.Fband r x) (g : D → ℤ) (hg : ∀ x y, G.CFace x y → g x = g y) :
    (∑ x, g x) = (r.map fun y => (G.arity y : ℤ) * g y).sum := by
  set L : List D := (r.map fun x => orbitList G.face x).flatten with hLdef
  have hnodup : L.Nodup := by
    rw [hLdef, List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl
      exact nodup_orbitList _ _
    · have hs' : r.Pairwise fun x y => ¬ G.CFace x y := hs
      have hdisj : ∀ {a b : D}, ¬ G.CFace a b →
          (orbitList G.face a).Disjoint (orbitList G.face b) := by
        intro a b hab c hc1 hc2
        exact hab ((mem_orbitList.mp hc1).trans (mem_orbitList.mp hc2).symm)
      rw [List.pairwise_map]
      exact hs'.imp hdisj
  have hmem : ∀ x : D, x ∈ L := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hc x
    exact List.mem_flatten.mpr ⟨orbitList G.face y, List.mem_map_of_mem hy,
      mem_orbitList.mpr hxy.symm⟩
  have htf : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (hmem x)
  have h1 : (∑ x, g x) = (L.map g).sum := by
    rw [← htf, List.sum_toFinset _ hnodup]
  rw [h1, hLdef, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro y _
  have hconst : (orbitList G.face y).map g = (orbitList G.face y).map fun _ => g y :=
    List.map_congr_left fun z hz => (hg y z (mem_orbitList.mp hz)).symm
  simp only [Function.comp_apply]
  rw [hconst, List.map_const', List.sum_replicate, nsmul_eq_mul, length_orbitList]
  rfl

/-- **Euler.** All arities in `{5,7}` in a minimal counter-example: the dart charge sums to
`2520`. -/
theorem sum_dartCharge [Fintype D] [DecidableEq D] (hmin : G.MinimalCounterExample)
    (h57 : ∀ x, G.arity x = 5 ∨ G.arity x = 7) : (∑ x, dartCharge G x) = 2520 := by
  obtain ⟨r, hs, hc⟩ := exists_face_transversal' G
  obtain ⟨hsum, hlen⟩ := card_eq_sum_arity G hs hc
  have heuler : 6 * cycleCount G.face = Nat.card D + 12 :=
    (cubic_Euler hmin.plain hmin.cubic hmin.connected).mp hmin.planar
  rw [sum_eq_sum_faces G hs hc (dartCharge G) (fun x y h => by
    simp only [dartCharge, G.arity_cface h])]
  have hpt : ∀ y ∈ r, (G.arity y : ℤ) * dartCharge G y = 1260 - 210 * (G.arity y : ℤ) := by
    intro y _
    rcases h57 y with h | h <;> simp [dartCharge, h]
  rw [List.map_congr_left hpt]
  have key : ∀ l : List D, (l.map fun y => (1260 : ℤ) - 210 * (G.arity y : ℤ)).sum
      = 1260 * l.length - 210 * ((l.map G.arity).sum : ℕ) := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring
  rw [key, hsum, hlen]
  omega

/-- **Positivity.** In such a map some dart has positive final charge after any moves. -/
theorem exists_pos_final [Fintype D] [DecidableEq D] (hmin : G.MinimalCounterExample)
    (h57 : ∀ x, G.arity x = 5 ∨ G.arity x = 7) {ι : Type} (s : Finset ι) (w : ι → Word)
    (τ : ι → D → ℤ) :
    ∃ x, 0 < dartCharge G x - ∑ i ∈ s, τ i x + ∑ i ∈ s, τ i ((wordPerm G (w i)).symm x) := by
  by_contra hno
  push Not at hno
  have h := sum_moves G s (dartCharge G) w τ
  rw [sum_dartCharge G hmin h57] at h
  have : (∑ x, (dartCharge G x - ∑ i ∈ s, τ i x + ∑ i ∈ s, τ i ((wordPerm G (w i)).symm x)))
      ≤ 0 := Finset.sum_nonpos fun x _ => hno x
  omega

end FourColor.WinnMayer.Heesch.Dis
