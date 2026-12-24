module

public import FCT.MultiRed
public import FCT.Ring5

@[expose] public section

/-!
# Contracting a sparse set of edges in a minimal counterexample

`X` is a set of edges of a minimal counterexample `G`, no two of them at one node. A walk goes from face to face across
edges of `X` without turning back. If no walk has five steps, and no pentagon lies beside all four edges of a walk of four
steps, then `G` has a coloring of its faces that is equal across the edges of `X` and different across all others
(`contract_col`). The reason is that a further edge between the two ends of a walk would close a ring of at most five faces,
and such rings are known in a minimal counterexample (`one_edge`, `tri3`, `quad4`, `pent_ring`).
-/

namespace FCT.Map

open Equiv Function

variable {D : Type} [DecidableEq D] [Finite D] {G : Map D}

/-- `r` steps across edges of `X`, each starting on the face where the last one ended -/
def Walk (G : Map D) (X : D → Prop) (r : ℕ) (u : ℕ → D) : Prop :=
  (∀ i < r, X (u i)) ∧ ∀ i, i + 1 < r → G.f.SameCycle (G.e (u i)) (u (i + 1))

/-- The walk never turns back across the edge it came over. -/
def Reduced (G : Map D) (r : ℕ) (u : ℕ → D) : Prop := ∀ i, i + 1 < r → u (i + 1) ≠ G.e (u i)

/-- What the set `X` of contracted edges must satisfy -/
structure Sparse (G : Map D) (X : D → Prop) : Prop where
  edge : ∀ y, X y → X (G.e y)
  node : ∀ y, X y → ¬ X (G.n y)
  short : ∀ u, Walk G X 5 u → ¬ Reduced G 5 u
  apex : ∀ u, Walk G X 4 u → Reduced G 4 u →
    ¬ (G.f (G.n (u 1)) = G.n (u 0) ∧ G.f (G.n (u 2)) = G.n (u 1) ∧ G.f (G.n (u 3)) = G.n (u 2) ∧ G.f (G.f (G.n (u 0))) = G.n (u 3))

omit [DecidableEq D] [Finite D] in
theorem Walk.sub {X : D → Prop} {r s j : ℕ} {u : ℕ → D} (h : Walk G X r u) (hs : j + s ≤ r) : Walk G X s fun i => u (j + i) :=
  ⟨fun i hi => h.1 _ (by omega), fun i hi => h.2 (j + i) (by omega)⟩

omit [DecidableEq D] [Finite D] in
theorem Reduced.sub {r s j : ℕ} {u : ℕ → D} (h : Reduced G r u) (hs : j + s ≤ r) : Reduced G s fun i => u (j + i) :=
  fun i hi => h (j + i) (by omega)

section Rings

variable (hG : Good G) {X : D → Prop} (hX : Sparse G X)
include hG

omit [DecidableEq D] [Finite D] in
theorem ee' (z : D) : G.e (G.e z) = z := (hG.hp z).1

theorem oneE {a c : D} (h1 : G.f.SameCycle a c) (h2 : G.f.SameCycle (G.e a) (G.e c)) : a = c :=
  one_edge hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc h1 h2

/-- **Rings of five faces**: there is a chord, or one side of the ring is a single pentagon. -/
theorem five_ring {x : ℕ → D} (hF : ∀ i j, i < 5 → j < 5 → G.f.SameCycle (x i) (x j) → i = j)
    (hR : ∀ i, i < 5 → G.f.SameCycle (G.e (x i)) (x ((i + 1) % 5))) :
    Chord5 G x ∨ (∀ i < 5, G.f (G.n (x ((i + 1) % 5))) = G.n (x i)) ∨ ∀ i < 5, G.f (G.n (G.e (x i))) = G.n (G.e (x ((i + 1) % 5))) := by
  have hXs : ∀ i j, i < 5 → j < 5 → (x i = x j ∨ x i = G.e (x j)) → i = j := by
    intro i j hi hj h
    rcases h with h | h
    · exact hF i j hi hj (h ▸ Perm.SameCycle.refl _ _)
    · have hij : i = (j + 1) % 5 := hF _ _ hi (Nat.mod_lt _ (by omega)) (h ▸ hR j hj)
      have he : G.e (x i) = x j := by rw [h, ee' hG]
      have hji : j = (i + 1) % 5 := hF _ _ hj (Nat.mod_lt _ (by omega)) (he ▸ hR i hi)
      omega
  have en : ∀ y, G.f.SameCycle (G.e (G.n y)) y := fun y => by
    have := e_sc (G := G) (G.n y); rwa [symm_apply_apply] at this
  have ei : ∀ y, G.f.SameCycle (G.e (G.n.symm y)) (G.n y) := fun y => by
    have := e_sc (G := G) (G.n.symm y); rwa [ninv2 hG.hc] at this
  -- two darts of one face with the same face across
  have key : ∀ z y, G.e z = G.n.symm y → G.f z = G.n y := fun z y h => by
    have := f_e' (G := G) (G.e z); rw [ee' hG] at this; rw [this, h, ninv2 hG.hc]
  refine (pent_ring hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc hXs hF hR).imp_right (Or.imp ?_ ?_)
  · rintro ⟨w, -, hw⟩ i hi
    refine key _ _ ?_
    have h1 := hR i hi
    have : G.n (x ((i + 1) % 5)) = G.e (G.n.symm (x i)) :=
      oneE hG ((hw _ (Nat.mod_lt _ (by omega))).symm.trans ((hw i hi).trans (ei _).symm))
        (by rw [ee' hG]; exact (en _).trans (h1.symm.trans (e_sc _)))
    rw [this, ee' hG]
  · rintro ⟨w, -, hw⟩ i hi
    refine key _ _ ?_
    have h1 := hR i hi
    have : G.n (G.e (x i)) = G.e (G.n.symm (G.e (x ((i + 1) % 5)))) :=
      oneE hG ((hw i hi).symm.trans ((hw _ (Nat.mod_lt _ (by omega))).trans (ei _).symm))
        (by rw [ee' hG]; exact (en _).trans (h1.trans (by have := e_sc (G := G) (G.e (x ((i + 1) % 5))); rwa [ee' hG] at this)))
    rw [this, ee' hG]

theorem far2 {u : ℕ → D} (w : Walk G X 2 u) (r : Reduced G 2 u) : ¬ G.f.SameCycle (u 0) (G.e (u 1)) := by
  intro h
  exact r 0 (by omega) (oneE hG (w.2 0 (by omega)) (by rw [ee' hG]; exact h)).symm

include hX

theorem close2 {u : ℕ → D} (w : Walk G X 2 u) (r : Reduced G 2 u) {z : D} (h1 : G.f.SameCycle (G.e (u 1)) z)
    (h2 : G.f.SameCycle (G.e z) (u 0)) : False := by
  have w0 := w.2 0 (by omega)
  have x0 := w.1 0 (by omega)
  have x1 := w.1 1 (by omega)
  simp only [Nat.zero_add] at w0
  rcases tri3 hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc w0 h1 h2 (fun h => hG.hb _ (h.trans w0.symm))
    (fun h => hG.hb _ (h.trans h1.symm)) (fun h => far2 hG w r (h.symm.trans h1.symm)) with h | h
  · have e : u 0 = G.n (u 1) := by
      refine oneE hG h (w0.trans ?_)
      have := e_sc (G := G) (G.n (u 1))
      rw [symm_apply_apply] at this
      exact this.symm
    exact hX.node _ x1 (e ▸ x0)
  · have a1 : G.f.SameCycle (u 1) (G.n.symm (G.e (u 1))) := by
      have := e_sc (G := G) (G.e (u 1)); rwa [ee' hG] at this
    have a2 : G.f.SameCycle (G.e (G.n.symm (G.e (u 1)))) (G.n (G.e (u 1))) := by
      have := e_sc (G := G) (G.n.symm (G.e (u 1))); rwa [ninv2 hG.hc] at this
    have e : G.e (u 0) = G.n.symm (G.e (u 1)) :=
      oneE hG (w0.trans a1) (by rw [ee' hG]; exact h.trans a2.symm)
    refine hX.node _ (hX.edge _ x0) ?_
    rw [e, apply_symm_apply]
    exact hX.edge _ x1

theorem far3 {u : ℕ → D} (w : Walk G X 3 u) (r : Reduced G 3 u) : ¬ G.f.SameCycle (u 0) (G.e (u 2)) := fun h =>
  close2 hG hX (w.sub (j := 0) (s := 2) (by omega)) (r.sub (by omega)) (z := u 2) (by simpa using w.2 1 (by omega))
    (by simpa using h.symm)

theorem close3 {u : ℕ → D} (w : Walk G X 3 u) (r : Reduced G 3 u) {z : D} (h1 : G.f.SameCycle (G.e (u 2)) z)
    (h2 : G.f.SameCycle (G.e z) (u 0)) : False := by
  have w0 := w.2 0 (by omega)
  have w1 := w.2 1 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at w0 w1
  have w01 := w.sub (j := 0) (s := 2) (by omega)
  have w12 := w.sub (j := 1) (s := 2) (by omega)
  have r01 := r.sub (j := 0) (s := 2) (by omega)
  have r12 := r.sub (j := 1) (s := 2) (by omega)
  have d01 : ¬ G.f.SameCycle (u 0) (u 1) := fun h => hG.hb _ (h.trans w0.symm)
  have d12 : ¬ G.f.SameCycle (u 1) (u 2) := fun h => hG.hb _ (h.trans w1.symm)
  have d2z : ¬ G.f.SameCycle (u 2) z := fun h => hG.hb _ (h.trans h1.symm)
  have d02 : ¬ G.f.SameCycle (u 0) (u 2) := fun h => far2 hG w01 r01 (h.trans w1.symm)
  have d1z : ¬ G.f.SameCycle (u 1) z := fun h => far2 hG w12 r12 (h.trans h1.symm)
  have d0z : ¬ G.f.SameCycle (u 0) z := fun h => far3 hG hX w r (h.trans h1.symm)
  let xs : ℕ → D | 0 => u 0 | 1 => u 1 | 2 => u 2 | _ => z
  have hF : ∀ i j, i < 4 → j < 4 → G.f.SameCycle (xs i) (xs j) → i = j := by
    intro i j hi hj h
    interval_cases i <;> interval_cases j <;> first
      | rfl
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
  have hR : ∀ i, i < 4 → G.f.SameCycle (G.e (xs i)) (xs ((i + 1) % 4)) := by
    intro i hi
    interval_cases i
    · exact w0
    · exact w1
    · exact h1
    · exact h2
  rcases quad4 hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc hF hR with ⟨d, a, b⟩ | ⟨d, a, b⟩
  · exact close2 hG hX w01 r01 (z := G.e d) (w1.trans b) (by rw [ee' hG]; exact a.symm)
  · exact close2 hG hX w12 r12 (z := G.e d) (h1.trans b) (by rw [ee' hG]; exact a.symm)

theorem far4 {u : ℕ → D} (w : Walk G X 4 u) (r : Reduced G 4 u) : ¬ G.f.SameCycle (u 0) (G.e (u 3)) := fun h =>
  close3 hG hX (w.sub (j := 0) (s := 3) (by omega)) (r.sub (by omega)) (z := u 3) (by simpa using w.2 2 (by omega))
    (by simpa using h.symm)

theorem close4 {u : ℕ → D} (w : Walk G X 4 u) (r : Reduced G 4 u) {z : D} (h1 : G.f.SameCycle (G.e (u 3)) z)
    (h2 : G.f.SameCycle (G.e z) (u 0)) : False := by
  have w0 := w.2 0 (by omega)
  have w1 := w.2 1 (by omega)
  have w2 := w.2 2 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at w0 w1 w2
  have w01 := w.sub (j := 0) (s := 2) (by omega)
  have w12 := w.sub (j := 1) (s := 2) (by omega)
  have w23 := w.sub (j := 2) (s := 2) (by omega)
  have w02 := w.sub (j := 0) (s := 3) (by omega)
  have w13 := w.sub (j := 1) (s := 3) (by omega)
  have r01 := r.sub (j := 0) (s := 2) (by omega)
  have r12 := r.sub (j := 1) (s := 2) (by omega)
  have r23 := r.sub (j := 2) (s := 2) (by omega)
  have r02 := r.sub (j := 0) (s := 3) (by omega)
  have r13 := r.sub (j := 1) (s := 3) (by omega)
  have d01 : ¬ G.f.SameCycle (u 0) (u 1) := fun h => hG.hb _ (h.trans w0.symm)
  have d12 : ¬ G.f.SameCycle (u 1) (u 2) := fun h => hG.hb _ (h.trans w1.symm)
  have d23 : ¬ G.f.SameCycle (u 2) (u 3) := fun h => hG.hb _ (h.trans w2.symm)
  have d3z : ¬ G.f.SameCycle (u 3) z := fun h => hG.hb _ (h.trans h1.symm)
  have d02 : ¬ G.f.SameCycle (u 0) (u 2) := fun h => far2 hG w01 r01 (h.trans w1.symm)
  have d13 : ¬ G.f.SameCycle (u 1) (u 3) := fun h => far2 hG w12 r12 (h.trans w2.symm)
  have d2z : ¬ G.f.SameCycle (u 2) z := fun h => far2 hG w23 r23 (h.trans h1.symm)
  have d03 : ¬ G.f.SameCycle (u 0) (u 3) := fun h => far3 hG hX w02 r02 (h.trans w2.symm)
  have d1z : ¬ G.f.SameCycle (u 1) z := fun h => far3 hG hX w13 r13 (h.trans h1.symm)
  have d0z : ¬ G.f.SameCycle (u 0) z := fun h => far4 hG hX w r (h.trans h1.symm)
  let xs : ℕ → D | 0 => u 0 | 1 => u 1 | 2 => u 2 | 3 => u 3 | _ => z
  have hF : ∀ i j, i < 5 → j < 5 → G.f.SameCycle (xs i) (xs j) → i = j := by
    intro i j hi hj h
    interval_cases i <;> interval_cases j <;> first
      | rfl
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
  have hR : ∀ i, i < 5 → G.f.SameCycle (G.e (xs i)) (xs ((i + 1) % 5)) := by
    intro i hi
    interval_cases i
    · exact w0
    · exact w1
    · exact w2
    · exact h1
    · exact h2
  have E : ∀ d, G.f.SameCycle (G.e (G.e d)) d := fun d => by rw [ee' hG]
  rcases five_ring hG hF hR with (⟨d, a, b⟩ | ⟨d, a, b⟩ | ⟨d, a, b⟩ | ⟨d, a, b⟩ | ⟨d, a, b⟩) | h | h
  · exact close2 hG hX w01 r01 (z := G.e d) (w1.trans b) ((E d).trans a.symm)
  · exact close3 hG hX w02 r02 (z := G.e d) (w2.trans b) ((E d).trans a.symm)
  · exact close2 hG hX w12 r12 (z := G.e d) (w2.trans b) ((E d).trans a.symm)
  · exact close3 hG hX w13 r13 (z := G.e d) (h1.trans b) ((E d).trans a.symm)
  · exact close2 hG hX w23 r23 (z := G.e d) (h1.trans b) ((E d).trans a.symm)
  · exact hX.apex u w r ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), (congrArg G.f (h 4 (by omega))).trans (h 3 (by omega))⟩
  · -- the other side: read the walk backwards
    have w' : Walk G X 4 fun i => G.e (u (3 - i)) := ⟨fun i hi => hX.edge _ (w.1 _ (by omega)), fun i hi => by
      have := w.2 (3 - (i + 1)) (by omega)
      rw [show 3 - (i + 1) + 1 = 3 - i by omega] at this
      dsimp only
      rw [ee' hG]; exact this.symm⟩
    have r' : Reduced G 4 fun i => G.e (u (3 - i)) := fun i hi e => by
      have := r (3 - (i + 1)) (by omega)
      rw [show 3 - (i + 1) + 1 = 3 - i by omega] at this
      dsimp only at e
      rw [ee' hG] at e
      exact this e.symm
    exact hX.apex _ w' r' ⟨h 2 (by omega), h 1 (by omega), h 0 (by omega), (congrArg G.f (h 3 (by omega))).trans (h 4 (by omega))⟩

/-- The two ends of a walk differ, and share no edge that is not the walk itself. -/
theorem no_ring {r : ℕ} (hr : 0 < r) {u : ℕ → D} (w : Walk G X r u) (rd : Reduced G r u) {z : D}
    (h1 : G.f.SameCycle (G.e (u (r - 1))) z) (h2 : G.f.SameCycle (G.e z) (u 0)) : r = 1 ∧ z = G.e (u 0) := by
  have hr5 : r < 5 := by
    by_contra h
    refine hX.short (fun i => u (0 + i)) (w.sub (by omega)) (rd.sub (by omega))
  interval_cases r
  · exact ⟨rfl, (oneE hG h1 (by rw [ee' hG]; exact h2.symm)).symm⟩
  · exact (close2 hG hX w rd h1 h2).elim
  · exact (close3 hG hX w rd h1 h2).elim
  · exact (close4 hG hX w rd h1 h2).elim

end Rings

/-! ### Glued faces are joined by walks -/

omit [DecidableEq D] [Finite D] in
/-- A shortest walk between two faces is reduced. -/
theorem reduce_walk (hp : G.Plain) {X : D → Prop} {a b : D} (r : ℕ) : ∀ u, 0 < r → Walk G X r u → G.f.SameCycle a (u 0) →
    G.f.SameCycle (G.e (u (r - 1))) b → G.f.SameCycle a b ∨ ∃ r' u', 0 < r' ∧ Walk G X r' u' ∧ Reduced G r' u' ∧
      G.f.SameCycle a (u' 0) ∧ G.f.SameCycle (G.e (u' (r' - 1))) b := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro u hr w ha hb
    by_cases rd : Reduced G r u
    · exact Or.inr ⟨r, u, hr, w, rd, ha, hb⟩
    unfold Reduced at rd
    push Not at rd
    obtain ⟨i, hi, he⟩ := rd
    have he' : G.e (u (i + 1)) = u i := by rw [he, (hp _).1]
    by_cases h0 : r = 2
    · obtain rfl : i = 0 := by omega
      subst h0
      left
      refine ha.trans ?_
      simpa [he'] using hb
    refine ih (r - 2) (by omega) (fun t => if t < i then u t else u (t + 2)) (by omega) ⟨fun t ht => ?_, fun t ht => ?_⟩ ?_ ?_
    · dsimp only
      split_ifs
      · exact w.1 _ (by omega)
      · exact w.1 _ (by omega)
    · dsimp only
      by_cases h1 : t + 1 < i
      · rw [ite_eq_left (by omega), ite_eq_left h1]; exact w.2 t (by omega)
      · rw [ite_eq_right h1]
        by_cases h2 : t < i
        · rw [ite_eq_left h2]
          obtain rfl : i = t + 1 := by omega
          have a1 := w.2 t (by omega)
          have a2 := w.2 (t + 2) (by omega)
          rw [← he'] at a1
          exact a1.trans a2
        · rw [ite_eq_right h2]
          exact w.2 (t + 2) (by omega)
    · skip
      by_cases h1 : 0 < i
      · rw [ite_eq_left h1]; exact ha
      · rw [ite_eq_right h1]
        obtain rfl : i = 0 := by omega
        have a2 := w.2 1 (by omega)
        rw [he'] at a2
        exact ha.trans a2
    · skip
      by_cases h1 : r - 2 - 1 < i
      · rw [ite_eq_left h1]
        obtain rfl : i = r - 2 := by omega
        have a1 := w.2 (r - 2 - 1) (by omega)
        rw [show r - 2 - 1 + 1 = r - 2 by omega, ← he', show r - 2 + 1 = r - 1 by omega] at a1
        exact a1.trans hb
      · rw [ite_eq_right h1, show r - 2 - 1 + 2 = r - 1 by omega]
        exact hb

omit [DecidableEq D] [Finite D] in
theorem walk_of_mrel (hp : G.Plain) {S X : D → Prop} (hS : ∀ y, S y → X y) (hX : ∀ y, X y → X (G.e y)) {a b : D}
    (h : MRel G S a b) : G.f.SameCycle a b ∨ ∃ r u, 0 < r ∧ Walk G X r u ∧ G.f.SameCycle a (u 0) ∧ G.f.SameCycle (G.e (u (r - 1))) b := by
  induction h with
  | rel a b h =>
    rcases h with h | ⟨h, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨1, fun _ => a, by omega, ⟨fun _ _ => hS _ h, fun i hi => by omega⟩, .refl _ _, .refl _ _⟩
  | refl a => exact Or.inl (.refl _ _)
  | symm a b _ ih =>
    rcases ih with h | ⟨r, u, hr, w, h1, h2⟩
    · exact Or.inl h.symm
    · refine Or.inr ⟨r, fun i => G.e (u (r - 1 - i)), hr, ⟨fun i hi => hX _ (w.1 _ (by omega)), fun i hi => ?_⟩, h2.symm, ?_⟩
      · have := w.2 (r - 1 - (i + 1)) (by omega)
        rw [show r - 1 - (i + 1) + 1 = r - 1 - i by omega] at this
        simp only [(hp _).1]
        exact this.symm
      · simp only [(hp _).1, Nat.sub_self]
        exact h1.symm
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h1 | ⟨r, u, hr, w, a1, a2⟩ <;> rcases ih2 with h2 | ⟨s, v, hs, w', b1, b2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inr ⟨s, v, hs, w', h1.trans b1, b2⟩
    · exact Or.inr ⟨r, u, hr, w, a1, a2.trans h2⟩
    · refine Or.inr ⟨r + s, fun i => if i < r then u i else v (i - r), by omega, ⟨fun i hi => ?_, fun i hi => ?_⟩, ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact w.1 _ (by omega)
        · exact w'.1 _ (by omega)
      · dsimp only
        by_cases h1 : i + 1 < r
        · rw [ite_eq_left (by omega), ite_eq_left h1]; exact w.2 i h1
        · rw [ite_eq_right h1]
          by_cases h2 : i < r
          · rw [ite_eq_left h2, show i + 1 - r = 0 by omega]
            obtain rfl : i = r - 1 := by omega
            exact a2.trans b1
          · rw [ite_eq_right h2, show i + 1 - r = i - r + 1 by omega]
            exact w'.2 _ (by omega)
      · dsimp only; rw [ite_eq_left hr]; exact a1
      · dsimp only; rw [ite_eq_right (by omega), show r + s - 1 - r = s - 1 by omega]; exact b2

/-! ### The coloring -/

section Col

variable (hG : Good G) {X : D → Prop} (hX : Sparse G X)
include hG hX

/-- An edge outside `S` never joins two faces glued along `S`. -/
theorem not_glued {S : D → Prop} (hS : ∀ y, S y → X y) {z : D} (hz : KeptS G S z) : ¬ MRel G S z (G.e z) := by
  set X' : D → Prop := fun y => S y ∨ S (G.e y) with hX'
  have e2 : ∀ y, X' y → X' (G.e y) := fun y h => by
    rcases h with h | h
    · exact Or.inr (by rw [ee' hG]; exact h)
    · exact Or.inl h
  have sub : ∀ y, X' y → X y := fun y h => by
    rcases h with h | h
    · exact hS _ h
    · have := hX.edge _ (hS _ h); rwa [ee' hG] at this
  intro h
  rcases walk_of_mrel hG.hp (fun y h => Or.inl h) e2 h with h | ⟨r, u, hr, w, h1, h2⟩
  · exact hG.hb _ h
  rcases reduce_walk hG.hp r u hr w h1 h2 with h | ⟨r, u, hr, w, rd, h1, h2⟩
  · exact hG.hb _ h
  obtain ⟨rfl, e⟩ := no_ring hG hX hr ⟨fun i hi => sub _ (w.1 i hi), w.2⟩ rd h2 (by rw [ee' hG]; exact h1)
  have e : z = u 0 := G.e.injective e
  rcases w.1 0 (by omega) with h | h
  · exact (hz _ h).1 e
  · exact (hz _ h).2 (by rw [ee' hG]; exact e)

theorem vd_sparse : ∀ (L : List D) (S : D → Prop), (∀ y ∈ L, X y) → (∀ y, S y → X y) → (∀ y ∈ L, KeptS G S y) →
    L.Pairwise (fun a b => b ≠ a ∧ b ≠ G.e a) → Vd G S L
  | [], S, _, hS, _, _ => fun _ hz => not_glued hG hX hS hz
  | y :: L, S, hL, hS, hk, hd => by
    rw [List.pairwise_cons] at hd
    refine ⟨hk y List.mem_cons_self, not_glued hG hX hS (hk y List.mem_cons_self), no_node_loop hG.hp hG.hc hG.hn y,
      vd_sparse L _ (fun z hz => hL z (List.mem_cons_of_mem _ hz)) ?_ ?_ hd.2⟩
    · rintro z (rfl | h)
      · exact hL _ List.mem_cons_self
      · exact hS _ h
    · rintro z hz t (rfl | h)
      · exact hd.1 z hz
      · exact hk z (List.mem_cons_of_mem _ hz) t h

/-- **Contraction.** A minimal counterexample has a face coloring that is equal across the edges of a sparse set `X` and
different across all other edges. -/
theorem contract_col {L : List D} (hne : L ≠ []) (hL : ∀ y, X y ↔ y ∈ L ∨ G.e y ∈ L)
    (hd : L.Pairwise (fun a b => b ≠ a ∧ b ≠ G.e a)) :
    ∃ c : D → Fin 4, (∀ y, c (G.f y) = c y) ∧ (∀ y, ¬ X y → c (G.e y) ≠ c y) ∧ ∀ y, X y → c (G.e y) = c y := by
  classical
  obtain ⟨c, h1, h2, h3⟩ := delMany (N := orbits G.f) hG.hmin _ D G L rfl hG.hP hG.hp le_rfl (fun h => absurd h hne)
    (vd_sparse hG hX L _ (fun y hy => (hL y).2 (Or.inl hy)) (fun y h => h.elim) (fun y _ t h => h.elim) hd)
  have kp : ∀ y, ¬ X y → KeptS G (· ∈ L) y := by
    intro y hy t ht
    refine ⟨fun e => hy ((hL y).2 (Or.inl (e ▸ ht))), fun e => hy ((hL y).2 (Or.inr ?_))⟩
    rw [e, ee' hG]; exact ht
  -- the next dart round the face is kept
  have nx : ∀ y, X y → ¬ X (G.f y) := by
    intro y hy h
    have hf : G.n (G.f y) = G.e y := by
      have := f_e' (G := G) (G.e y)
      rw [ee' hG] at this; rw [this, apply_symm_apply]
    exact hX.node _ h (hf ▸ hX.edge _ hy)
  have fc : ∀ y, G.f.SameCycle y (G.f y) := sc_f
  let c' : D → Fin 4 := fun y => if X y then c (G.f y) else c y
  -- the color of any kept dart of the face
  have key : ∀ y z, G.f.SameCycle y z → ¬ X z → c' y = c z := by
    intro y z h hz
    by_cases hy : X y
    · simp only [c', ite_eq_left hy]; exact h1 _ _ (kp _ (nx _ hy)) (kp _ hz) ((fc y).symm.trans h)
    · simp only [c', ite_eq_right hy]; exact h1 _ _ (kp _ hy) (kp _ hz) h
  have rep : ∀ y, ∃ z, G.f.SameCycle y z ∧ ¬ X z := fun y => by
    by_cases hy : X y
    · exact ⟨_, fc y, nx _ hy⟩
    · exact ⟨y, .refl _ _, hy⟩
  refine ⟨c', fun y => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨z, a, b⟩ := rep y
    rw [key _ _ a b, key _ _ ((fc y).symm.trans a) b]
  · have hy' : ¬ X (G.e y) := fun h => hy (by have := hX.edge _ h; rwa [ee' hG] at this)
    rw [key _ _ (.refl _ _) hy', key _ _ (.refl _ _) hy]
    exact h2 _ (kp _ hy)
  · obtain ⟨z, a, b⟩ := rep y
    obtain ⟨z', a', b'⟩ := rep (G.e y)
    rw [key _ _ a b, key _ _ a' b']
    rcases (hL y).1 hy with h | h
    · exact (h3 _ h _ _ (kp _ b) (kp _ b') a.symm a'.symm).symm
    · exact h3 _ h _ _ (kp _ b') (kp _ b) a'.symm (by rw [ee' hG]; exact a.symm)

end Col

end FCT.Map
