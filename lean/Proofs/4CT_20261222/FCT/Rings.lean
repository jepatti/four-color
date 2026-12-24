module

public import FCT.Adjacent

@[expose] public section

/-!
# Short face rings in a minimal counterexample

`third_K`, `third_Kc`: when one side of a face ring has no whole face, the third face at each
ring node on that side is a ring face, or the ring turns at that node.
`tri_node`: three mutually adjacent faces of a minimal counterexample meet at a node.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function Relation

universe u

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D} {x : ℕ → D}

theorem succ_mod_ne {k i : ℕ} (hk2 : 2 ≤ k) (hi : i < k) : (i + 1) % k ≠ i := by
  rcases Nat.lt_or_ge (i + 1) k with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = k := by omega
    rw [this, Nat.mod_self]; omega

theorem pred_mod_ex {k i : ℕ} (hk : 0 < k) (hi : i < k) : ∃ i' < k, (i' + 1) % k = i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · exact ⟨k - 1, by omega, by rw [h, Nat.sub_add_cancel hk, Nat.mod_self]⟩
  · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hi]⟩

omit [DecidableEq D] [Finite D] in
theorem nn_eq (hc : G.Cubic) (y : D) : G.n (G.n y) = G.n.symm y := by
  rw [← ninv2 hc]; simp

section Third

variable (hp : G.Plain) {k : ℕ} (hk2 : 2 ≤ k)
  (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
  (hF : ∀ i j, i < k → j < k → G.f.SameCycle (x i) (x j) → i = j)
  (hR : ∀ i, i < k → G.f.SameCycle (G.e (x i)) (x ((i + 1) % k)))
  (hP : G.Planar)

include hp hk2 hX hF hR hP in
/-- If the side `K` has no whole face, then at the `K`-end of each ring edge the ring turns
(`n⁻¹ x i = x (i+1)`) or the third face there is a ring face. -/
theorem third_K (hc : G.Cubic) {i : ℕ} (hi : i < k)
    (hno : ¬ ∃ z, ∀ m, G.Inner (ringSide G x k) ((⇑G.f)^[m] z)) :
    G.n.symm (x i) = x ((i + 1) % k) ∨ ∃ j < k, G.f.SameCycle (x j) (G.n (x i)) := by
  have hk : 0 < k := by omega
  have hfe : G.f (G.e (G.f (G.e (x i)))) = G.n (x i) := by rw [f_e', f_e', ninv2 hc]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply hno
  apply whole_K hp hk2 hX hF hR hP hi
  · intro hw
    rw [f_e'] at hw
    have hs : G.f.SameCycle (x ((i + 1) % k)) (G.n.symm (x i)) := by
      rw [← f_e']; exact (hR i hi).symm.trans (sc_f _)
    rcases bad_face' hF hR hi hw hs with h | h
    · exact h1 h
    · have hfix : IsFixedPt G.f (G.e (x i)) := by
        show G.f (G.e (x i)) = G.e (x i); rw [f_e']; exact h
      have h3 := (hR i hi).eq_of_left hfix
      exact succ_mod_ne hk2 hi (hX _ _ (Nat.mod_lt _ hk) hi (Or.inr h3.symm))
  · intro j hj h
    exact h2 j hj (h.trans (by rw [← hfe]; exact sc_f _))

include hp hk2 hX hF hR hP in
/-- If the side `Kᶜ` has no whole face, then at the `Kᶜ`-end of each ring edge the ring turns
(`f (x i) = e (x i')` for the previous index `i'`) or the third face there is a ring face. -/
theorem third_Kc (hc : G.Cubic) {i : ℕ} (hi : i < k)
    (hno : ¬ ∃ z, ∀ m, G.Inner (Kc (ringSide G x k)) ((⇑G.f)^[m] z)) :
    (∃ i' < k, (i' + 1) % k = i ∧ G.f (x i) = G.e (x i')) ∨
      ∃ j < k, G.f.SameCycle (x j) (G.n (G.e (x i))) := by
  have hk : 0 < k := by omega
  have hw' : G.f (x i) = G.n.symm (G.e (x i)) := by rw [← f_e', (hp _).1]
  have hfe : G.f (G.e (G.f (x i))) = G.n (G.e (x i)) := by rw [f_e', hw', ninv2 hc]
  obtain ⟨i', hi', hii⟩ := pred_mod_ex hk hi
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply hno
  apply whole_Kc hp hk2 hX hF hR hP hi
  · intro hw
    have hs : G.f.SameCycle (x ((i' + 1) % k)) (G.f (x i)) := by rw [hii]; exact sc_f _
    rcases bad_face' hF hR hi' hw hs with h | h
    · rw [hii] at h
      have hfix : IsFixedPt G.f (x i) := h
      have h3 : G.f.SameCycle (G.e (x i')) (x i) := by rw [← hii]; exact hR i' hi'
      have h4 := h3.symm.eq_of_left hfix
      have := hX _ _ hi hi' (Or.inr h4)
      subst this
      exact succ_mod_ne hk2 hi hii
    · exact h1 i' hi' hii h
  · intro j hj h
    exact h2 j hj (h.trans (by rw [← hfe]; exact sc_f _))

end Third

/-- **Three mutually adjacent faces meet at a node** in a face-minimal counterexample: for a ring
of three distinct faces there is a node whose three faces are the ring faces. -/
theorem tri_node (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable)
    (hX : ∀ i j, i < 3 → j < 3 → (x i = x j ∨ x i = G.e (x j)) → i = j)
    (hF : ∀ i j, i < 3 → j < 3 → G.f.SameCycle (x i) (x j) → i = j)
    (hR : ∀ i, i < 3 → G.f.SameCycle (G.e (x i)) (x ((i + 1) % 3))) :
    ∃ y, ∀ j < 3, G.f.SameCycle (x j) y ∨ G.f.SameCycle (x j) (G.n y) ∨
      G.f.SameCycle (x j) (G.n.symm y) := by
  have hk2 : 2 ≤ 3 := by omega
  have cover : ∀ y a b c, a < 3 → b < 3 → c < 3 → G.f.SameCycle (x a) y →
      G.f.SameCycle (x b) (G.n.symm y) → G.f.SameCycle (x c) (G.n y) →
      ∀ j < 3, G.f.SameCycle (x j) y ∨ G.f.SameCycle (x j) (G.n y) ∨
        G.f.SameCycle (x j) (G.n.symm y) := by
    intro y a b c ha hb' hc' h1 h2 h3 j hj
    have hab : a ≠ b := fun h => by subst h; exact nopinch' hn y (h1.symm.trans h2)
    have hac : a ≠ c := fun h => by subst h; exact hn y (h1.symm.trans h3)
    have hbc : b ≠ c := fun h => by
      subst h; exact hn (G.n y) (by rw [nn_eq hc]; exact h3.symm.trans h2)
    have : j = a ∨ j = b ∨ j = c := by omega
    rcases this with h | h | h <;> subst h
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)
  by_cases hin : ∃ z, ∀ m, G.Inner (ringSide G x 3) ((⇑G.f)^[m] z)
  · by_cases hout : ∃ z, ∀ m, G.Inner (Kc (ringSide G x 3)) ((⇑G.f)^[m] z)
    · exact absurd (ring_birkhoff hp hk2 hX hF hR hP hb hmin (by omega) hin hout) hnc
    · have hw' : ∀ i, G.f (x i) = G.n.symm (G.e (x i)) := fun i => by rw [← f_e', (hp _).1]
      have side : ∀ i < 3, (∃ j < 3, G.f.SameCycle (x j) (G.n (G.e (x i)))) →
          ∃ y, ∀ j < 3, G.f.SameCycle (x j) y ∨ G.f.SameCycle (x j) (G.n y) ∨
            G.f.SameCycle (x j) (G.n.symm y) := by
        rintro i hi ⟨j, hj, h⟩
        refine ⟨G.e (x i), cover _ ((i + 1) % 3) i j (Nat.mod_lt _ (by omega)) hi hj
          (hR i hi).symm ?_ h⟩
        rw [← hw']; exact sc_f _
      rcases third_Kc hp hk2 hX hF hR hP hc (i := 0) (by omega) hout with
        ⟨i', hi', hii, h0⟩ | h
      · have hi2 : i' = 2 := by
          interval_cases i' <;> first | rfl | (norm_num at hii)
        subst hi2
        rcases third_Kc hp hk2 hX hF hR hP hc (i := 2) (by omega) hout with
          ⟨i'', hi'', hii2, h2⟩ | h
        · have hi1 : i'' = 1 := by
            interval_cases i'' <;> first | rfl | (norm_num at hii2)
          subst hi1
          refine ⟨G.e (x 0), cover _ 1 0 2 (by omega) (by omega) (by omega) (hR 0 (by omega)).symm
            ?_ ?_⟩
          · rw [← hw']; exact sc_f _
          · rw [← ninv2 hc, ← hw', h0, ← hw']; exact sc_f _
        · exact side 2 (by omega) h
      · exact side 0 (by omega) h
  · have side : ∀ i < 3, (∃ j < 3, G.f.SameCycle (x j) (G.n (x i))) →
        ∃ y, ∀ j < 3, G.f.SameCycle (x j) y ∨ G.f.SameCycle (x j) (G.n y) ∨
          G.f.SameCycle (x j) (G.n.symm y) := by
      rintro i hi ⟨j, hj, h⟩
      refine ⟨x i, cover _ i ((i + 1) % 3) j hi (Nat.mod_lt _ (by omega)) hj
        (Perm.SameCycle.refl _ _) ?_ h⟩
      rw [← f_e']; exact (hR i hi).symm.trans (sc_f _)
    rcases third_K hp hk2 hX hF hR hP hc (i := 0) (by omega) hin with h0 | h
    · rcases third_K hp hk2 hX hF hR hP hc (i := 1) (by omega) hin with h1 | h
      · refine ⟨x 0, cover _ 0 1 2 (by omega) (by omega) (by omega) (Perm.SameCycle.refl _ _)
          ?_ ?_⟩
        · rw [h0]
        · rw [← ninv2 hc, h0, h1]
      · exact side 1 (by omega) h
    · exact side 0 (by omega) h

/-- Faces `p` and `q` of the ring share an edge. -/
def RAdj (G : Map D) (x : ℕ → D) (p q : ℕ) : Prop :=
  ∃ d, G.f.SameCycle (x p) d ∧ G.f.SameCycle (x q) (G.e d)

omit [DecidableEq D] [Finite D] in
theorem RAdj.symm (hp : G.Plain) {p q : ℕ} (h : RAdj G x p q) : RAdj G x q p := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨G.e d, h2, by rw [(hp d).1]; exact h1⟩

omit [DecidableEq D] in
/-- The three faces at a node are pairwise adjacent; if three ring faces of a 4-ring meet at a
node, two opposite ring faces share an edge. -/
theorem node_chord (hp : G.Plain) (hc : G.Cubic) (hn : G.NoPinch) {y : D} {a b c : ℕ}
    (ha : a < 4) (hb : b < 4) (hc' : c < 4) (h1 : G.f.SameCycle (x a) y)
    (h2 : G.f.SameCycle (x b) (G.n.symm y)) (h3 : G.f.SameCycle (x c) (G.n y)) :
    RAdj G x 0 2 ∨ RAdj G x 1 3 := by
  have hab : a ≠ b := fun h => by subst h; exact nopinch' hn y (h1.symm.trans h2)
  have hac : a ≠ c := fun h => by subst h; exact hn y (h1.symm.trans h3)
  have hbc : b ≠ c := fun h => by
    subst h; exact hn (G.n y) (by rw [nn_eq hc]; exact h3.symm.trans h2)
  -- the three adjacencies at the node
  have e1 : RAdj G x c a := ⟨G.n y, h3, by
    refine h1.trans ?_
    have h := (sc_f (G := G) (G.e (G.n y))).symm
    have hy : G.f (G.e (G.n y)) = y := by rw [f_e']; simp
    rwa [hy] at h⟩
  have e2 : RAdj G x b c := ⟨G.n.symm y, h2, by
    refine h3.trans ?_
    have h := (sc_f (G := G) (G.e (G.n.symm y))).symm
    have hy : G.f (G.e (G.n.symm y)) = G.n y := by rw [f_e', ninv2 hc]
    rwa [hy] at h⟩
  have e3 : RAdj G x a b := ⟨y, h1, by
    refine h2.trans ?_
    have h := (sc_f (G := G) (G.e y)).symm
    rwa [f_e'] at h⟩
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
    | exact Or.inl e1 | exact Or.inl (e1.symm hp) | exact Or.inr e1 | exact Or.inr (e1.symm hp)
    | exact Or.inl e2 | exact Or.inl (e2.symm hp) | exact Or.inr e2 | exact Or.inr (e2.symm hp)
    | exact Or.inl e3 | exact Or.inl (e3.symm hp) | exact Or.inr e3 | exact Or.inr (e3.symm hp)

/-- **A ring of four faces has a chord** in a face-minimal counterexample: two opposite ring
faces share an edge. -/
theorem quad_chord (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable)
    (hX : ∀ i j, i < 4 → j < 4 → (x i = x j ∨ x i = G.e (x j)) → i = j)
    (hF : ∀ i j, i < 4 → j < 4 → G.f.SameCycle (x i) (x j) → i = j)
    (hR : ∀ i, i < 4 → G.f.SameCycle (G.e (x i)) (x ((i + 1) % 4))) :
    RAdj G x 0 2 ∨ RAdj G x 1 3 := by
  have hk2 : 2 ≤ 4 := by omega
  have n3 : ∀ z, G.n.symm (G.n.symm (G.n.symm z)) = z := fun z => by rw [ninv2 hc]; simp
  by_cases hin : ∃ z, ∀ m, G.Inner (ringSide G x 4) ((⇑G.f)^[m] z)
  · by_cases hout : ∃ z, ∀ m, G.Inner (Kc (ringSide G x 4)) ((⇑G.f)^[m] z)
    · exact absurd (ring_birkhoff hp hk2 hX hF hR hP hb hmin le_rfl hin hout) hnc
    · have hw' : ∀ i, G.f (x i) = G.n.symm (G.e (x i)) := fun i => by rw [← f_e', (hp _).1]
      have side : ∀ i < 4, (∃ j < 4, G.f.SameCycle (x j) (G.n (G.e (x i)))) →
          RAdj G x 0 2 ∨ RAdj G x 1 3 := by
        rintro i hi ⟨j, hj, h⟩
        exact node_chord hp hc hn (Nat.mod_lt _ (by omega)) hi hj (hR i hi).symm
          (by rw [← hw']; exact sc_f _) h
      have pred : ∀ i i', i' < 4 → (i' + 1) % 4 = i → i' = (i + 3) % 4 := by
        intro i i' hi' h; interval_cases i' <;> simp at h <;> subst h <;> rfl
      rcases third_Kc hp hk2 hX hF hR hP hc (i := 0) (by omega) hout with
        ⟨i0, hi0, hii0, h0⟩ | h
      · obtain rfl := pred 0 i0 hi0 hii0
        rcases third_Kc hp hk2 hX hF hR hP hc (i := 3) (by omega) hout with
          ⟨i3, hi3, hii3, h3⟩ | h
        · obtain rfl := pred 3 i3 hi3 hii3
          rcases third_Kc hp hk2 hX hF hR hP hc (i := 2) (by omega) hout with
            ⟨i2, hi2, hii2, h2⟩ | h
          · obtain rfl := pred 2 i2 hi2 hii2
            simp only [show (0 + 3) % 4 = 3 by rfl, show (3 + 3) % 4 = 2 by rfl,
              show (2 + 3) % 4 = 1 by rfl, hw'] at h0 h3 h2
            have : G.e (x 1) = G.e (x 0) := by rw [← h2, ← h3, ← h0, n3]
            exact absurd (hX 1 0 (by omega) (by omega) (Or.inl (G.e.injective this)))
              (by omega)
          · exact side 2 (by omega) h
        · exact side 3 (by omega) h
      · exact side 0 (by omega) h
  · have side : ∀ i < 4, (∃ j < 4, G.f.SameCycle (x j) (G.n (x i))) →
        RAdj G x 0 2 ∨ RAdj G x 1 3 := by
      rintro i hi ⟨j, hj, h⟩
      exact node_chord hp hc hn hi (Nat.mod_lt _ (by omega)) hj (Perm.SameCycle.refl _ _)
        (by rw [← f_e']; exact (hR i hi).symm.trans (sc_f _)) h
    rcases third_K hp hk2 hX hF hR hP hc (i := 0) (by omega) hin with h0 | h
    · rcases third_K hp hk2 hX hF hR hP hc (i := 1) (by omega) hin with h1 | h
      · rcases third_K hp hk2 hX hF hR hP hc (i := 2) (by omega) hin with h2 | h
        · have : x 3 = x 0 := by
            have := n3 (x 0)
            simp only [show (0 + 1) % 4 = 1 by rfl, show (1 + 1) % 4 = 2 by rfl,
              show (2 + 1) % 4 = 3 by rfl] at h0 h1 h2
            rw [h0, h1, h2] at this; exact this
          exact absurd (hX 3 0 (by omega) (by omega) (Or.inl this)) (by omega)
        · exact side 2 (by omega) h
      · exact side 1 (by omega) h
    · exact side 0 (by omega) h

end FCT.Map
