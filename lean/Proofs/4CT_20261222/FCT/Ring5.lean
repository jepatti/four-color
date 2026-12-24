module

public import FCT.Rings
public import FCT.RingCut5

@[expose] public section

/-!
# Rings of five faces in a minimal counterexample

`pent_ring`: a ring of five distinct faces has a chord, or one of its sides consists of one
whole face that meets all five ring nodes on that side. Uses `ring_birkhoff5`.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function Relation

universe u

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D} {x : ℕ → D}

/-- A chord of a ring of five faces: two non-consecutive ring faces share an edge. -/
def Chord5 (G : Map D) (x : ℕ → D) : Prop :=
  RAdj G x 0 2 ∨ RAdj G x 0 3 ∨ RAdj G x 1 3 ∨ RAdj G x 1 4 ∨ RAdj G x 2 4

omit [DecidableEq D] in
/-- Three ring faces of a 5-ring meeting at a node give a chord. -/
theorem node_chord5 (hp : G.Plain) (hc : G.Cubic) (hn : G.NoPinch) {y : D} {a b c : ℕ}
    (ha : a < 5) (hb : b < 5) (hc' : c < 5) (h1 : G.f.SameCycle (x a) y)
    (h2 : G.f.SameCycle (x b) (G.n.symm y)) (h3 : G.f.SameCycle (x c) (G.n y)) :
    Chord5 G x := by
  have hab : a ≠ b := fun h => by subst h; exact nopinch' hn y (h1.symm.trans h2)
  have hac : a ≠ c := fun h => by subst h; exact hn y (h1.symm.trans h3)
  have hbc : b ≠ c := fun h => by
    subst h; exact hn (G.n y) (by rw [nn_eq hc]; exact h3.symm.trans h2)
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
  have s1 := e1.symm hp
  have s2 := e2.symm hp
  have s3 := e3.symm hp
  unfold Chord5
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
    | tauto

section Third

variable (hp : G.Plain) {k : ℕ} (hk2 : 2 ≤ k)
  (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
  (hF : ∀ i j, i < k → j < k → G.f.SameCycle (x i) (x j) → i = j)
  (hR : ∀ i, i < k → G.f.SameCycle (G.e (x i)) (x ((i + 1) % k)))
  (hP : G.Planar)

include hp hk2 hX hF hR hP in
/-- At the `K`-end of a ring edge: the ring turns, or the third face is a ring face, or it is a
whole face of `K`. -/
theorem third_K3 (hc : G.Cubic) {i : ℕ} (hi : i < k) :
    G.n.symm (x i) = x ((i + 1) % k) ∨ (∃ j < k, G.f.SameCycle (x j) (G.n (x i))) ∨
      ∃ z, (∀ m, G.Inner (ringSide G x k) ((⇑G.f)^[m] z)) ∧ G.f.SameCycle z (G.n (x i)) := by
  classical
  have hk : 0 < k := by omega
  have hfe : G.f (G.e (G.f (G.e (x i)))) = G.n (x i) := by rw [f_e', f_e', ninv2 hc]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hw : ¬ G.InX x k (G.f (G.e (x i))) := by
    intro hw
    rw [f_e'] at hw
    have hs : G.f.SameCycle (x ((i + 1) % k)) (G.n.symm (x i)) := by
      rw [← f_e']; exact (hR i hi).symm.trans (sc_f _)
    rcases bad_face' hF hR hi hw hs with h | h
    · exact h1 h
    · have hfix : IsFixedPt G.f (G.e (x i)) := by
        show G.f (G.e (x i)) = G.e (x i); rw [f_e']; exact h
      have h3 := (hR i hi).eq_of_left hfix
      exact succ_mod_ne hk2 hi (hX _ _ (Nat.mod_lt _ hk) hi (Or.inr h3.symm))
  have hz : ∀ j < k, ¬ G.f.SameCycle (x j) (G.e (G.f (G.e (x i)))) := by
    intro j hj h
    exact h2 j hj (h.trans (by rw [← hfe]; exact sc_f _))
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have hK : ringSide G x k (G.f (G.e (x i))) := by
    have := cutF_f hp hX k le_rfl (x i); rw [ite_eq_left ⟨i, hi, Or.inl rfl⟩] at this
    have h1 : (cutF G x k).Conn (x i) (G.f (G.e (x i))) := by
      rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    exact hS.trans (hS.symm h1) (side_x hp hX hF hR hi)
  have hK2 := (side_e hp hX hw).2 hK
  rcases face_side hp hX (nonring hk2 hR hz) with h | h
  · exact h3 _ h (by rw [← hfe]; exact sc_f _)
  · exact (h 0).1 hK2

include hp hk2 hX hF hR hP in
/-- At the `Kᶜ`-end of a ring edge: the ring turns, or the third face is a ring face, or it is
a whole face of `Kᶜ`. -/
theorem third_Kc3 (hc : G.Cubic) {i : ℕ} (hi : i < k) :
    (∃ i' < k, (i' + 1) % k = i ∧ G.f (x i) = G.e (x i')) ∨
      (∃ j < k, G.f.SameCycle (x j) (G.n (G.e (x i)))) ∨
      ∃ z, (∀ m, G.Inner (Kc (ringSide G x k)) ((⇑G.f)^[m] z)) ∧
        G.f.SameCycle z (G.n (G.e (x i))) := by
  classical
  have hk : 0 < k := by omega
  have hw' : G.f (x i) = G.n.symm (G.e (x i)) := by rw [← f_e', (hp _).1]
  have hfe : G.f (G.e (G.f (x i))) = G.n (G.e (x i)) := by rw [f_e', hw', ninv2 hc]
  obtain ⟨i', hi', hii⟩ := pred_mod_ex hk hi
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hw : ¬ G.InX x k (G.f (x i)) := by
    intro hw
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
  have hz : ∀ j < k, ¬ G.f.SameCycle (x j) (G.e (G.f (x i))) := by
    intro j hj h
    exact h2 j hj (h.trans (by rw [← hfe]; exact sc_f _))
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have hK : ¬ ringSide G x k (G.f (x i)) := by
    have := cutF_f hp hX k le_rfl (G.e (x i))
    rw [ite_eq_left ⟨i, hi, Or.inr rfl⟩, (hp _).1] at this
    have h1 : (cutF G x k).Conn (G.e (x i)) (G.f (x i)) := by
      rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    exact fun h => side_ex hp hk2 hX hF hR hP hi (hS.trans h1 h)
  have hK2 : ¬ ringSide G x k (G.e (G.f (x i))) := fun h => hK ((side_e hp hX hw).1 h)
  rcases face_side hp hX (nonring hk2 hR hz) with h | h
  · exact absurd (h 0).1 hK2
  · exact h3 _ h (by rw [← hfe]; exact sc_f _)

end Third

/-- **Rings of five faces.** In a face-minimal counterexample, a ring of five distinct faces has
a chord, or on one of its sides all five ring nodes meet one whole face of that side. -/
theorem pent_ring (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable)
    (hX : ∀ i j, i < 5 → j < 5 → (x i = x j ∨ x i = G.e (x j)) → i = j)
    (hF : ∀ i j, i < 5 → j < 5 → G.f.SameCycle (x i) (x j) → i = j)
    (hR : ∀ i, i < 5 → G.f.SameCycle (G.e (x i)) (x ((i + 1) % 5))) :
    Chord5 G x ∨
      (∃ w, (∀ m, G.Inner (ringSide G x 5) ((⇑G.f)^[m] w)) ∧
        ∀ i < 5, G.f.SameCycle w (G.n (x i))) ∨
      (∃ w, (∀ m, G.Inner (Kc (ringSide G x 5)) ((⇑G.f)^[m] w)) ∧
        ∀ i < 5, G.f.SameCycle w (G.n (G.e (x i)))) := by
  have hk2 : 2 ≤ 5 := by omega
  by_cases hch : Chord5 G x
  · exact Or.inl hch
  have hw' : ∀ i, G.f (x i) = G.n.symm (G.e (x i)) := fun i => by rw [← f_e', (hp _).1]
  -- the K side
  have sK : ∀ i < 5, ∃ z, (∀ m, G.Inner (ringSide G x 5) ((⇑G.f)^[m] z)) ∧
      G.f.SameCycle z (G.n (x i)) := by
    intro i hi
    have hb1 : G.f.SameCycle (x ((i + 1) % 5)) (G.n.symm (x i)) := by
      rw [← f_e']; exact (hR i hi).symm.trans (sc_f _)
    rcases third_K3 hp hk2 hX hF hR hP hc hi with h | ⟨j, hj, h⟩ | h
    · refine absurd (node_chord5 hp hc hn (y := x i) hi (Nat.mod_lt _ (by omega))
        (Nat.mod_lt (i + 2) (by omega)) (Perm.SameCycle.refl _ _) hb1 ?_) hch
      have : G.n (x i) = G.n.symm (x ((i + 1) % 5)) := by
        rw [← h, ninv2 hc]
      rw [this, ← f_e']
      have := (hR _ (Nat.mod_lt (i + 1) (by omega))).symm.trans (sc_f _)
      rwa [show ((i + 1) % 5 + 1) % 5 = (i + 2) % 5 by omega] at this
    · exact absurd (node_chord5 hp hc hn (y := x i) hi (Nat.mod_lt _ (by omega)) hj
        (Perm.SameCycle.refl _ _) hb1 h) hch
    · exact h
  -- the Kᶜ side
  have sKc : ∀ i < 5, ∃ z, (∀ m, G.Inner (Kc (ringSide G x 5)) ((⇑G.f)^[m] z)) ∧
      G.f.SameCycle z (G.n (G.e (x i))) := by
    intro i hi
    have hb1 : G.f.SameCycle (x ((i + 1) % 5)) (G.e (x i)) := (hR i hi).symm
    have hb2 : G.f.SameCycle (x i) (G.n.symm (G.e (x i))) := by rw [← hw']; exact sc_f _
    rcases third_Kc3 hp hk2 hX hF hR hP hc hi with ⟨i', hi', hii, h⟩ | ⟨j, hj, h⟩ | h
    · refine absurd (node_chord5 hp hc hn (y := G.e (x i)) (Nat.mod_lt _ (by omega)) hi hi'
        hb1 hb2 ?_) hch
      have : G.n (G.e (x i)) = G.f (x i') := by
        rw [hw', ← h, hw', ninv2 hc]
      rw [this]; exact sc_f _
    · exact absurd (node_chord5 hp hc hn (y := G.e (x i)) (Nat.mod_lt _ (by omega)) hi hj
        hb1 hb2 h) hch
    · exact h
  by_cases hin : ∃ z₁ z₂, ¬ G.f.SameCycle z₁ z₂ ∧ (∀ i, G.Inner (ringSide G x 5) ((⇑G.f)^[i] z₁)) ∧
      ∀ i, G.Inner (ringSide G x 5) ((⇑G.f)^[i] z₂)
  · by_cases hout : ∃ z₁ z₂, ¬ G.f.SameCycle z₁ z₂ ∧
        (∀ i, G.Inner (Kc (ringSide G x 5)) ((⇑G.f)^[i] z₁)) ∧
        ∀ i, G.Inner (Kc (ringSide G x 5)) ((⇑G.f)^[i] z₂)
    · exact absurd (ring_birkhoff5 hp hk2 hX hF hR hP hb hmin rfl hin hout) hnc
    · right; right
      obtain ⟨w, hw, h0⟩ := sKc 0 (by omega)
      refine ⟨w, hw, fun i hi => ?_⟩
      obtain ⟨z, hz, hzi⟩ := sKc i hi
      by_contra hne
      exact hout ⟨w, z, fun h => hne (h.trans hzi), hw, hz⟩
  · right; left
    obtain ⟨w, hw, h0⟩ := sK 0 (by omega)
    refine ⟨w, hw, fun i hi => ?_⟩
    obtain ⟨z, hz, hzi⟩ := sK i hi
    by_contra hne
    exact hin ⟨w, z, fun h => hne (h.trans hzi), hw, hz⟩

end FCT.Map
