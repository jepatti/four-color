module

public import FCT.Ring5
public import FCT.Pinch
public import FranklinWheel.Defs

@[expose] public section

/-!
# Short face rings, stated with face adjacency

Wrappers of `tri_node`, `quad_chord` and `pent_ring` for faces given by darts `y i` that are
pairwise different faces with `y i` adjacent to `y (i + 1)` round the ring.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function

universe u

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D}

/-- Face `F` is one of the three faces at the node of `z`. -/
def AtNode (G : Map D) (z F : D) : Prop :=
  G.SameFace F z ∨ G.SameFace F (G.n z) ∨ G.SameFace F (G.n⁻¹ z)

theorem cubic_ne (hp : G.Plain) (hb : G.Bridgeless) (y : D) : G.n y ≠ y := by
  intro h
  have h1 : G.n (G.f (G.e y)) = y := G.nfe y
  have h2 : G.f (G.e y) = y := G.n.injective (h1.trans h.symm)
  apply hb (G.e y)
  rw [(hp y).1]
  exact ⟨1, by simp [h2]⟩

/-- The ring of darts behind a ring of adjacent faces. -/
theorem ringOf (hp : G.Plain) {k : ℕ} (hk : 3 ≤ k) (y : ℕ → D)
    (hF : ∀ i j, i < k → j < k → G.SameFace (y i) (y j) → i = j)
    (hA : ∀ i, i < k → G.Adj (y i) (y ((i + 1) % k))) :
    ∃ x : ℕ → D, (∀ i, i < k → G.SameFace (y i) (x i)) ∧
      (∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j) ∧
      (∀ i j, i < k → j < k → G.f.SameCycle (x i) (x j) → i = j) ∧
      (∀ i, i < k → G.f.SameCycle (G.e (x i)) (x ((i + 1) % k))) := by
  classical
  let z : ℕ → D := fun i => if h : i < k then Classical.choose (hA i h) else y i
  have hz1 : ∀ i, i < k → G.SameFace (y i) (z i) := fun i hi => by
    simp only [z, dite_eq_left hi]; exact (Classical.choose_spec (hA i hi)).1
  have hz2 : ∀ i, i < k → G.SameFace (y ((i + 1) % k)) (G.e (z i)) := fun i hi => by
    simp only [z, dite_eq_left hi]; exact (Classical.choose_spec (hA i hi)).2
  have md : ∀ i, i < k → (i + 1) % k < k := fun i _ => Nat.mod_lt _ (by omega)
  have mv : ∀ i, i < k → (i + 1) % k = if i + 1 = k then 0 else i + 1 := by
    intro i hi; split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hF' : ∀ i j, i < k → j < k → G.f.SameCycle (z i) (z j) → i = j := fun i j hi hj h =>
    hF i j hi hj ((hz1 i hi).trans (h.trans (hz1 j hj).symm))
  refine ⟨z, hz1, ?_, hF', ?_⟩
  · intro i j hi hj h
    rcases h with h | h
    · exact hF' i j hi hj (by rw [h])
    · -- `z i = e (z j)`: then `i = j + 1` and `j = i + 1` round the ring
      have a1 := hF i ((j + 1) % k) hi (md j hj) ((hz1 i hi).trans (by rw [h]; exact (hz2 j hj).symm))
      have h' : G.e (z i) = z j := by rw [h, (hp _).1]
      have a2 := hF j ((i + 1) % k) hj (md i hi) ((hz1 j hj).trans (by rw [← h']; exact (hz2 i hi).symm))
      rw [mv j hj] at a1; rw [mv i hi] at a2
      split_ifs at a1 a2 <;> omega
  · intro i hi
    exact (hz2 i hi).symm.trans (hz1 _ (md i hi))

theorem radj_adj {x y : ℕ → D} {k : ℕ} (hyx : ∀ i, i < k → G.SameFace (y i) (x i)) {p q : ℕ}
    (hpk : p < k) (hqk : q < k) (h : RAdj G x p q) : G.Adj (y p) (y q) := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨d, (hyx p hpk).trans h1, (hyx q hqk).trans h2⟩

variable (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow) (hc : G.Cubic)
  (hn : G.NoPinch) (hnc : ¬ G.FourColorable)
include hp hP hb hmin hc hn hnc

/-- **Three mutually adjacent faces meet at a node.** -/
theorem tri3_wheel (y : ℕ → D) (hF : ∀ i j, i < 3 → j < 3 → G.SameFace (y i) (y j) → i = j)
    (hA : ∀ i, i < 3 → G.Adj (y i) (y ((i + 1) % 3))) :
    ∃ z, ∀ i, i < 3 → G.AtNode z (y i) := by
  obtain ⟨x, hyx, hX, hF', hR⟩ := ringOf hp (by omega) y hF hA
  obtain ⟨z, hz⟩ := tri_node hp hP hb hmin hc hn hnc hX hF' hR
  exact ⟨z, fun i hi => by
    rcases hz i hi with h | h | h
    · exact Or.inl ((hyx i hi).trans h)
    · exact Or.inr (Or.inl ((hyx i hi).trans h))
    · exact Or.inr (Or.inr ((hyx i hi).trans h))⟩

/-- **A ring of four faces has a chord.** -/
theorem quad4_wheel (y : ℕ → D) (hF : ∀ i j, i < 4 → j < 4 → G.SameFace (y i) (y j) → i = j)
    (hA : ∀ i, i < 4 → G.Adj (y i) (y ((i + 1) % 4))) :
    G.Adj (y 0) (y 2) ∨ G.Adj (y 1) (y 3) := by
  obtain ⟨x, hyx, hX, hF', hR⟩ := ringOf hp (by omega) y hF hA
  rcases quad_chord hp hP hb hmin hc hn hnc hX hF' hR with h | h
  · exact Or.inl (radj_adj hyx (by omega) (by omega) h)
  · exact Or.inr (radj_adj hyx (by omega) (by omega) h)

/-- **A ring of five faces has a chord, or one face is adjacent to all five.** -/
theorem pent5 (y : ℕ → D) (hF : ∀ i j, i < 5 → j < 5 → G.SameFace (y i) (y j) → i = j)
    (hA : ∀ i, i < 5 → G.Adj (y i) (y ((i + 1) % 5))) :
    (G.Adj (y 0) (y 2) ∨ G.Adj (y 0) (y 3) ∨ G.Adj (y 1) (y 3) ∨ G.Adj (y 1) (y 4) ∨
      G.Adj (y 2) (y 4)) ∨
    ∃ w, ∀ i, i < 5 → ¬ G.SameFace w (y i) ∧ G.Adj w (y i) := by
  obtain ⟨x, hyx, hX, hF', hR⟩ := ringOf hp (by omega) y hF hA
  have ra := fun {p q : ℕ} (hpk : p < 5) (hqk : q < 5) (h : RAdj G x p q) =>
    radj_adj (G := G) hyx hpk hqk h
  have nf : ∀ z, G.f (G.e (G.n z)) = z := fun z => by rw [f_e']; simp
  rcases pent_ring hp hP hb hmin hc hn hnc hX hF' hR with h | ⟨w, -, hw⟩ | ⟨w, -, hw⟩
  · left
    rcases h with h | h | h | h | h
    · exact Or.inl (ra (by omega) (by omega) h)
    · exact Or.inr (Or.inl (ra (by omega) (by omega) h))
    · exact Or.inr (Or.inr (Or.inl (ra (by omega) (by omega) h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (ra (by omega) (by omega) h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (ra (by omega) (by omega) h))))
  · -- `w` meets the node of every `x i`
    right
    refine ⟨w, fun i hi => ⟨fun hs => ?_, ?_⟩⟩
    · exact hn (x i) ((hyx i hi).symm.trans (hs.symm.trans (hw i hi)))
    · refine ⟨G.n (x i), hw i hi, (hyx i hi).trans ?_⟩
      have := nf (x i)
      exact Perm.SameCycle.symm ⟨1, by simpa using this⟩
  · right
    -- here `w` meets the node of every `e (x i)`, on the face of `x (i + 1)`
    have hm : ∀ i, i < 5 → ∃ j, j < 5 ∧ (j + 1) % 5 = i := by
      intro i hi
      exact ⟨if i = 0 then 4 else i - 1, by split_ifs <;> omega, by split_ifs <;> omega⟩
    refine ⟨w, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := hm i hi
    have hy : G.SameFace (y ((j + 1) % 5)) (G.e (x j)) :=
      (hyx _ (Nat.mod_lt _ (by omega))).trans (hR j hj).symm
    refine ⟨fun hs => ?_, ?_⟩
    · exact hn (G.e (x j)) (hy.symm.trans (hs.symm.trans (hw j hj)))
    · refine ⟨G.n (G.e (x j)), hw j hj, hy.trans ?_⟩
      have := nf (G.e (x j))
      exact Perm.SameCycle.symm ⟨1, by simpa using this⟩

end FCT.Map
