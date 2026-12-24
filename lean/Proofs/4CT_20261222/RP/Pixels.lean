module

public import RP.Compact
public import RP.GridZ
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic

@[expose] public section

/-!
# Rectangle chains and pixel walks

* `reach_of_connected`: in an open region that is connected in Gonthier's sense, any two
  points are joined by a chain of points, each consecutive pair lying in a common open
  rectangle inside the region.
* Pixels at scale `N`: `Sq N P` is the closed square `[i/N, (i+1)/N] × [j/N, (j+1)/N]`,
  `pix N z` the pixel of a point. `walk_of_reach`: a rectangle chain inside `r` becomes, at
  every fine enough scale, a walk of side-adjacent pixels whose closed squares lie in `r`.
* Bookkeeping: a common bound for finitely many "fine enough" conditions, and a pixel box
  containing a walk.
-/

namespace RP

open Classical

/-! ### Rectangle chains -/

/-- `y` and `y'` lie in a common open rectangle inside `r`. -/
def RStep (r : Region) (y y' : Point) : Prop :=
  ∃ u : Rectangle, inRectangle u y ∧ inRectangle u y' ∧ Subregion (inRectangle u) r

abbrev Reach (r : Region) := Relation.ReflTransGen (RStep r)

theorem reach_of_connected {r : Region} (ho : Open r) (hc : Connected r) {x y : Point}
    (hx : r x) (hy : r y) : Reach r x y := by
  by_contra hxy
  let U : Region := fun z => ∃ u : Rectangle, inRectangle u z ∧ Subregion (inRectangle u) r ∧
    ∃ w, inRectangle u w ∧ Reach r x w
  let V : Region := fun z => ∃ u : Rectangle, inRectangle u z ∧ Subregion (inRectangle u) r ∧
    ∃ w, inRectangle u w ∧ ¬ Reach r x w
  have hU : Open U := fun z ⟨u, hz, hsub, w, hw, hr⟩ =>
    ⟨u, hz, fun z' hz' => ⟨u, hz', hsub, w, hw, hr⟩⟩
  have hV : Open V := fun z ⟨u, hz, hsub, w, hw, hr⟩ =>
    ⟨u, hz, fun z' hz' => ⟨u, hz', hsub, w, hw, hr⟩⟩
  have hcov : Subregion r (union U V) := by
    intro z hz
    obtain ⟨u, hu, hsub⟩ := ho z hz
    by_cases h : Reach r x z
    · exact Or.inl ⟨u, hu, hsub, z, hu, h⟩
    · exact Or.inr ⟨u, hu, hsub, z, hu, h⟩
  have hUr : Meet U r := by
    obtain ⟨u, hu, hsub⟩ := ho x hx
    exact ⟨x, ⟨u, hu, hsub, x, hu, Relation.ReflTransGen.refl⟩, hx⟩
  have hVr : Meet V r := by
    obtain ⟨u, hu, hsub⟩ := ho y hy
    exact ⟨y, ⟨u, hu, hsub, y, hu, hxy⟩, hy⟩
  obtain ⟨z, ⟨u1, h1, s1, w1, hw1, r1⟩, ⟨u2, h2, s2, w2, hw2, r2⟩⟩ := hc U V hU hV hcov hUr hVr
  exact r2 ((r1.tail ⟨u1, hw1, h1, s1⟩).tail ⟨u2, h2, hw2, s2⟩)

/-! ### Pixels -/

/-- The closed pixel square `[i/N, (i+1)/N] × [j/N, (j+1)/N]`. -/
def Sq (N : ℕ) (P : ℤ × ℤ) : Region := fun y =>
  (P.1 : ℝ) ≤ N * y.1 ∧ N * y.1 ≤ P.1 + 1 ∧ (P.2 : ℝ) ≤ N * y.2 ∧ N * y.2 ≤ P.2 + 1

/-- The closed square of `P` lies in `r`. -/
def Inside (N : ℕ) (r : Region) (P : ℤ × ℤ) : Prop := ∀ y, Sq N P y → r y

/-- The pixel of a point. -/
noncomputable def pix (N : ℕ) (z : Point) : ℤ × ℤ := (⌊(N : ℝ) * z.1⌋, ⌊(N : ℝ) * z.2⌋)

theorem inside_mono {N : ℕ} {r r' : Region} (h : Subregion r r') {P : ℤ × ℤ} (hP : Inside N r P) :
    Inside N r' P := fun y hy => h y (hP y hy)

/-- The pixel lies strictly inside the rectangle (integer form). -/
def IR (N : ℕ) (u : Rectangle) (P : ℤ × ℤ) : Prop :=
  u.hspan.lo * N < P.1 ∧ (P.1 : ℝ) + 1 < u.hspan.hi * N ∧
  u.vspan.lo * N < P.2 ∧ (P.2 : ℝ) + 1 < u.vspan.hi * N

theorem inside_of_IR {N : ℕ} (hN : 0 < N) {u : Rectangle} {P : ℤ × ℤ} (h : IR N u P) :
    Inside N (inRectangle u) P := by
  intro y hy
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨s1, s2, s3, s4⟩ := hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · by_contra hc; push Not at hc; nlinarith
  · by_contra hc; push Not at hc; nlinarith
  · by_contra hc; push Not at hc; nlinarith
  · by_contra hc; push Not at hc; nlinarith

theorem IR_of_inside {N : ℕ} (hN : 0 < N) {u : Rectangle} {P : ℤ × ℤ}
    (h : Inside N (inRectangle u) P) : IR N u P := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : (N : ℝ) * ((P.1 : ℝ) / N) = P.1 := by field_simp
  have e2 : (N : ℝ) * ((P.2 : ℝ) / N) = P.2 := by field_simp
  have e3 : (N : ℝ) * (((P.1 : ℝ) + 1) / N) = P.1 + 1 := by field_simp
  have e4 : (N : ℝ) * (((P.2 : ℝ) + 1) / N) = P.2 + 1 := by field_simp
  have c1 := h ((P.1 : ℝ) / N, (P.2 : ℝ) / N) (by
    simp only [Sq, e1, e2]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> linarith)
  have c2 := h (((P.1 : ℝ) + 1) / N, ((P.2 : ℝ) + 1) / N) (by
    simp only [Sq, e3, e4]; refine ⟨?_, le_rfl, ?_, le_rfl⟩ <;> linarith)
  obtain ⟨⟨a1, -⟩, ⟨a3, -⟩⟩ := c1
  obtain ⟨⟨-, b2⟩, ⟨-, b4⟩⟩ := c2
  simp only at a1 a3 b2 b4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [lt_div_iff₀ hN'] at a1
  · rwa [div_lt_iff₀ hN'] at b2
  · rwa [lt_div_iff₀ hN'] at a3
  · rwa [div_lt_iff₀ hN'] at b4

/-- At every fine enough scale the pixel of a point of an open rectangle lies inside it. -/
theorem inside_rect {u : Rectangle} {z : Point} (hz : inRectangle u z) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N ≥ N0, Inside N (inRectangle u) (pix N z) := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hz
  set ε := min (min (z.1 - u.hspan.lo) (u.hspan.hi - z.1)) (min (z.2 - u.vspan.lo) (u.vspan.hi - z.2))
  have hε : 0 < ε := by simp only [ε, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
  have hN0p : (0 : ℝ) < N0 := lt_trans (by positivity) hN0
  have hN0n : 0 < N0 := by exact_mod_cast hN0p
  refine ⟨N0, hN0n, fun N hN => inside_of_IR (by omega) ?_⟩
  have hNr : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le hN0p hNr
  have hNε : 1 < N * ε := by
    have := (div_lt_iff₀ hε).1 hN0
    nlinarith
  have e1 : ε ≤ z.1 - u.hspan.lo := le_trans (min_le_left _ _) (min_le_left _ _)
  have e2 : ε ≤ u.hspan.hi - z.1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have e3 : ε ≤ z.2 - u.vspan.lo := le_trans (min_le_right _ _) (min_le_left _ _)
  have e4 : ε ≤ u.vspan.hi - z.2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have f1 := Int.floor_le ((N : ℝ) * z.1)
  have f2 := Int.lt_floor_add_one ((N : ℝ) * z.1)
  have f3 := Int.floor_le ((N : ℝ) * z.2)
  have f4 := Int.lt_floor_add_one ((N : ℝ) * z.2)
  simp only [IR, pix]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ### Staircases inside a rectangle -/

theorem IR_between {N : ℕ} {u : Rectangle} {P Q R : ℤ × ℤ} (hP : IR N u P) (hQ : IR N u Q)
    (h1 : (P.1 ≤ R.1 ∧ R.1 ≤ Q.1) ∨ (Q.1 ≤ R.1 ∧ R.1 ≤ P.1))
    (h2 : (P.2 ≤ R.2 ∧ R.2 ≤ Q.2) ∨ (Q.2 ≤ R.2 ∧ R.2 ≤ P.2)) :
    IR N u R := by
  obtain ⟨p1, p2, p3, p4⟩ := hP
  obtain ⟨q1, q2, q3, q4⟩ := hQ
  have c : ∀ a b c : ℤ, a ≤ b → (a : ℝ) ≤ b := fun a b _ h => by exact_mod_cast h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> have := c _ _ 0 a <;> linarith
  · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> have := c _ _ 0 b <;> linarith
  · rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> have := c _ _ 0 a <;> linarith
  · rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> have := c _ _ 0 b <;> linarith

/-- A walk of side-adjacent pixels, each satisfying `S`. -/
abbrev PWalk (S : ℤ × ℤ → Prop) := Relation.ReflTransGen (fun A B => ZAdj A B ∧ S A ∧ S B)

theorem pwalk_mono {S S' : ℤ × ℤ → Prop} (h : ∀ P, S P → S' P) {P Q : ℤ × ℤ} (w : PWalk S P Q) :
    PWalk S' P Q :=
  Relation.ReflTransGen.mono (fun A B hAB => ⟨hAB.1, h A hAB.2.1, h B hAB.2.2⟩) _ _ w

theorem pwalk_symm {S : ℤ × ℤ → Prop} {P Q : ℤ × ℤ} (w : PWalk S P Q) : PWalk S Q P := by
  induction w with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head ⟨zadj_symm hst.1, hst.2.2, hst.2.1⟩ ih

theorem stair {N : ℕ} {u : Rectangle} {P Q : ℤ × ℤ} (hP : IR N u P) (hQ : IR N u Q) :
    PWalk (IR N u) P Q := by
  -- horizontal then vertical
  have horiz : ∀ (k : ℕ) (A : ℤ × ℤ), IR N u A → A.2 = P.2 →
      ((P.1 ≤ A.1 ∧ A.1 ≤ Q.1) ∨ (Q.1 ≤ A.1 ∧ A.1 ≤ P.1)) → (Q.1 - A.1 = k ∨ A.1 - Q.1 = k) →
      PWalk (IR N u) A (Q.1, P.2) := by
    intro k
    induction k with
    | zero =>
      intro A _ h2 _ hk
      have : A = (Q.1, P.2) := by ext <;> simp <;> omega
      rw [this]
    | succ k ih =>
      intro A hA h2 h3 hk
      have go : ∀ B : ℤ × ℤ, B.2 = A.2 → (B.1 = A.1 + 1 ∨ B.1 + 1 = A.1) →
          ((P.1 ≤ B.1 ∧ B.1 ≤ Q.1) ∨ (Q.1 ≤ B.1 ∧ B.1 ≤ P.1)) → (Q.1 - B.1 = k ∨ B.1 - Q.1 = k) →
          PWalk (IR N u) A (Q.1, P.2) := by
        intro B hb2 hb1 hbt hbk
        have hB : IR N u B := IR_between hP hQ hbt (by omega)
        have hAB : ZAdj A B := by unfold ZAdj; omega
        exact Relation.ReflTransGen.head ⟨hAB, hA, hB⟩ (ih B hB (by omega) hbt hbk)
      by_cases hlt : A.1 < Q.1
      · exact go (A.1 + 1, A.2) rfl (by simp) (by simp; omega) (by simp; omega)
      · exact go (A.1 - 1, A.2) rfl (by simp) (by simp; omega) (by simp; omega)
  have vert : ∀ (k : ℕ) (A : ℤ × ℤ), IR N u A → A.1 = Q.1 →
      ((P.2 ≤ A.2 ∧ A.2 ≤ Q.2) ∨ (Q.2 ≤ A.2 ∧ A.2 ≤ P.2)) → (Q.2 - A.2 = k ∨ A.2 - Q.2 = k) →
      PWalk (IR N u) A Q := by
    intro k
    induction k with
    | zero =>
      intro A _ h1 _ hk
      have : A = Q := by ext <;> omega
      rw [this]
    | succ k ih =>
      intro A hA h1 h3 hk
      have go : ∀ B : ℤ × ℤ, B.1 = A.1 → (B.2 = A.2 + 1 ∨ B.2 + 1 = A.2) →
          ((P.2 ≤ B.2 ∧ B.2 ≤ Q.2) ∨ (Q.2 ≤ B.2 ∧ B.2 ≤ P.2)) → (Q.2 - B.2 = k ∨ B.2 - Q.2 = k) →
          PWalk (IR N u) A Q := by
        intro B hb1 hb2 hbt hbk
        have hB : IR N u B := IR_between hP hQ (by omega) hbt
        have hAB : ZAdj A B := by unfold ZAdj; omega
        exact Relation.ReflTransGen.head ⟨hAB, hA, hB⟩ (ih B hB (by omega) hbt hbk)
      by_cases hlt : A.2 < Q.2
      · exact go (A.1, A.2 + 1) rfl (by simp) (by simp; omega) (by simp; omega)
      · exact go (A.1, A.2 - 1) rfl (by simp) (by simp; omega) (by simp; omega)
  have hC : IR N u (Q.1, P.2) := IR_between hP hQ (by simp; omega) (by simp; omega)
  have k1 : Q.1 - P.1 = ((Q.1 - P.1).natAbs : ℤ) ∨ P.1 - Q.1 = ((Q.1 - P.1).natAbs : ℤ) := by omega
  have k2 : Q.2 - P.2 = ((Q.2 - P.2).natAbs : ℤ) ∨ P.2 - Q.2 = ((Q.2 - P.2).natAbs : ℤ) := by omega
  exact (horiz _ P hP rfl (by omega) k1).trans (vert _ _ hC rfl (by simp; omega) k2)

/-! ### From rectangle chains to pixel walks -/

theorem walk_of_reach {r : Region} {x y : Point} (h : Reach r x y) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N ≥ N0, PWalk (Inside N r) (pix N x) (pix N y) := by
  induction h with
  | refl => exact ⟨1, one_pos, fun N _ => Relation.ReflTransGen.refl⟩
  | tail _ hst ih =>
    rename_i y y'
    obtain ⟨N0, hN0, hw⟩ := ih
    obtain ⟨u, hy, hy', hsub⟩ := hst
    obtain ⟨N1, hN1, h1⟩ := inside_rect hy
    obtain ⟨N2, hN2, h2⟩ := inside_rect hy'
    refine ⟨max N0 (max N1 N2), by omega, fun N hN => ?_⟩
    have hNp : 0 < N := by omega
    refine (hw N (by omega)).trans ?_
    have s := stair (IR_of_inside hNp (h1 N (by omega))) (IR_of_inside hNp (h2 N (by omega)))
    exact pwalk_mono (fun P hP => inside_mono hsub (inside_of_IR hNp hP)) s

/-- At every fine enough scale, the pixel of a point of an open region lies inside it. -/
theorem inside_open {r : Region} (ho : Open r) {z : Point} (hz : r z) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N ≥ N0, Inside N r (pix N z) := by
  obtain ⟨u, hu, hsub⟩ := ho z hz
  obtain ⟨N0, hN0, h⟩ := inside_rect hu
  exact ⟨N0, hN0, fun N hN => inside_mono hsub (h N hN)⟩

/-! ### Bookkeeping -/

/-- A common bound for finitely many conditions that hold from some point on. -/
theorem exists_bound {P : ℕ → ℕ → Prop} : ∀ (n : ℕ), (∀ i < n, ∃ N0, ∀ N ≥ N0, P i N) →
    ∃ N0, ∀ N ≥ N0, ∀ i < n, P i N
  | 0, _ => ⟨0, fun _ _ i hi => absurd hi (by omega)⟩
  | n + 1, h => by
    obtain ⟨A, hA⟩ := exists_bound n (fun i hi => h i (by omega))
    obtain ⟨B, hB⟩ := h n (by omega)
    refine ⟨max A B, fun N hN i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hA N (by omega) i hi
    · exact hB N (by omega)

/-- A walk lies in some pixel box, and in every bigger one. -/
theorem pwalk_box {S : ℤ × ℤ → Prop} {P Q : ℤ × ℤ} (w : PWalk S P Q) :
    ∃ M0, ∀ M ≥ M0, InBox M P ∧ PWalk (fun A => S A ∧ InBox M A) P Q := by
  induction w with
  | refl =>
    refine ⟨max P.1.natAbs P.2.natAbs, fun M hM => ⟨?_, Relation.ReflTransGen.refl⟩⟩
    simp only [InBox]; omega
  | @tail B C _ hst ih =>
    obtain ⟨M0, hM⟩ := ih
    refine ⟨max M0 (max (max B.1.natAbs B.2.natAbs) (max C.1.natAbs C.2.natAbs)),
      fun M hM' => ⟨(hM M (by omega)).1, (hM M (by omega)).2.tail ⟨hst.1, ⟨hst.2.1, ?_⟩, hst.2.2, ?_⟩⟩⟩
    · simp only [InBox]; omega
    · simp only [InBox]; omega

end RP
