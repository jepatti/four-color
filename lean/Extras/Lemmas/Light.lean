module

public import Lemmas.Discharge

@[expose] public section

/-!
# Pentagons next to small faces

Three classical theorems on planar cubic maps in which every face has at least five sides (dually, planar triangulations whose
vertices have degree at least 5):

* `wernicke` (1904): some pentagon touches a pentagon or a hexagon;
* `franklin` (1922): some pentagon touches two faces with at most six sides;
* `light_triangle`: the three faces at some vertex have at most 18 sides in all (after Lebesgue and Kotzig; the sharp bound is 17).

There is one proof for all three. Each pentagon gives the same amount to every neighbor with seven or more sides, and `exists_pos_charge`
gives a face that ends with a positive charge. If the theorem fails, no face can: that is arithmetic in the sizes `B 0, B 1, …` of its
neighbors.
-/

namespace Light

open Equiv Function Finset FCT FCT.Map

variable {D : Type*} {G : Map D}

/-- the size of the neighbor across the side `i` of the face of `x` -/
noncomputable def nbr (G : Map D) (x : D) (i : ℕ) : ℕ := G.faceSize (G.e (G.f^[i] x))

/-- what comes in across a side of a face of size `a`, from a neighbor of size `b` -/
def give (c : ℤ) (a b : ℕ) : ℤ := if 7 ≤ a ∧ b = 5 then c else if a = 5 ∧ 7 ≤ b then -c else 0

theorem f_e_f_e (hp : G.Plain) (hc : G.Cubic) (y : D) : G.f (G.e (G.f (G.e (G.f y)))) = G.e y := by
  have hn : ∀ z, G.n (G.f z) = G.e z := fun z => by simpa [(hp z).1] using G.nfe (G.e z)
  apply G.n.injective
  apply G.n.injective
  rw [hn, (hp _).1, hn, (hp _).1]
  have := hc (G.f y)
  rw [hn] at this
  exact this.symm

variable [Fintype D] [DecidableEq D]

theorem size_f (x : D) : G.faceSize (G.f x) = G.faceSize x := per_iter G.f x 1

theorem size_iter (x : D) (i : ℕ) : G.faceSize (G.f^[i] x) = G.faceSize x := per_iter G.f x i

theorem nbr_per (x : D) (i : ℕ) : nbr G x (i + G.faceSize x) = nbr G x i := by
  rw [nbr, iterate_add_apply, show G.f^[G.faceSize x] x = x from iterate_minimalPeriod, nbr]

/-- across a side of the neighbor lies the face itself, and the sides before and after it lead to the neighbors on the left and right -/
theorem nbr_nbr (hp : G.Plain) (hc : G.Cubic) (x : D) (i : ℕ) :
    let u := G.e (G.f (G.e (G.f^[i + 2] x)))
    G.faceSize u = nbr G x (i + 1) ∧ nbr G u 0 = nbr G x (i + 2) ∧ nbr G u 1 = G.faceSize x ∧ nbr G u 2 = nbr G x i := by
  have h : ∀ j, G.f (G.e (G.f (G.e (G.f^[j + 1] x)))) = G.e (G.f^[j] x) := fun j => by
    rw [iterate_succ_apply']; exact f_e_f_e hp hc _
  have h1 := h (i + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nbr, ← h1, size_f]
  · simp only [nbr, iterate_zero, id, (hp _).1, size_f]
  · rw [nbr, iterate_one, h1, (hp _).1, size_iter]
  · rw [nbr, iterate_succ_apply', iterate_one, h1, nbr, ← h i, size_f]

variable [Nonempty D]

/-- **The common step.** Some face of size `a` with neighbors `B 0, B 1, …` ends with a positive charge. -/
theorem exists_face (hG : CubicMap G) (h5 : ∀ x, 5 ≤ G.faceSize x) {k : ℤ} (hk : 0 < k) (c : ℤ) :
    ∃ x, 0 < k * (60 - 10 * (G.faceSize x : ℤ)) + ∑ i ∈ range (G.faceSize x), give c (G.faceSize x) (nbr G x i) := by
  obtain ⟨x, hx⟩ := exists_pos_charge hG hk (fun x => give c (G.faceSize x) (G.faceSize (G.e x))) fun x => by
    have := h5 x
    simp only [give, (hG.plain x).1]
    split_ifs <;> omega
  refine ⟨x, ?_⟩
  simpa only [charge, size_iter, nbr] using hx

theorem give_le {c : ℤ} (hc : 0 ≤ c) (a b : ℕ) : give c a b ≤ c := by unfold give; split_ifs <;> omega

theorem give_five (c : ℤ) (b : ℕ) : (7 ≤ b → give c 5 b = -c) ∧ (b < 7 → give c 5 b = 0) := by
  constructor <;> intro h <;> simp [give, h]

theorem give_big {c : ℤ} (hc : 0 ≤ c) {a : ℕ} (ha : 7 ≤ a) (b : ℕ) : give c a b ≤ c ∧ (b ≠ 5 → give c a b ≤ 0) := by
  refine ⟨give_le hc _ _, fun _ => ?_⟩
  simp only [give]; split_ifs <;> omega

/-- a face of size 8 or more stays at or below zero when it gets at most `10 k / 4` from each neighbor -/
theorem large {k c : ℤ} (hc : 0 ≤ c) (hk : 4 * c ≤ 10 * k) {a : ℕ} (ha : 8 ≤ a) (B : ℕ → ℕ) :
    k * (60 - 10 * (a : ℤ)) + ∑ i ∈ range a, give c a (B i) ≤ 0 := by
  have h := sum_le_card_nsmul (range a) (fun i => give c a (B i)) c fun i _ => give_le hc _ _
  rw [card_range, nsmul_eq_mul] at h
  have : (8 : ℤ) ≤ a := by exact_mod_cast ha
  nlinarith

theorem hexagon {k c : ℤ} (B : ℕ → ℕ) : k * (60 - 10 * ((6 : ℕ) : ℤ)) + ∑ i ∈ range 6, give c 6 (B i) = 0 := by
  simp [give]

/-- **Wernicke 1904.** -/
theorem wernicke (hG : CubicMap G) (h5 : ∀ x, 5 ≤ G.faceSize x) :
    ∃ x, G.faceSize x = 5 ∧ (G.faceSize (G.e x) = 5 ∨ G.faceSize (G.e x) = 6) := by
  by_contra! H
  obtain ⟨x, hx⟩ := exists_face hG h5 one_pos 2
  have hB : ∀ i, 5 ≤ nbr G x i := fun i => h5 _
  have ha := h5 x
  obtain h | h | h | h : G.faceSize x = 5 ∨ G.faceSize x = 6 ∨ G.faceSize x = 7 ∨ 8 ≤ G.faceSize x := by omega
  · have hp : ∀ i, 7 ≤ nbr G x i := fun i => by
      have h1 := H (G.f^[i] x) ((size_iter x i).trans h)
      have h2 := hB i
      unfold nbr at h2 ⊢
      omega
    have := hp 0; have := hp 1; have := hp 2; have := hp 3; have := hp 4
    rw [h] at hx
    generalize nbr G x = B at *
    have g := give_five 2
    have := g (B 0); have := g (B 1); have := g (B 2); have := g (B 3); have := g (B 4)
    simp only [sum_range_succ, sum_range_zero] at hx
    norm_num at *
    omega
  · rw [h, hexagon] at hx; exact hx.false
  · have hp : ∀ i, nbr G x (i + 1) = 5 → nbr G x (i + 2) ≠ 5 := fun i h1 h2 => by
      obtain ⟨u1, u2, -⟩ := nbr_nbr hG.plain hG.cubic x i
      exact (H _ (u1.trans h1)).1 (u2.trans h2)
    have := hp 0; have := hp 1; have := hp 2; have := hp 3; have := hp 4
    rw [h] at hx
    generalize nbr G x = B at *
    have g := give_big (c := 2) (by norm_num) (show 7 ≤ 7 by norm_num)
    have := g (B 0); have := g (B 1); have := g (B 2); have := g (B 3); have := g (B 4); have := g (B 5); have := g (B 6)
    simp only [sum_range_succ, sum_range_zero] at hx
    norm_num at *
    omega
  · exact absurd hx (large (by norm_num) (by norm_num) h _).not_gt

/-- **Franklin 1922.** The two sides of the pentagon are `x` and the `k`-th side after it. -/
theorem franklin (hG : CubicMap G) (h5 : ∀ x, 5 ≤ G.faceSize x) :
    ∃ x k, G.faceSize x = 5 ∧ 0 < k ∧ k < 5 ∧ G.faceSize (G.e x) ≤ 6 ∧ G.faceSize (G.e (G.f^[k] x)) ≤ 6 := by
  by_contra! H
  obtain ⟨x, hx⟩ := exists_face hG h5 two_pos 5
  have ha := h5 x
  obtain h | h | h | h : G.faceSize x = 5 ∨ G.faceSize x = 6 ∨ G.faceSize x = 7 ∨ 8 ≤ G.faceSize x := by omega
  · have hp : ∀ i k, 0 < k → k < 5 → nbr G x i ≤ 6 → 7 ≤ nbr G x (k + i) := fun i k h0 h1 h2 => by
      have := H (G.f^[i] x) k ((size_iter x i).trans h) h0 h1 h2
      rw [← iterate_add_apply] at this
      exact this
    have hT : ∀ i k, 0 < k → k < 5 → give 5 5 (nbr G x i) ≤ -5 ∨ give 5 5 (nbr G x (k + i)) ≤ -5 := fun i k h0 h1 => by
      by_cases h2 : nbr G x i ≤ 6
      · exact .inr ((give_five 5 _).1 (hp i k h0 h1 h2)).le
      · exact .inl ((give_five 5 _).1 (by omega)).le
    have g : ∀ b, give 5 5 b ≤ 0 := fun b => by unfold give; split_ifs <;> omega
    have := g (nbr G x 0); have := g (nbr G x 1); have := g (nbr G x 2); have := g (nbr G x 3); have := g (nbr G x 4)
    have := hT 0 1; have := hT 0 2; have := hT 0 3; have := hT 0 4; have := hT 1 1; have := hT 1 2; have := hT 1 3
    have := hT 2 1; have := hT 2 2; have := hT 3 1
    rw [h] at hx
    simp only [sum_range_succ, sum_range_zero] at hx
    norm_num at *
    omega
  · rw [h, hexagon] at hx; exact hx.false
  · have hp : ∀ i, nbr G x i = 5 → nbr G x (i + 1) = 5 → nbr G x (i + 2) ≠ 5 := fun i h0 h1 h2 => by
      obtain ⟨u1, u2, -, u3⟩ := nbr_nbr hG.plain hG.cubic x i
      have := H _ 2 (u1.trans h1) two_pos (by norm_num) (by change nbr G _ 0 ≤ 6; omega)
      change 6 < nbr G _ 2 at this
      omega
    have w0 := nbr_per (G := G) x 0; have w1 := nbr_per (G := G) x 1
    rw [h] at hx w0 w1
    have hT : ∀ i, give 5 7 (nbr G x i) ≤ 0 ∨ give 5 7 (nbr G x (i + 1)) ≤ 0 ∨ give 5 7 (nbr G x (i + 2)) ≤ 0 := fun i => by
      have g := fun i => (give_big (c := 5) (by norm_num) (show 7 ≤ 7 by norm_num) (nbr G x i)).2
      by_cases h0 : nbr G x i = 5
      · by_cases h1 : nbr G x (i + 1) = 5
        · exact .inr (.inr (g _ (hp i h0 h1)))
        · exact .inr (.inl (g _ h1))
      · exact .inl (g _ h0)
    have := hT 0; have := hT 1; have := hT 2; have := hT 3; have := hT 4
    have h5 := hT 5; have h6 := hT 6
    rw [w0] at h5; rw [w0, w1] at h6
    have g := fun i => give_le (c := 5) (by norm_num) 7 (nbr G x i)
    have := g 0; have := g 1; have := g 2; have := g 3; have := g 4; have := g 5; have := g 6
    simp only [sum_range_succ, sum_range_zero] at hx
    norm_num at *
    omega
  · exact absurd hx (large (by norm_num) (by norm_num) h _).not_gt

/-- **Light triangle.** The three faces at the vertex between the sides `x` and `f x` of a face have at most 18 sides in all. -/
theorem light_triangle (hG : CubicMap G) (h5 : ∀ x, 5 ≤ G.faceSize x) :
    ∃ x, G.faceSize x + G.faceSize (G.e x) + G.faceSize (G.e (G.f x)) ≤ 18 := by
  by_contra! H
  obtain ⟨x, hx⟩ := exists_face hG h5 three_pos 10
  have ha := h5 x
  have hp : ∀ i, 18 < G.faceSize x + nbr G x i + nbr G x (i + 1) := fun i => by
    have := H (G.f^[i] x)
    rwa [size_iter, ← iterate_succ_apply' G.f] at this
  have w := nbr_per (G := G) x 0
  obtain h | h | h | h | h : G.faceSize x = 5 ∨ G.faceSize x = 6 ∨ G.faceSize x = 7 ∨ G.faceSize x = 8 ∨ 9 ≤ G.faceSize x := by omega
  · rw [h] at hx w hp
    have := hp 0; have := hp 1; have := hp 2; have := hp 3; have := hp 4
    generalize nbr G x = B at *
    have g := give_five 10
    have := g (B 0); have := g (B 1); have := g (B 2); have := g (B 3); have := g (B 4)
    simp only [sum_range_succ, sum_range_zero] at hx
    norm_num at *
    omega
  · rw [h, hexagon] at hx; exact hx.false
  · rw [h] at hx w hp
    have := hp 0; have := hp 1; have := hp 2; have := hp 3; have := hp 4; have := hp 5; have := hp 6
    generalize nbr G x = B at *
    have g := give_big (c := 10) (by norm_num) (show 7 ≤ 7 by norm_num)
    have := g (B 0); have := g (B 1); have := g (B 2); have := g (B 3); have := g (B 4); have := g (B 5); have := g (B 6)
    simp only [sum_range_succ, sum_range_zero] at hx
    norm_num at *
    omega
  · rw [h] at hx hp
    have := hp 0; have := hp 2; have := hp 4; have := hp 6
    generalize nbr G x = B at *
    have g := give_big (c := 10) (by norm_num) (show 7 ≤ 8 by norm_num)
    have := g (B 0); have := g (B 1); have := g (B 2); have := g (B 3); have := g (B 4); have := g (B 5); have := g (B 6); have := g (B 7)
    simp only [sum_range_succ, sum_range_zero] at hx
    norm_num at *
    omega
  · have h' := sum_le_card_nsmul (range (G.faceSize x)) (fun i => give 10 (G.faceSize x) (nbr G x i)) 10
      fun i _ => give_le (by norm_num) _ _
    rw [card_range, nsmul_eq_mul] at h'
    have : (9 : ℤ) ≤ G.faceSize x := by exact_mod_cast h
    linarith

end Light
