import FCT.Riordan.Eqs

/-! # The ring equations at every ring size, II: how many functions satisfy them

The three equations say that a function is invariant under the rotations of space. Reading the letters in the basis `E H F` of the
`2 × 2` matrices of trace zero, such a function is known from its values on the words of Riordan paths. -/

namespace FCT.Riordan
open Finset

set_option linter.unusedSectionVars false
section general
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

/-- Change of basis in every letter. -/
def bc (C : J → I → ℚ) : (List I → ℚ) → List J → ℚ
  | f, [] => f []
  | f, j :: v => ∑ i, C j i * bc C (fun t => f (i :: t)) v

/-- Apply `X` to one letter, in all places. -/
def der (X : I → I → ℚ) : (List I → ℚ) → List I → ℚ
  | _, [] => 0
  | f, i :: w => ∑ k, X i k * f (k :: w) + der X (fun t => f (i :: t)) w

theorem bc_add (C : J → I → ℚ) (f g : List I → ℚ) (v : List J) : bc C (fun t => f t + g t) v = bc C f v + bc C g v := by
  induction v generalizing f g with
  | nil => rfl
  | cons j v ih => simp only [bc]; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [ih]; ring

theorem bc_smul (C : J → I → ℚ) (r : ℚ) (f : List I → ℚ) (v : List J) : bc C (fun t => r * f t) v = r * bc C f v := by
  induction v generalizing f with
  | nil => rfl
  | cons j v ih => simp only [bc]; rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [ih]; ring

theorem bc_lin {K : Type*} (S : Finset K) (C : J → I → ℚ) (r : K → ℚ) (f : K → List I → ℚ) (v : List J) :
    bc C (fun t => ∑ k ∈ S, r k * f k t) v = ∑ k ∈ S, r k * bc C (f k) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using bc_smul C 0 (fun _ => 0) v
  | insert a S h ih => simp only [sum_insert h, bc_add, bc_smul, ih]

theorem der_add (X : I → I → ℚ) (f g : List I → ℚ) (v : List I) : der X (fun t => f t + g t) v = der X f v + der X g v := by
  induction v generalizing f g with
  | nil => simp [der]
  | cons j v ih => simp only [der]; rw [ih]; simp only [mul_add, sum_add_distrib]; ring

theorem der_smul (X : I → I → ℚ) (r : ℚ) (f : List I → ℚ) (v : List I) : der X (fun t => r * f t) v = r * der X f v := by
  induction v generalizing f with
  | nil => simp [der]
  | cons j v ih => simp only [der]; rw [ih, mul_add, mul_sum]; congr 1; exact sum_congr rfl fun i _ => by ring

theorem der_lin {K : Type*} (S : Finset K) (X : I → I → ℚ) (r : K → ℚ) (f : K → List I → ℚ) (v : List I) :
    der X (fun t => ∑ k ∈ S, r k * f k t) v = ∑ k ∈ S, r k * der X (f k) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using der_smul X 0 (fun _ => 0) v
  | insert a S h ih => simp only [sum_insert h, der_add, der_smul, ih]

theorem der_comb (X Y : I → I → ℚ) (r s : ℚ) (f : List I → ℚ) (v : List I) :
    der (fun i k => r * X i k + s * Y i k) f v = r * der X f v + s * der Y f v := by
  induction v generalizing f with
  | nil => simp [der]
  | cons j v ih => simp only [der, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]; rw [ih]; ring

/-- Change of basis and operators. -/
theorem bc_der (C : J → I → ℚ) (X : I → I → ℚ) (X' : J → J → ℚ) (h : ∀ j k, ∑ i, C j i * X i k = ∑ l, X' j l * C l k)
    (f : List I → ℚ) (v : List J) : bc C (der X f) v = der X' (bc C f) v := by
  induction v generalizing f with
  | nil => rfl
  | cons j v ih =>
    simp only [bc, der]
    simp only [bc_add, bc_lin, ih, der_lin, mul_add, sum_add_distrib]
    congr 1
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm, sum_comm (s := (univ : Finset J))]
    exact sum_congr rfl fun k _ => by rw [← sum_mul, h, sum_mul]

theorem bc_bc (C : J → I → ℚ) (D : L → J → ℚ) (f : List I → ℚ) (v : List L) :
    bc D (bc C f) v = bc (fun l i => ∑ j, D l j * C j i) f v := by
  induction v generalizing f with
  | nil => rfl
  | cons l v ih =>
    simp only [bc, bc_lin, ih, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

/-- The commutator of two operators. -/
theorem der_der (X Y Z : I → I → ℚ) (h : ∀ i k, Z i k = ∑ l, X i l * Y l k - ∑ l, Y i l * X l k) (f : List I → ℚ) (v : List I) :
    der X (der Y f) v = der Y (der X f) v + der Z f v := by
  induction v generalizing f with
  | nil => simp [der]
  | cons j v ih =>
    simp only [der, der_add, der_lin, ih, h, mul_add, sum_add_distrib, sub_mul, sum_sub_distrib]
    have e : ∀ X Y : I → I → ℚ, ∑ k, X j k * ∑ l, Y k l * f (l :: v) = ∑ l, (∑ k, X j k * Y k l) * f (l :: v) := fun X Y => by
      simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
    rw [e, e]; ring

end general

/-! ## Highest weights -/

/-- Steps of a path: `0` up, `1` level, `2` down. As letters: `E`, `H`, `F`. -/
abbrev Step := Fin 3

def eX : Step → Step → ℚ := ![![0, 0, 0], ![-2, 0, 0], ![0, 1, 0]]
def fX : Step → Step → ℚ := ![![0, -1, 0], ![0, 0, 2], ![0, 0, 0]]
def zX : Step → Step → ℚ := ![![-2, 0, 0], ![0, 0, 0], ![0, 0, 2]]

/-- Ups minus downs. -/
def wt (v : List Step) : ℤ := (v.map fun i => 1 - (i.val : ℤ)).sum

/-- Nothing but words of length `n` and weight `W`. -/
def Sp (n : ℕ) (W : ℤ) (M : List Step → ℚ) : Prop := ∀ v, M v ≠ 0 → v.length = n ∧ wt v = W

theorem wt_le (v : List Step) : wt v ≤ v.length := by
  induction v with
  | nil => simp [wt]
  | cons i v ih => simp only [wt, List.map_cons, List.sum_cons, List.length_cons] at *; push_cast; omega

theorem der_z (M : List Step → ℚ) (v : List Step) : der zX M v = -2 * wt v * M v := by
  induction v generalizing M with
  | nil => simp [der, wt]
  | cons i v ih =>
    rw [der, ih]
    have : wt (i :: v) = 1 - i.val + wt v := by simp [wt]
    rw [this]
    fin_cases i <;> simp [zX, Fin.sum_univ_three] <;> ring

theorem ef : ∀ i k, zX i k = ∑ l, eX i l * fX l k - ∑ l, fX i l * eX l k := by
  intro i k; fin_cases i <;> fin_cases k <;> simp [zX, eX, fX, Fin.sum_univ_three]

theorem sp_f {n : ℕ} {W : ℤ} {M : List Step → ℚ} (h : Sp n W M) : Sp n (W + 1) (der fX M) := by
  intro v
  induction v generalizing n W M with
  | nil => intro h; exact absurd rfl h
  | cons i v ih =>
    intro hv
    rw [der] at hv
    by_cases h0 : der fX (fun t => M (i :: t)) v = 0
    · rw [h0, add_zero] at hv
      obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hv
      obtain ⟨h1, h2⟩ := h _ (right_ne_zero_of_mul hk)
      refine ⟨by simpa using h1, ?_⟩
      have h3 := left_ne_zero_of_mul hk
      simp only [wt, List.map_cons, List.sum_cons] at h2 ⊢
      fin_cases i <;> fin_cases k <;> simp [fX] at h3 h2 ⊢ <;> omega
    · obtain ⟨n, rfl⟩ | rfl : (∃ k, n = k + 1) ∨ n = 0 := by rcases n with - | n; exacts [.inr rfl, .inl ⟨n, rfl⟩]
      · have h' : Sp n (W - (1 - i.val)) fun t => M (i :: t) := fun t ht => by
          obtain ⟨h1, h2⟩ := h _ ht
          simp only [wt, List.map_cons, List.sum_cons, List.length_cons] at h1 h2 ⊢
          omega
        obtain ⟨h1, h2⟩ := ih h' h0
        simp only [wt, List.map_cons, List.sum_cons, List.length_cons] at h1 h2 ⊢
        omega
      · refine absurd ?_ h0
        rw [show (fun t => M (i :: t)) = fun _ => 0 * (0 : ℚ) from funext fun t => ?_, der_smul, zero_mul]
        by_contra ht
        rw [zero_mul] at ht
        simpa using (h _ ht).1

/-- A function of positive weight on which `f e` acts as a number `≤ 0` vanishes. -/
theorem hw_aux {n : ℕ} (j : ℕ) : ∀ {W : ℤ} {M : List Step → ℚ} {β : ℚ}, (n : ℤ) + 1 ≤ W + j → 1 ≤ W → β ≤ 0 → Sp n W M →
    (∀ v, der fX (der eX M) v = β * M v) → ∀ v, M v = 0 := by
  induction j with
  | zero =>
    intro W M β hj hW hb h H v
    by_contra hv
    obtain ⟨h1, h2⟩ := h v hv
    have := wt_le v
    push_cast at hj; omega
  | succ j ih =>
    intro W M β hj hW hb h H
    have h1 : ∀ v, der eX (der fX M) v = (β - 2 * W) * M v := fun v => by
      rw [der_der eX fX zX ef, H, der_z]
      by_cases hv : M v = 0
      · simp [hv]
      · rw [(h v hv).2]; ring
    have h2 := ih (W := W + 1) (M := der fX M) (β := β - 2 * W) (by push_cast at hj ⊢; omega) (by omega) (by
      have : (1 : ℚ) ≤ W := by exact_mod_cast hW
      linarith) (sp_f h) (fun v => by rw [show der eX (der fX M) = fun v => (β - 2 * W) * M v from funext h1, der_smul])
    intro v
    have h3 := h1 v
    rw [show der fX M = fun _ => 0 * (0 : ℚ) from funext fun v => by rw [h2 v, zero_mul], der_smul, zero_mul] at h3
    rcases mul_eq_zero.1 h3.symm with h4 | h4
    · have : (1 : ℚ) ≤ W := by exact_mod_cast hW
      linarith
    · exact h4

theorem hw {n : ℕ} {W : ℤ} {M : List Step → ℚ} (hW : 1 ≤ W) (h : Sp n W M) (H : ∀ v, der eX M v = 0) (v : List Step) : M v = 0 :=
  hw_aux (n + 1) (β := 0) (by push_cast; omega) hW le_rfl h (fun v => by
    rw [show der eX M = fun _ => 0 * (0 : ℚ) from funext fun v => by rw [H v, zero_mul], der_smul]; ring) v

theorem hw0 {n : ℕ} {M : List Step → ℚ} (h : Sp n 0 M) (H : ∀ v, der eX M v = 0) (v : List Step) : der fX M v = 0 := by
  refine hw (W := 1) le_rfl (sp_f h) (fun v => ?_) v
  rw [der_der eX fX zX ef, der_z, show der eX M = fun _ => 0 * (0 : ℚ) from funext fun v => by rw [H v, zero_mul], der_smul]
  by_cases hv : M v = 0
  · simp [hv]
  · rw [(h v hv).2]; simp

/-! ## Riordan paths -/

/-- The path `v` from height `h` ends at `0`, stays `≥ 0` and has no level step at height `0`. -/
def ok : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, 0 :: v => ok (h + 1) v
  | 0, 1 :: _ => False
  | h + 1, 1 :: v => ok (h + 1) v
  | 0, 2 :: _ => False
  | h + 1, 2 :: v => ok h v

/-- **Known from the values on paths.** -/
theorem path_zero (n : ℕ) : ∀ {h : ℕ} {M : List Step → ℚ}, Sp n (-h) M → (∀ v, der eX M v = 0) → (∀ v, ok h v → M v = 0) → ∀ v, M v = 0 := by
  induction n with
  | zero =>
    intro h M hM _ H v
    by_contra hv
    obtain ⟨h1, h2⟩ := hM v hv
    obtain rfl := List.length_eq_zero_iff.1 h1
    exact hv (H [] (by simp [wt] at h2; simp [ok, h2]))
  | succ n ih =>
    intro h M hM He H
    have sub : ∀ (i : Step) (W : ℤ), -(h : ℤ) - (1 - i.val) = W → Sp n W fun t => M (i :: t) := fun i W hW t ht => by
      obtain ⟨h1, h2⟩ := hM _ ht
      simp only [wt, List.map_cons, List.sum_cons, List.length_cons] at h1 h2 ⊢
      omega
    have e0 : ∀ v, der eX (fun t => M (0 :: t)) v = 0 := fun v => by simpa [der, eX, Fin.sum_univ_three] using He (0 :: v)
    have e1 : ∀ v, -2 * M (0 :: v) + der eX (fun t => M (1 :: t)) v = 0 := fun v => by simpa [der, eX, Fin.sum_univ_three] using He (1 :: v)
    have e2 : ∀ v, M (1 :: v) + der eX (fun t => M (2 :: t)) v = 0 := fun v => by simpa [der, eX, Fin.sum_univ_three] using He (2 :: v)
    have z0 := ih (h := h + 1) (sub 0 _ (by push_cast; simp; ring)) e0 fun v hv => H _ (by simpa [ok] using hv)
    have e1' : ∀ v, der eX (fun t => M (1 :: t)) v = 0 := fun v => by simpa [z0 v] using e1 v
    have z1 : ∀ v, M (1 :: v) = 0 := by
      rcases h with - | h
      · intro v
        have := hw0 hM He (0 :: v)
        rw [der, show (fun t => M (0 :: t)) = fun _ => 0 * (0 : ℚ) from funext fun v => by rw [z0 v, zero_mul], der_smul] at this
        simpa [fX, Fin.sum_univ_three] using this
      · exact ih (h := h + 1) (sub 1 _ (by push_cast; simp)) e1' fun v hv => H _ (by simpa [ok] using hv)
    have e2' : ∀ v, der eX (fun t => M (2 :: t)) v = 0 := fun v => by simpa [z1 v] using e2 v
    have z2 : ∀ v, M (2 :: v) = 0 := by
      rcases h with - | h
      · exact hw (W := 1) le_rfl (sub 2 _ (by simp)) e2'
      · exact ih (h := h) (sub 2 _ (by push_cast; simp)) e2' fun v hv => H _ (by simpa [ok] using hv)
    intro v
    cases v with
    | nil => by_contra hv; simpa using (hM _ hv).1
    | cons i v => fin_cases i; exacts [z0 v, z1 v, z2 v]

end FCT.Riordan
