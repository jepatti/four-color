import FCT.Riordan.Inv
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The ring equations at every ring size, III: colors as `2 × 2` matrices -/

namespace FCT.Riordan
open Finset Matrix

abbrev M2 (R : Type) := Matrix (Fin 2) (Fin 2) R

/-- The four colors as matrices; the product of two is the sum of the colors up to sign. -/
def mz (y : K) : M2 ℤ :=
  if y = 0 then !![1, 0; 0, 1] else if y = (1, 0) then !![1, 0; 0, -1] else if y = (0, 1) then !![0, 1; 1, 0] else !![0, 1; -1, 0]

/-- The sign of a product. -/
def om (x y : K) : ℤ := (mz x * mz y * (mz (x + y))ᵀ) 0 0

theorem mz_mul : ∀ x y : K, mz x * mz y = om x y • mz (x + y) := by decide
theorem om_sq : ∀ x y : K, om x y * om x y = 1 := by decide
theorem mz_comm : ∀ y c : K, (y = 0 ∨ y = c) → mz y * mz c = mz c * mz y := by decide
theorem mz_anti : ∀ y c : K, c ≠ 0 → ¬ (y = 0 ∨ y = c) → mz y * mz c = -(mz c * mz y) := by decide
theorem mz_zero : mz 0 = 1 := by decide

def pr (w : List K) : M2 ℤ := (w.map mz).prod

theorem pr_eq (w : List K) : ∃ e : ℤ, e * e = 1 ∧ pr w = e • mz w.sum := by
  induction w with
  | nil => exact ⟨1, by decide, by simp [pr, mz_zero]⟩
  | cons y w ih =>
    obtain ⟨e, he, h⟩ := ih
    refine ⟨e * om y w.sum, ?_, ?_⟩
    · linear_combination (om y w.sum * om y w.sum) * he + om_sq y w.sum
    · rw [pr, List.map_cons, List.prod_cons, ← pr, h, Matrix.mul_smul, mz_mul, smul_smul, List.sum_cons]

/-- The sign of a closed word. -/
def sg (w : List K) : ℚ := (pr w 0 0 : ℤ)

theorem sg_ne {w : List K} (h : w.sum = 0) : sg w ≠ 0 := by
  obtain ⟨e, he, h1⟩ := pr_eq w
  rw [sg, h1, h, mz_zero]
  have : e ≠ 0 := by rintro rfl; simp at he
  simpa using this

/-- Multiplication by `c`, on the letters that change. -/
def xX (c y z : K) : ℚ := if y = 0 ∨ y = c ∨ z ≠ y + c then 0 else (om c y : ℚ)

/-- **The ring equation is invariance under a rotation.** -/
theorem der_rot {c : K} (hc : c ≠ 0) (P : M2 ℤ) (f : Fn) (w : List K) :
    der (xX c) (fun t => (((P * pr t) 0 0 : ℤ) : ℚ) * f t) w = (((P * mz c * pr w) 0 0 : ℤ) : ℚ) * rot c f w := by
  induction w generalizing P f with
  | nil => simp [der, rot]
  | cons y w ih =>
    have e : ∀ t, pr (y :: t) = mz y * pr t := fun t => by simp [pr]
    have e' : ∀ (z : K) (t : List K), pr (z :: t) = mz z * pr t := fun z t => by simp [pr]
    rw [der, rot]
    simp only [e, ← Matrix.mul_assoc]
    rw [ih (P * mz y) fun t => f (y :: t)]
    by_cases h : y = 0 ∨ y = c
    · rw [ite_eq_left h, sum_eq_zero, zero_add]
      · rw [Matrix.mul_assoc P, mz_comm y c h, ← Matrix.mul_assoc]
      · intro z _; rw [xX, ite_eq_left (by tauto), zero_mul]
    · rw [ite_eq_right h, sum_eq_single (y + c)]
      · rw [xX, ite_eq_right (by tauto), Matrix.mul_assoc P (mz y) (mz c), mz_anti y c hc h, e' (y + c), ← Matrix.mul_assoc,
          Matrix.mul_assoc P (mz c) (mz y), mz_mul c y, add_comm c y]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_apply, Matrix.smul_apply]
        push_cast [zsmul_eq_mul, smul_eq_mul]
        ring
      · intro z _ hz; rw [xX, ite_eq_left (by tauto), zero_mul]
      · intro h; exact absurd (mem_univ _) h

/-! ## The basis `E H F` -/

/-- `E = (b + c) / 2`, `H = a`, `F = (b - c) / 2`. -/
def cE (i : Step) (y : K) : ℚ :=
  if i = 0 then (if y = (0, 1) ∨ y = (1, 1) then 1 / 2 else 0) else if i = 1 then (if y = (1, 0) then 1 else 0) else
    if y = (0, 1) then 1 / 2 else if y = (1, 1) then -1 / 2 else 0

def cI (y : K) (i : Step) : ℚ :=
  if y = (1, 0) then (if i = 1 then 1 else 0) else if y = (0, 1) then (if i = 1 then 0 else 1) else
    if y = (1, 1) then (if i = 0 then 1 else if i = 1 then 0 else -1) else 0

theorem sumK (g : K → ℚ) : ∑ y, g y = g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1) := by
  rw [Fintype.sum_prod_type]
  have : ∀ g : ZMod 2 → ℚ, ∑ x, g x = g 0 + g 1 := fun g => Fin.sum_univ_two g
  rw [this, this, this]; ring

theorem allK {p : K → Prop} (h0 : p (0, 0)) (h1 : p (0, 1)) (h2 : p (1, 0)) (h3 : p (1, 1)) : ∀ y, p y := by
  have key : ∀ y : K, y = (0, 0) ∨ y = (0, 1) ∨ y = (1, 0) ∨ y = (1, 1) := by decide
  intro y; rcases key y with rfl | rfl | rfl | rfl <;> assumption

/-- Values of `xX`. -/
def xZ (c y z : K) : ℤ := if y = 0 ∨ y = c ∨ z ≠ y + c then 0 else om c y
theorem xX_eq (c y z : K) : xX c y z = xZ c y z := by rw [xX, xZ]; split_ifs <;> simp

def cEz (i : Step) (y : K) : ℤ :=
  if i = 0 then (if y = (0, 1) ∨ y = (1, 1) then 1 else 0) else if i = 1 then (if y = (1, 0) then 2 else 0) else
    if y = (0, 1) then 1 else if y = (1, 1) then -1 else 0
theorem cE_eq (i : Step) (y : K) : cE i y = cEz i y / 2 := by rw [cE, cEz]; split_ifs <;> simp

def eZ : Step → Step → ℤ := ![![0, 0, 0], ![-2, 0, 0], ![0, 1, 0]]
def zZ : Step → Step → ℤ := ![![-2, 0, 0], ![0, 0, 0], ![0, 0, 2]]
theorem eX_eq (i k : Step) : eX i k = eZ i k := by fin_cases i <;> fin_cases k <;> simp [eX, eZ]
theorem zX_eq (i k : Step) : zX i k = zZ i k := by fin_cases i <;> fin_cases k <;> simp [zX, zZ]

theorem ce_e (j : Step) (k : K) : ∑ i, cE j i * (1 * xX (0, 1) i k + 1 * xX (1, 1) i k) = ∑ l, eX j l * cE l k := by
  have h : ∀ (j : Step) (k : K), ∑ i, cEz j i * (xZ (0, 1) i k + xZ (1, 1) i k) = ∑ l, eZ j l * cEz l k := by decide
  have h := congrArg (fun x : ℤ => (x : ℚ) / 2) (h j k)
  push_cast at h
  simp only [cE_eq, xX_eq, eX_eq, one_mul]
  rw [sum_div, sum_div] at h
  convert h using 1 <;> exact sum_congr rfl fun i _ => by ring

theorem ce_z (j : Step) (k : K) : ∑ i, cE j i * (-2 * xX (1, 0) i k + 0 * xX (1, 0) i k) = ∑ l, zX j l * cE l k := by
  have h : ∀ (j : Step) (k : K), ∑ i, cEz j i * (-2 * xZ (1, 0) i k) = ∑ l, zZ j l * cEz l k := by decide
  have h := congrArg (fun x : ℤ => (x : ℚ) / 2) (h j k)
  push_cast at h
  simp only [cE_eq, xX_eq, zX_eq, zero_mul, add_zero]
  rw [sum_div, sum_div] at h
  convert h using 1 <;> exact sum_congr rfl fun i _ => by ring

theorem ci_ce (x y : K) : ∑ j, cI x j * cE j y = if x = 0 then 0 else if x = y then 1 else 0 := by
  revert x y
  refine allK ?_ ?_ ?_ ?_ <;> refine allK ?_ ?_ ?_ ?_ <;> simp [cI, cE, Fin.sum_univ_three] <;> norm_num

/-! ## Functions that satisfy the ring equations -/

/-- **The solutions of the ring equations** for walks of length `n`. -/
def Sol (n : ℕ) : Submodule ℚ Fn where
  carrier := {f | Sup n 0 f ∧ ∀ c, c ≠ 0 → ∀ w, rot c f w = 0}
  add_mem' := by
    rintro f g ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun w hw => ?_, fun c hc w => ?_⟩
    · by_cases h : f w = 0
      · exact h3 w fun h' => hw (by simp [h, h'])
      · exact h1 w h
    · have := rot_add c f g w; rw [h2 c hc, h4 c hc, add_zero] at this; exact this
  zero_mem' := ⟨fun w hw => absurd rfl hw, fun c _ w => rot_zero c w⟩
  smul_mem' := by
    rintro r f ⟨h1, h2⟩
    refine ⟨fun w hw => h1 w fun h => hw (by simp [h]), fun c hc w => ?_⟩
    have := rot_smul c r f w; rw [h2 c hc, mul_zero] at this; exact this

/-- The function read in the basis `E H F`. -/
def rd (f : Fn) : List Step → ℚ := bc cE fun t => sg t * f t

theorem rd_der {n : ℕ} {f : Fn} (h : f ∈ Sol n) {c : K} (hc : c ≠ 0) (w : List K) : der (xX c) (fun t => sg t * f t) w = 0 := by
  have := der_rot hc 1 f w
  rw [h.2 c hc, mul_zero] at this
  simpa [sg] using this

theorem rd_e {n : ℕ} {f : Fn} (h : f ∈ Sol n) (v : List Step) : der eX (rd f) v = 0 := by
  rw [rd, ← bc_der cE _ eX ce_e, show der _ _ = fun _ => 0 * (0 : ℚ) from funext fun w => ?_, bc_smul, zero_mul]
  rw [der_comb, rd_der h (by decide), rd_der h (by decide)]; ring

theorem rd_z {n : ℕ} {f : Fn} (h : f ∈ Sol n) (v : List Step) : der zX (rd f) v = 0 := by
  rw [rd, ← bc_der cE _ zX ce_z, show der _ _ = fun _ => 0 * (0 : ℚ) from funext fun w => ?_, bc_smul, zero_mul]
  rw [der_comb, rd_der h (by decide)]; ring

theorem bc_len {I J : Type*} [Fintype I] [Fintype J] (C : J → I → ℚ) {f : List I → ℚ} {n : ℕ} (h : ∀ w, f w ≠ 0 → w.length = n) {v : List J} (hv : bc C f v ≠ 0) : v.length = n := by
  induction v generalizing f n with
  | nil => exact h [] hv
  | cons j v ih =>
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hv
    rcases n with - | n
    · refine absurd ?_ (right_ne_zero_of_mul hi)
      rw [show (fun t => f (i :: t)) = fun _ => 0 * (0 : ℚ) from funext fun t => ?_, bc_smul, zero_mul]
      by_contra ht; rw [zero_mul] at ht; simpa using h _ ht
    · simpa using ih (f := fun t => f (i :: t)) (n := n) (fun w hw => by simpa using h _ hw) (right_ne_zero_of_mul hi)

theorem bc_diag (f : Fn) (w : List K) (h : (0 : K) ∉ w) : bc (fun x y : K => if x = 0 then 0 else if x = y then 1 else 0) f w = f w := by
  induction w generalizing f with
  | nil => rfl
  | cons y w ih =>
    have h0 : y ≠ 0 := fun e => h (by simp [e])
    rw [bc, sum_eq_single y]
    · rw [ih _ fun h' => h (List.mem_cons_of_mem _ h')]; simp [h0]
    · intro z _ hz; simp [h0, hz.symm]
    · intro h; exact absurd (mem_univ _) h

/-- **A solution is known from its values on Riordan paths.** -/
theorem sol_inj {n : ℕ} {f : Fn} (h : f ∈ Sol n) (H : ∀ v, ok 0 v → v.length = n → rd f v = 0) : f = 0 := by
  have hl : ∀ v, rd f v ≠ 0 → v.length = n := fun v hv => bc_len _ (fun w hw => (h.1 w (right_ne_zero_of_mul hw)).1) hv
  have h0 : ∀ v, rd f v = 0 := by
    refine path_zero n (h := 0) (fun v hv => ⟨hl v hv, ?_⟩) (rd_e h) fun v hv => by
      by_contra hne; exact hne (H v hv (hl v hne))
    have := rd_z h v
    rw [der_z] at this
    have h1 : (wt v : ℚ) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hv
    have : wt v = 0 := by exact_mod_cast h1
    simpa using this
  funext w
  by_contra hw
  obtain ⟨-, h2, h3⟩ := h.1 w hw
  have h4 := bc_bc cE cI (fun t => sg t * f t) w
  rw [show bc cE (fun t => sg t * f t) = fun _ => 0 * (0 : ℚ) from funext fun v => by rw [zero_mul]; exact h0 v, bc_smul, zero_mul] at h4
  simp only [ci_ce] at h4
  rw [bc_diag _ _ h2] at h4
  exact mul_ne_zero (sg_ne h3) hw h4.symm

end FCT.Riordan
