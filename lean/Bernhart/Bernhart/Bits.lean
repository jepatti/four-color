module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Basic

@[expose] public section

namespace Bernhart


/-! ### Bits -/

/-- bit `i` of `m` -/
def tb (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

theorem tb_iff {m i : ℕ} : tb m i = true ↔ m.testBit i = true := by
  unfold tb
  have e : Nat.land (Nat.shiftRight m i) 1 = (m >>> i) &&& 1 := rfl
  rw [e, Nat.beq_eq, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp

def sub (a b : ℕ) : Bool := Nat.beq (Nat.land a b) a

theorem sub_sound {a b i : ℕ} (h : sub a b = true) (ha : a.testBit i = true) : b.testBit i = true := by
  have h1 : a &&& b = a := Nat.eq_of_beq_eq_true h
  rw [← h1, Nat.testBit_and, Bool.and_eq_true] at ha
  exact ha.2

/-- ones at `0, n, 2n, ..., (r-1)n` -/
def colMask (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => 2 ^ n * colMask n r + 1

/-- one middle state `k`: (column `k` of `X`, spread) times (row `k` of `Y`) -/
def term (n cm rm X Y k : ℕ) : ℕ :=
  Nat.mul (Nat.land (Nat.shiftRight X k) cm) (Nat.land (Nat.shiftRight Y (Nat.mul k n)) rm)

theorem and_colMask_succ {n r Z : ℕ} (hn : 0 < n) :
    Z &&& colMask n (r + 1) = 2 ^ n * ((Z >>> n) &&& colMask n r) + Z % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 : (1 : ℕ) < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have h2 : Z % 2 < 2 ^ n := lt_of_lt_of_le (Nat.mod_lt _ (by decide)) h1
  rw [Nat.testBit_and, colMask, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
  by_cases h : i < n
  · simp only [h, ite_true]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [Nat.testBit_zero]
    · have e1 : Nat.testBit 1 i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]; rfl
      have e2 : Nat.testBit (Z % 2) i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.one_lt_two_pow (by omega)))
      rw [e1, e2, Bool.and_false]
  · simp only [h, ite_false, Nat.testBit_and, Nat.testBit_shiftRight]
    rw [Nat.add_sub_cancel' (by omega)]

theorem spread_mul {n : ℕ} (hn : 0 < n) {B : ℕ} (hB : B < 2 ^ n) {j : ℕ} (hj : j < n) :
    ∀ (r i Z : ℕ), ((Z &&& colMask n r) * B).testBit (i * n + j) = true →
      Z.testBit (i * n) = true ∧ B.testBit j = true
  | 0, i, Z, h => by simp [colMask] at h
  | r + 1, i, Z, h => by
    rw [and_colMask_succ hn, Nat.add_mul, Nat.mul_assoc] at h
    have hz : Z % 2 * B < 2 ^ n := by
      rcases Nat.mod_two_eq_zero_or_one Z with h0 | h0 <;> rw [h0]
      · rw [Nat.zero_mul]; exact Nat.two_pow_pos n
      · simpa using hB
    rw [Nat.testBit_two_pow_mul_add _ hz] at h
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true] at h ⊢
      rcases Nat.mod_two_eq_zero_or_one Z with h0 | h0 <;> rw [h0] at h
      · simp at h
      · exact ⟨by simp [Nat.testBit_zero, h0], by simpa using h⟩
    | succ i =>
      have e : (i + 1) * n + j - n = i * n + j := by rw [Nat.succ_mul]; omega
      have e' : ¬ (i + 1) * n + j < n := by rw [Nat.succ_mul]; omega
      simp only [e', ite_false, e] at h
      obtain ⟨h1, h2⟩ := spread_mul hn hB hj r i _ h
      rw [Nat.testBit_shiftRight] at h1
      exact ⟨by rw [Nat.succ_mul, Nat.add_comm]; exact h1, h2⟩

/-- the constants: width, column mask, row mask -/
structure Dim (n cm rm : ℕ) : Prop where
  pos : 0 < n
  hc : cm = colMask n n
  hr : rm = 2 ^ n - 1

theorem term_sound {n cm rm X Y k i j : ℕ} (D : Dim n cm rm) (hj : j < n)
    (h : (term n cm rm X Y k).testBit (i * n + j) = true) :
    X.testBit (i * n + k) = true ∧ Y.testBit (k * n + j) = true := by
  have e : term n cm rm X Y k = ((X >>> k) &&& cm) * ((Y >>> (k * n)) &&& rm) := rfl
  rw [e, D.hc, D.hr, Nat.and_two_pow_sub_one_eq_mod] at h
  obtain ⟨h1, h2⟩ := spread_mul D.pos (Nat.mod_lt _ (Nat.two_pow_pos n)) hj _ _ _ h
  rw [Nat.testBit_shiftRight] at h1
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true] at h2
  exact ⟨by rw [Nat.add_comm]; exact h1, h2.2⟩

theorem spread_mul_rev {n : ℕ} (hn : 0 < n) {B : ℕ} (hB : B < 2 ^ n) {j : ℕ} (hj : j < n) (hb : B.testBit j = true) :
    ∀ (r i Z : ℕ), i < r → Z.testBit (i * n) = true → ((Z &&& colMask n r) * B).testBit (i * n + j) = true
  | 0, i, Z, h, _ => absurd h (by omega)
  | r + 1, i, Z, h, hz' => by
    rw [and_colMask_succ hn, Nat.add_mul, Nat.mul_assoc]
    have hz : Z % 2 * B < 2 ^ n := by
      rcases Nat.mod_two_eq_zero_or_one Z with h0 | h0 <;> rw [h0]
      · rw [Nat.zero_mul]; exact Nat.two_pow_pos n
      · simpa using hB
    rw [Nat.testBit_two_pow_mul_add _ hz]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
      have h0 : Z % 2 = 1 := by simpa [Nat.testBit_zero] using hz'
      rw [h0]; simpa using hb
    | succ i =>
      have e : (i + 1) * n + j - n = i * n + j := by rw [Nat.succ_mul]; omega
      have e' : ¬ (i + 1) * n + j < n := by rw [Nat.succ_mul]; omega
      simp only [e', ite_false, e]
      refine spread_mul_rev hn hB hj hb r i _ (by omega) ?_
      rw [Nat.testBit_shiftRight, Nat.add_comm, ← Nat.succ_mul]; exact hz'

theorem term_rev {n cm rm X Y k i j : ℕ} (D : Dim n cm rm) (hi : i < n) (hj : j < n)
    (hX : X.testBit (i * n + k) = true) (hY : Y.testBit (k * n + j) = true) :
    (term n cm rm X Y k).testBit (i * n + j) = true := by
  have e : term n cm rm X Y k = ((X >>> k) &&& cm) * ((Y >>> (k * n)) &&& rm) := rfl
  rw [e, D.hc, D.hr, Nat.and_two_pow_sub_one_eq_mod]
  refine spread_mul_rev D.pos (Nat.mod_lt _ (Nat.two_pow_pos n)) hj ?_ _ _ _ hi ?_
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hY]; simp [hj]
  · rw [Nat.testBit_shiftRight, Nat.add_comm]; exact hX

/-- OR over a list -/
noncomputable def orL {α : Type} (f : α → ℕ) (l : List α) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.lor (f a) ih) l

theorem orL_sound {α : Type} {f : α → ℕ} {i : ℕ} : ∀ {l : List α}, (orL f l).testBit i = true →
    ∃ a ∈ l, (f a).testBit i = true
  | [], h => by simp [orL] at h
  | a :: l, h => by
    have h : (f a ||| orL f l).testBit i = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, h⟩ := orL_sound h; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem orL_of_mem {α : Type} {f : α → ℕ} {i : ℕ} {a : α} : ∀ {l : List α}, a ∈ l → (f a).testBit i = true →
    (orL f l).testBit i = true
  | b :: l, ha, h => by
    show (f b ||| orL f l).testBit i = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Or.inl h
    · exact Or.inr (orL_of_mem ha h)

/-- ALL over a list -/
noncomputable def allL {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => cond (f a) ih false) l

theorem allL_iff {α : Type} {f : α → Bool} : ∀ {l : List α}, allL f l = true ↔ ∀ a ∈ l, f a = true
  | [] => by simp [allL]
  | a :: l => by
    have e : allL f (a :: l) = cond (f a) (allL f l) false := rfl
    rw [e]
    cases h : f a <;> simp [h, allL_iff (l := l)]

/-- lookup table -/
inductive TR
  | leaf : ℕ → TR
  | node : TR → TR → TR

noncomputable def TR.get (t : TR) : ℕ → ℕ :=
  TR.rec (motive := fun _ => ℕ → ℕ) (fun v _ => v)
    (fun _ _ fl fr k => cond (Nat.beq (Nat.mod k 2) 0) (fl (Nat.div k 2)) (fr (Nat.div k 2))) t

/-- product restricted to the hinted middle states -/
noncomputable def prod (n cm rm X Y : ℕ) (ks : List ℕ) : ℕ := orL (term n cm rm X Y) ks

theorem prod_sound {n cm rm X Y i j : ℕ} {ks : List ℕ} (D : Dim n cm rm) (hj : j < n)
    (h : (prod n cm rm X Y ks).testBit (i * n + j) = true) :
    ∃ k, X.testBit (i * n + k) = true ∧ Y.testBit (k * n + j) = true := by
  obtain ⟨k, _, h⟩ := orL_sound h
  exact ⟨k, term_sound D hj h⟩

/-- the slice of source states `p` for target `q` -/
def sl (m wm S q : ℕ) : ℕ := Nat.land (Nat.shiftRight S (Nat.mul q m)) wm

theorem sl_iff {m wm S q p : ℕ} (hw : wm = 2 ^ m - 1) :
    (sl m wm S q).testBit p = true ↔ p < m ∧ S.testBit (q * m + p) = true := by
  have e : sl m wm S q = (S >>> (q * m)) &&& wm := rfl
  rw [e, hw, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true,
    decide_eq_true_eq]


end Bernhart
