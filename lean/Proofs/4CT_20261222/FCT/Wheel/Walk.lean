module

public import FCT.Wheel.Trie
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# The walk through the spokes

First `caps` bounds what the rules send through one spoke when that spoke and its two neighbors have given
size classes; the bounds are the 3-bit digits of one number `Ft`. Then `walk` runs through the size classes of
the spokes. A branch closes when the bounds leave too little charge, when a forbidden pattern lies on the
spokes, or when the spokes read from another start give a larger number. What remains goes to `count`, with
the last spoke still free.
-/
namespace FCT.Wheel
open FCT.LD Finset

/-! ### fixing one letter -/

/-- keep the patterns that allow the class with bit `b` at the first letter, and drop that letter -/
noncomputable def fix (b : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) []
    (fun K _ r => Bool.rec (motive := fun _ => List ℕ) r (Nat.shiftRight K 5 :: r) (Nat.beq (Nat.land K b) 0)) l

noncomputable def hasZero (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun K _ r => Bool.rec (motive := fun _ => Bool) r true (Nat.beq K 0)) l

/-- all five classes, each with its bit -/
noncomputable def all5 (f : ℕ → ℕ → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (f 4 16) (f 3 8)) (f 2 4)) (f 1 2)) (f 0 1)

theorem all5_ok {f : ℕ → ℕ → Bool} (h : all5 f = true) : ∀ c < 5, f c (2 ^ c) = true := by
  have e : ∀ a b : Bool, (Bool.rec (motive := fun _ => Bool) false b a : Bool) = true → a = true ∧ b = true := by
    intro a b; cases a <;> simp
  have h0 := e _ _ h; have h1 := e _ _ h0.2; have h2 := e _ _ h1.2; have h3 := e _ _ h2.2
  intro c hc
  interval_cases c
  exacts [h0.1, h1.1, h2.1, h3.1, h3.2]

theorem fix_cons (b K : ℕ) (l : List ℕ) : fix b (K :: l) = if K &&& b = 0 then Nat.shiftRight K 5 :: fix b l else fix b l := by
  show Bool.rec (motive := fun _ => List ℕ) (fix b l) (Nat.shiftRight K 5 :: fix b l) (Nat.beq (K &&& b) 0) = _
  by_cases h : K &&& b = 0
  · rw [ite_eq_left h, h]; rfl
  · rw [ite_eq_right h]
    have : Nat.beq (K &&& b) 0 = false := by
      cases h' : Nat.beq (K &&& b) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [this]

theorem fits_fix (c : ℕ → ℕ) : ∀ l : List ℕ, fits (shift c 1) (fix (2 ^ c 0) l) = fits c l
  | [] => rfl
  | K :: l => by
    classical
    rw [fix_cons, fits_cons, ← fits_fix c l]
    by_cases h : K.testBit (c 0) = false
    · rw [ite_eq_left (and_bit.mpr h), fits_cons]
      congr 1
      by_cases h' : Fit (shift c 1) (Nat.shiftRight K 5)
      · rw [ite_eq_left h', ite_eq_left ((fit_shift c K).mpr ⟨h, h'⟩)]
      · rw [ite_eq_right h', ite_eq_right (fun h2 => h' ((fit_shift c K).mp h2).2)]
    · rw [ite_eq_right (fun h2 => h (and_bit.mp h2)), ite_eq_right (fun h2 => h ((fit_shift c K).mp h2).1), Nat.add_zero]

/-- the lists after one more letter -/
theorem fits_next (c : ℕ → ℕ) (m : ℕ) (l : List ℕ) : fits (shift c (m + 1)) (fix (2 ^ c m) l) = fits (shift c m) l := by
  rw [← shift_succ]; exact fits_fix (shift c m) l

theorem fix_lt {b e : ℕ} : ∀ {l : List ℕ}, (∀ K ∈ l, K < 2 ^ (5 * (e + 1))) → ∀ K ∈ fix b l, K < 2 ^ (5 * e)
  | [], _, K, h => by simp [fix] at h
  | K' :: l, hl, K, h => by
    rw [fix_cons] at h
    have ih := fix_lt (b := b) (fun K h => hl K (List.mem_cons_of_mem _ h)) K
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | h
      · show K' >>> 5 < _
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by norm_num), ← pow_add]
        exact lt_of_lt_of_le (hl K' (List.mem_cons_self ..)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      · exact ih h
    · exact ih h

theorem hasZero_no (c : ℕ → ℕ) : ∀ l : List ℕ, fits c l = 0 → hasZero l = false
  | [], _ => rfl
  | K :: l, h => by
    classical
    rw [fits_cons] at h
    show Bool.rec (motive := fun _ => Bool) (hasZero l) true (Nat.beq K 0) = false
    rw [hasZero_no c l (by omega)]
    cases h0 : Nat.beq K 0
    · rfl
    · rw [Nat.eq_of_beq_eq_true h0, ite_eq_left (fit_zero c)] at h; omega

theorem no_fit {c : ℕ → ℕ} : ∀ {l : List ℕ}, fits c l = 0 → ∀ K ∈ l, ¬ Fit c K
  | K' :: l, h, K, hK => by
    classical
    rw [fits_cons] at h
    rcases List.mem_cons.mp hK with rfl | hK
    · intro h'; rw [ite_eq_left h'] at h; omega
    · exact no_fit (by omega) K hK

/-! ### one spoke -/

def cap (Ft i : ℕ) : ℕ := Nat.land (Nat.shiftRight Ft (Nat.mul 3 i)) 7

/-- run through `k` more letters -/
noncomputable def every (f : List ℕ → List ℕ → List ℕ → Bool) (k : ℕ) : List ℕ → List ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ → Bool) f
    (fun _ ih P G C => all5 (fun _ b => ih (fix b P) (fix b G) (fix b C))) k

/-- `count`, unless a forbidden pattern is already there -/
noncomputable def count' (us : List ℕ) (T : ℕ) (P G C : List ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (count us T P G C) true (hasZero C)

/-- the entries of the table with first letters `x`, `y`, for the patterns that are left after these -/
noncomputable def capsRow (us : List ℕ) (Ft j x y : ℕ) (P G C : List ℕ) : Bool :=
  all5 (fun z e => every (count' us (cap Ft (Nat.add (Nat.mul 25 x) (Nat.add (Nat.mul 5 y) z)))) j (fix e P) (fix e G) (fix e C))

/-- row `i` of the table -/
noncomputable def capsPart (us : List ℕ) (Ft j : ℕ) (P G C : List ℕ) (i : ℕ) : Bool :=
  let two (l : List ℕ) := fix (Nat.pow 2 (Nat.mod i 5)) (fix (Nat.pow 2 (Nat.div i 5)) l)
  (fun P G C => capsRow us Ft j (Nat.div i 5) (Nat.mod i 5) P G C) (two P) (two G) (two C)

/-- `P`, `G` are the patterns sending through spoke 1; `j` further spokes are run through -/
noncomputable def caps (us : List ℕ) (D Ft j : ℕ) (P G C : List ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (all5 (fun x a => (fun P G C => all5 (fun y b => (fun P G C => capsRow us Ft j x y P G C) (fix b P) (fix b G) (fix b C))) (fix a P) (fix a G) (fix a C)))
    ((List.range 125).all (fun i => Nat.ble (cap Ft i) D))

theorem all5_mk {f : ℕ → ℕ → Bool} (h0 : f 0 1 = true) (h1 : f 1 2 = true) (h2 : f 2 4 = true) (h3 : f 3 8 = true) (h4 : f 4 16 = true) :
    all5 f = true := by
  unfold all5; rw [h0, h1, h2, h3]; exact h4

/-- the table, row by row -/
theorem caps_mk {us : List ℕ} {D Ft j : ℕ} {P G C : List ℕ} (h0 : (List.range 125).all (fun i => Nat.ble (cap Ft i) D) = true)
    (h : ∀ i < 25, capsPart us Ft j P G C i = true) : caps us D Ft j P G C = true := by
  unfold caps; rw [h0]
  exact all5_mk
    (all5_mk (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide)))
    (all5_mk (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) (h 8 (by decide)) (h 9 (by decide)))
    (all5_mk (h 10 (by decide)) (h 11 (by decide)) (h 12 (by decide)) (h 13 (by decide)) (h 14 (by decide)))
    (all5_mk (h 15 (by decide)) (h 16 (by decide)) (h 17 (by decide)) (h 18 (by decide)) (h 19 (by decide)))
    (all5_mk (h 20 (by decide)) (h 21 (by decide)) (h 22 (by decide)) (h 23 (by decide)) (h 24 (by decide)))

theorem every_ok {us : List ℕ} {T N : ℕ} (hU : Layout N us = true) {c : ℕ → ℕ} (hc : ∀ u, c u < 5) :
    ∀ (k m : ℕ) (P G C : List ℕ), (∀ K ∈ P ++ (G ++ C), K < 2 ^ (5 * (N + k))) → fits (shift c m) C = 0 →
      every (count' us T) k P G C = true → fits (shift c m) P ≤ fits (shift c m) G + T
  | 0, m, P, G, C, hb, hC, h => by
    have h' : (Bool.rec (motive := fun _ => Bool) (count us T P G C) true (hasZero C) : Bool) = true := h
    rw [hasZero_no _ _ hC] at h'
    exact count_ok hU hb h' (fun u => hc _) (no_fit hC)
  | k + 1, m, P, G, C, hb, hC, h => by
    have h1 : all5 (fun _ b => every (count' us T) k (fix b P) (fix b G) (fix b C)) = true := h
    have h' := all5_ok h1 (c m) (hc m)
    have := every_ok hU hc k (m + 1) _ _ _ (fun K hK => by
      rcases List.mem_append.mp hK with h | h
      · exact fix_lt (fun K h => hb K (List.mem_append_left _ h)) K h
      · rcases List.mem_append.mp h with h | h
        · exact fix_lt (fun K h => hb K (List.mem_append_right _ (List.mem_append_left _ h))) K h
        · exact fix_lt (fun K h => hb K (List.mem_append_right _ (List.mem_append_right _ h))) K h) (by rw [fits_next]; exact hC) h'
    rwa [fits_next, fits_next] at this

theorem caps_ok {us : List ℕ} {D Ft j N : ℕ} (hU : Layout N us = true) {P G C : List ℕ} (h : caps us D Ft j P G C = true)
    (hb : ∀ K ∈ P ++ (G ++ C), K < 2 ^ (5 * (N + j + 3))) {c : ℕ → ℕ} (hc : ∀ u, c u < 5) (hC : fits c C = 0) :
    fits c P ≤ fits c G + cap Ft (25 * c 0 + (5 * c 1 + c 2)) := by
  have e : ∀ a b : Bool, (Bool.rec (motive := fun _ => Bool) false b a : Bool) = true → b = true := by
    intro a b; cases a <;> simp
  have h1 := all5_ok (all5_ok (all5_ok (e _ _ h) (c 0) (hc 0)) (c 1) (hc 1)) (c 2) (hc 2)
  have s0 : shift c 0 = c := by funext u; unfold shift; rw [Nat.zero_add]
  have e3 : ∀ l, fits (shift c 3) (fix (2 ^ c 2) (fix (2 ^ c 1) (fix (2 ^ c 0) l))) = fits c l := fun l => by
    rw [fits_next, fits_next, fits_next, s0]
  have hl : ∀ l : List ℕ, (∀ K ∈ l, K < 2 ^ (5 * (N + j + 3))) → ∀ K ∈ fix (2 ^ c 2) (fix (2 ^ c 1) (fix (2 ^ c 0) l)), K < 2 ^ (5 * (N + j)) :=
    fun l h => fix_lt (fix_lt (fix_lt h))
  have := every_ok hU hc j 3 _ _ _ (fun K hK => by
      rcases List.mem_append.mp hK with h | h
      · exact hl _ (fun K h => hb K (List.mem_append_left _ h)) K h
      · rcases List.mem_append.mp h with h | h
        · exact hl _ (fun K h => hb K (List.mem_append_right _ (List.mem_append_left _ h))) K h
        · exact hl _ (fun K h => hb K (List.mem_append_right _ (List.mem_append_right _ h))) K h) (by rw [e3]; exact hC) h1
  rwa [e3, e3] at this

theorem caps_le {us : List ℕ} {D Ft j : ℕ} {P G C : List ℕ} (h : caps us D Ft j P G C = true) : ∀ i < 125, cap Ft i ≤ D := by
  have e : ∀ a b : Bool, (Bool.rec (motive := fun _ => Bool) false b a : Bool) = true → a = true := by
    intro a b; cases a <;> simp
  have := e _ _ h
  exact fun i hi => Nat.ble_eq.mp (List.all_eq_true.mp this i (List.mem_range.mpr hi))

/-! ### reading the spokes from another start -/

/-- base-5 value of the first `m` classes -/
def num (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 5 * num c m + c m

theorem num_lt {c : ℕ → ℕ} (hc : ∀ u, c u < 5) : ∀ m, num c m < 5 ^ m
  | 0 => by simp [num]
  | m + 1 => by have := num_lt hc m; have := hc m; simp only [num, pow_succ]; omega

theorem num_add (c : ℕ → ℕ) (j : ℕ) : ∀ k, num c (j + k) = num c j * 5 ^ k + num (shift c j) k
  | 0 => by simp [num]
  | k + 1 => by rw [← Nat.add_assoc, num, num_add c j k, num, pow_succ]; unfold shift; ring

theorem num_congr {c c' : ℕ → ℕ} : ∀ m, (∀ i < m, c i = c' i) → num c m = num c' m
  | 0, _ => rfl
  | m + 1, h => by rw [num, num, num_congr m (fun i hi => h i (by omega)), h m (by omega)]

/-- no other start gives a larger number -/
def Canon (n : ℕ) (c : ℕ → ℕ) : Prop := ∀ j < n, num (turn n j c) n ≤ num c n

theorem turn_spoke {n j i : ℕ} (hi : i < n) (c : ℕ → ℕ) : turn n j c i = c ((i + j) % n) := by
  unfold turn rotL; rw [ite_eq_left hi]

/-- some suffix of the `m` digits of `N` is above the prefix of the same length -/
noncomputable def pruned (N m : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun j r => Bool.rec (motive := fun _ => Bool) r true
      (Nat.blt (Nat.div N (Nat.pow 5 j)) (Nat.mod N (Nat.pow 5 (Nat.sub m j))))) m

theorem not_pruned {n : ℕ} {c : ℕ → ℕ} (hc : ∀ u, c u < 5) (hC : Canon n c) {m : ℕ} (hm : m ≤ n) : pruned (num c m) m = false := by
  have h : ∀ j ≤ m, (Nat.rec (motive := fun _ => Bool) false
    (fun j r => Bool.rec (motive := fun _ => Bool) r true
      (Nat.blt (Nat.div (num c m) (Nat.pow 5 j)) (Nat.mod (num c m) (Nat.pow 5 (Nat.sub m j))))) j : Bool) = false := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hlt : Nat.blt (Nat.div (num c m) (Nat.pow 5 j)) (Nat.mod (num c m) (Nat.pow 5 (Nat.sub m j))) = false := by
        rw [← Bool.not_eq_true, Nat.blt_eq, Nat.not_lt]
        show num c m % 5 ^ (m - j) ≤ num c m / 5 ^ j
        have e1 : num c m = num c j * 5 ^ (m - j) + num (shift c j) (m - j) := by rw [← num_add]; congr 1; omega
        have e2 : num c m = num c (m - j) * 5 ^ j + num (shift c (m - j)) j := by rw [← num_add]; congr 1; omega
        have l1 := num_lt (c := shift c j) (fun u => hc _) (m - j)
        have l2 := num_lt (c := shift c (m - j)) (fun u => hc _) j
        have a1 : num c m % 5 ^ (m - j) = num (shift c j) (m - j) := by
          rw [e1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l1]
        have a2 : num c m / 5 ^ j = num c (m - j) := by
          rw [e2, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt l2, Nat.zero_add]
        rw [a1, a2]
        have e3 : num (turn n j c) (m - j) = num (shift c j) (m - j) := by
          apply num_congr; intro i hi
          rw [turn_spoke (by omega), Nat.mod_eq_of_lt (by omega)]; unfold shift; congr 1; omega
        rw [← e3]
        have s1 := num_add (turn n j c) (m - j) (n - (m - j))
        have s2 := num_add c (m - j) (n - (m - j))
        rw [show m - j + (n - (m - j)) = n by omega] at s1 s2
        have t2 := num_lt (c := shift c (m - j)) (fun u => hc _) (n - (m - j))
        have hC' := hC j (by omega)
        by_contra h'
        have h' : num c (m - j) + 1 ≤ num (turn n j c) (m - j) := by omega
        have := Nat.mul_le_mul_right (5 ^ (n - (m - j))) h'
        rw [Nat.add_mul, one_mul] at this
        omega
      show (Bool.rec (motive := fun _ => Bool) _ true _ : Bool) = false
      rw [hlt]; exact ih (by omega)
  exact h m le_rfl

/-! ### the walk -/

/-- all that a walk needs besides the lists -/
structure Task where
  /-- some orders of the letters -/
  uss : List (List ℕ)
  /-- the order for every choice of the first `p` classes, four bits each -/
  ord : ℕ
  T : ℕ
  /-- charge to add before anything is received; nonzero only at degree 5 -/
  A : ℕ
  D : ℕ
  Ft : ℕ
  p : ℕ
  lo : ℕ
  hi : ℕ

/-- the count in the order chosen for the first classes of `N`, which has `m` of them -/
noncomputable def ordered (K : Task) (N m : ℕ) (P G C : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun us _ _ => count us K.T P G C)
    (List.drop (Nat.land (Nat.shiftRight K.ord (Nat.mul 4 (Nat.div N (Nat.pow 5 (Nat.sub m K.p))))) 15) K.uss)

theorem ordered_ok {K : Task} {N m L : ℕ} (hU : K.uss.all (Layout L) = true) {P G C : List ℕ} (h : ordered K N m P G C = true) :
    ∃ us, Layout L us = true ∧ count us K.T P G C = true := by
  unfold ordered at h
  generalize e : List.drop (Nat.land (Nat.shiftRight K.ord (Nat.mul 4 (Nat.div N (Nat.pow 5 (Nat.sub m K.p))))) 15) K.uss = l at h
  cases l with
  | nil => cases h
  | cons us l => exact ⟨us, List.all_eq_true.mp hU us (List.mem_of_mem_drop (e ▸ List.mem_cons_self)), h⟩

/-- the last spoke is still free; its class can be excluded by the bounds alone -/
noncomputable def leaf (K : Task) (N m acc : ℕ) (P G C : List Tr) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ordered K N m (codes P) (codes G) (codes C)) true
    (all5 (fun e _ => Nat.ble (Nat.add acc (Nat.add (cap K.Ft (Nat.mod (Nat.add (Nat.mul 5 N) e) 125))
      (Nat.add (cap K.Ft (Nat.add (Nat.mul 25 (Nat.mod N 5)) (Nat.add (Nat.mul 5 e) (Nat.div N (Nat.pow 5 (Nat.sub m 1))))))
        (cap K.Ft (Nat.add (Nat.mul 25 e) (Nat.div N (Nat.pow 5 (Nat.sub m 2)))))))) K.T))

/-- the first `m` spokes read `N`; is this part of the walk outside `lo ≤ · < hi`? -/
noncomputable def outside (K : Task) (N m : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) (Nat.ble K.hi (Nat.mul N (Nat.pow 5 (Nat.sub K.p m)))) true
      (Nat.ble (Nat.mul (Nat.succ N) (Nat.pow 5 (Nat.sub K.p m))) K.lo)) (Nat.ble m K.p)

noncomputable def walk (K : Task) (j : ℕ) : ℕ → ℕ → ℕ → List Tr → List Tr → List Tr → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List Tr → List Tr → List Tr → Bool) (leaf K)
    (fun j ih N m acc P G C => all5 (fun c b =>
      (fun N' m' => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool)
        ((fun acc' => Bool.rec (motive := fun _ => Bool)
          ((fun C' => Bool.rec (motive := fun _ => Bool) (ih N' m' acc' (step b P) (step b G) C') true (ones? C')) (step b C))
          true (Nat.ble (Nat.add acc' (Nat.mul K.D (Nat.add j 3))) K.T)) (Bool.rec (motive := fun _ => ℕ) acc (Nat.add acc (cap K.Ft (Nat.mod N' 125))) (Nat.ble 2 m)))
        true (pruned N' m')) true (outside K N' m')) (Nat.add (Nat.mul 5 N) c) (Nat.succ m))) j

theorem walk_succ (K : Task) (j N m acc : ℕ) (P G C : List Tr) : walk K (j + 1) N m acc P G C =
    all5 (fun c b =>
      (fun N' m' => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool)
        ((fun acc' => Bool.rec (motive := fun _ => Bool)
          ((fun C' => Bool.rec (motive := fun _ => Bool) (walk K j N' m' acc' (step b P) (step b G) C') true (ones? C')) (step b C))
          true (Nat.ble (Nat.add acc' (Nat.mul K.D (Nat.add j 3))) K.T)) (Bool.rec (motive := fun _ => ℕ) acc (Nat.add acc (cap K.Ft (Nat.mod N' 125))) (Nat.ble 2 m)))
        true (pruned N' m')) true (outside K N' m')) (Nat.add (Nat.mul 5 N) c) (Nat.succ m)) := rfl

theorem or_ok {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

section sound
variable {n : ℕ} {K : Task} {c : ℕ → ℕ}

/-- the bound for the spoke `r + 1` -/
def win (n Ft : ℕ) (c : ℕ → ℕ) (r : ℕ) : ℕ := cap Ft (25 * c (r % n) + (5 * c ((r + 1) % n) + c ((r + 2) % n)))

theorem num_window {m : ℕ} (hc : ∀ u, c u < 5) : num c (m + 3) % 125 = 25 * c m + (5 * c (m + 1) + c (m + 2)) := by
  have := hc m; have := hc (m + 1); have := hc (m + 2); simp only [num]; omega

/-- what is assumed about the word and the full lists -/
structure WOK (n : ℕ) (K : Task) (c : ℕ → ℕ) (p g : ℕ) : Prop where
  cls : ∀ u, c u < 5
  canon : Canon n c
  win : ∀ r, win n K.Ft c r ≤ K.D
  sum : p ≤ g + (K.A + ∑ r ∈ range n, Wheel.win n K.Ft c r)
  lo : K.lo ≤ num c K.p
  hi : num c K.p < K.hi

variable {p g : ℕ}

theorem leaf_ok (hU : K.uss.all (Layout (4 * n + 1)) = true) (H : WOK n K c p g) (hn : 5 ≤ n) {acc : ℕ} {P G C : List Tr}
    (bP : LtF (2 ^ (5 * (4 * n + 1))) P 0) (bG : LtF (2 ^ (5 * (4 * n + 1))) G 0) (bC : LtF (2 ^ (5 * (4 * n + 1))) C 0)
    (hP : cntF P 0 (shift c (n - 1)) = p) (hG : cntF G 0 (shift c (n - 1)) = g) (hC : Miss C 0 (shift c (n - 1)))
    (ha : K.A + ∑ r ∈ range (n - 3), win n K.Ft c r ≤ acc) (h : leaf K (num c (n - 1)) (n - 1) acc P G C = true) :
    p ≤ g + K.T := by
  have hc := H.cls
  rcases or_ok h with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have h1 := Nat.ble_eq.mp (all5_ok h (c (k + 4)) (hc _))
    have e0 : num c (k + 4) / 5 ^ (k + 3) = c 0 := by
      have := num_add c 1 (k + 3)
      rw [show 1 + (k + 3) = k + 4 by omega] at this
      rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (num_lt (c := shift c 1) (fun u => hc _) _)]
      simp [num]
    have e1 : num c (k + 4) / 5 ^ (k + 2) = 5 * c 0 + c 1 := by
      have := num_add c 2 (k + 2)
      rw [show 2 + (k + 2) = k + 4 by omega] at this
      rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (num_lt (c := shift c 2) (fun u => hc _) _)]
      simp [num]
    have w1 : win (k + 5) K.Ft c (k + 2) = cap K.Ft ((5 * num c (k + 4) + c (k + 4)) % 125) := by
      rw [show 5 * num c (k + 4) + c (k + 4) = num c (k + 2 + 3) from rfl, num_window hc]
      unfold win; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have w2 : win (k + 5) K.Ft c (k + 3) = cap K.Ft (25 * (num c (k + 4) % 5) + (5 * c (k + 4) + num c (k + 4) / 5 ^ (k + 3))) := by
      rw [e0]; unfold win
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), show (k + 3 + 2) % (k + 5) = 0 by rw [show k + 3 + 2 = k + 5 by omega, Nat.mod_self]]
      have : num c (k + 4) % 5 = c (k + 3) := by have := hc (k + 3); simp only [num]; omega
      rw [this]
    have w3 : win (k + 5) K.Ft c (k + 4) = cap K.Ft (25 * c (k + 4) + num c (k + 4) / 5 ^ (k + 2)) := by
      rw [e1]; unfold win
      rw [Nat.mod_eq_of_lt (by omega), show (k + 4 + 1) % (k + 5) = 0 by rw [show k + 4 + 1 = k + 5 by omega, Nat.mod_self],
        show (k + 4 + 2) % (k + 5) = 1 by rw [show k + 4 + 2 = 1 + (k + 5) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
    have hs := H.sum
    have h2 : acc + (cap K.Ft ((5 * num c (k + 4) + c (k + 4)) % 125) + (cap K.Ft (25 * (num c (k + 4) % 5) + (5 * c (k + 4) + num c (k + 4) / 5 ^ (k + 3))) +
      cap K.Ft (25 * c (k + 4) + num c (k + 4) / 5 ^ (k + 2)))) ≤ K.T := h1
    rw [← w1, ← w2, ← w3] at h2
    rw [sum_range_succ, sum_range_succ, sum_range_succ] at hs
    have ha' : K.A + ∑ r ∈ range (k + 2), win (k + 5) K.Ft c r ≤ acc := ha
    omega
  · obtain ⟨us, hU, h⟩ := ordered_ok hU h
    have := count_ok (c := shift c (n - 1)) hU (fun K hK => by
      rcases List.mem_append.mp hK with h | h
      · exact bP.codes K h
      · rcases List.mem_append.mp h with h | h
        · exact bG.codes K h
        · exact bC.codes K h) h (fun u => hc _) hC.codes
    rw [fits_codes', fits_codes', hP, hG] at this; exact this

theorem not_outside (H : WOK n K c p g) (m : ℕ) : outside K (num c m) m = false := by
  unfold outside
  cases h : Nat.ble m K.p
  · rfl
  · have hm := Nat.ble_eq.mp h
    have e := num_add c m (K.p - m)
    rw [show m + (K.p - m) = K.p by omega] at e
    have hl := num_lt (c := shift c m) (fun u => H.cls _) (K.p - m)
    have h1 : Nat.ble (Nat.mul (Nat.succ (num c m)) (Nat.pow 5 (Nat.sub K.p m))) K.lo = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq, Nat.not_le]
      show K.lo < (num c m + 1) * 5 ^ (K.p - m)
      rw [Nat.add_mul, one_mul]; have := H.lo; omega
    have h2 : Nat.ble K.hi (Nat.mul (num c m) (Nat.pow 5 (Nat.sub K.p m))) = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq, Nat.not_le]
      show num c m * 5 ^ (K.p - m) < K.hi
      have := H.hi; omega
    show Bool.rec _ _ (Nat.ble (Nat.mul (Nat.succ (num c m)) (Nat.pow 5 (Nat.sub K.p m))) K.lo) = false
    rw [h1]; exact h2

theorem walk_ok (hU : K.uss.all (Layout (4 * n + 1)) = true) (H : WOK n K c p g) (hn : 5 ≤ n) :
    ∀ (j m acc : ℕ) (P G C : List Tr), m + j = n - 1 → LtF (2 ^ (5 * (4 * n + 1))) P j → LtF (2 ^ (5 * (4 * n + 1))) G j →
      LtF (2 ^ (5 * (4 * n + 1))) C j → cntF P j (shift c m) = p → cntF G j (shift c m) = g → Miss C j (shift c m) →
      K.A + ∑ r ∈ range (m - 2), win n K.Ft c r ≤ acc → walk K j (num c m) m acc P G C = true → p ≤ g + K.T
  | 0, m, acc, P, G, C, hm, bP, bG, bC, hP, hG, hC, ha, h => by
    have : m = n - 1 := by omega
    subst this
    exact leaf_ok hU H hn bP bG bC hP hG hC (by rw [show n - 1 - 2 = n - 3 by omega] at ha; exact ha) h
  | j + 1, m, acc, P, G, C, hm, bP, bG, bC, hP, hG, hC, ha, h => by
    have hc := H.cls
    rw [walk_succ] at h
    have h1 := all5_ok h (c m) (hc m)
    have hsum : K.A + ∑ r ∈ range (m + 1 - 2), win n K.Ft c r ≤
        (Bool.rec (motive := fun _ => ℕ) acc (Nat.add acc (cap K.Ft (Nat.mod (num c (m + 1)) 125))) (Nat.ble 2 m) : ℕ) := by
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · have : Nat.ble 2 m = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
        rw [this, show m + 1 - 2 = 0 by omega]; rw [show m - 2 = 0 by omega] at ha; exact ha
      · rw [Nat.ble_eq.mpr h2]
        show _ ≤ acc + cap K.Ft (num c (m + 1) % 125)
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        rw [show k + 2 + 1 - 2 = k + 1 by omega, sum_range_succ]
        have : win n K.Ft c k = cap K.Ft (num c (k + 2 + 1) % 125) := by
          rw [show k + 2 + 1 = k + 3 by omega, num_window hc]
          unfold win; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this]; rw [show k + 2 - 2 = k by omega] at ha; omega
    have hN : Nat.add (Nat.mul 5 (num c m)) (c m) = num c (m + 1) := rfl
    rcases or_ok h1 with h2 | h2
    · rw [hN] at h2; rw [not_outside H (m + 1)] at h2; simp at h2
    rcases or_ok h2 with h3 | h3
    · rw [hN] at h3; rw [not_pruned hc H.canon (show m + 1 ≤ n by omega)] at h3; simp at h3
    rcases or_ok h3 with h4 | h4
    · -- too little charge can still come in
      rw [hN] at h4
      have h4' := Nat.ble_eq.mp h4
      replace h4' := le_trans (Nat.add_le_add_right hsum (K.D * (j + 3))) h4'
      have hs := H.sum
      have e : ∑ r ∈ range n, win n K.Ft c r = ∑ r ∈ range (m + 1 - 2), win n K.Ft c r + ∑ r ∈ range (n - (m + 1 - 2)), win n K.Ft c (m + 1 - 2 + r) := by
        rw [← sum_range_add]; congr 2; omega
      have hr : ∑ r ∈ range (n - (m + 1 - 2)), win n K.Ft c (m + 1 - 2 + r) ≤ (n - (m + 1 - 2)) * K.D := by
        refine le_trans (sum_le_sum (fun r _ => H.win _)) (le_of_eq ?_)
        rw [sum_const, card_range]; rfl
      have hle : (n - (m + 1 - 2)) * K.D ≤ K.D * (j + 3) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hC' : Miss (step (2 ^ c m) C) j (shift c (m + 1)) := by rw [← shift_succ]; exact Miss.step hC
    have hs : ∀ F : List Tr, cntF (step (2 ^ c m) F) j (shift c (m + 1)) = cntF F (j + 1) (shift c m) := fun F => by
      rw [← shift_succ]; exact cnt_step (shift c m) j F
    rcases or_ok h4 with h5 | h5
    · rw [hC'.ones] at h5; simp at h5
    · rw [hN] at h5
      exact walk_ok hU H hn j (m + 1) _ _ _ _ (by omega) bP.step bG.step bC.step (by rw [hs]; exact hP) (by rw [hs]; exact hG) hC' hsum h5
end sound
end FCT.Wheel
