module

public import Fam.Color

@[expose] public section

/-!
# Kempe chains as bracket shapes

Fix the color sum `c1`. Kempe chains of this sum cut the positions of a ring into blocks that do not cross. Going round, the
edges of sum `c1` stay in a block, and the other edges, of sum `c2` or `c3`, pair up like brackets: swapping colors on a union
of blocks changes the two edges of each pair together. A `Shape` records the pairing and whether the two edges of a pair are
equal. `window` shows that the color sums of every ring have a shape all of whose fillings come from swaps
(`Blocks.exists_shape`).
-/

namespace Fam

open Color

inductive Shape
  | nil
  | skip (w : Shape)
  | pair (w w1 : Shape) (differ : Bool)

namespace Shape

/-- one shape after the other -/
def append (v : Shape) : Shape → Shape
  | nil => v
  | skip w => skip (append v w)
  | pair w w1 t => pair (append v w) w1 t

instance : Append Shape := ⟨append⟩

@[simp] theorem append_nil (v : Shape) : v ++ nil = v := rfl
@[simp] theorem append_skip (v w : Shape) : v ++ skip w = skip (v ++ w) := rfl
@[simp] theorem append_pair (v w w1 : Shape) (t : Bool) : v ++ pair w w1 t = pair (v ++ w) w1 t := rfl
@[simp] theorem nil_append (w : Shape) : nil ++ w = w := by
  induction w with
  | nil => rfl
  | skip w ih => rw [append_skip, ih]
  | pair w w1 t ih => rw [append_pair, ih]

end Shape

/-- the colors of a bracket edge -/
def Brk (x : Color) : Prop := x = c2 ∨ x = c3

def PopOK (t : Bool) (x y : Color) : Prop := (t = false ∧ x = y) ∨ (t = true ∧ x ≠ y)

/-- the list of color sums `et` fills the shape `w` -/
inductive MS : List Color → Shape → Prop
  | nil : MS [] .nil
  | skip {et w} : MS et w → MS (et ++ [c1]) (.skip w)
  | pair {et w et1 w1 x y t} : MS et w → MS et1 w1 → Brk x → Brk y → PopOK t x y →
      MS (et ++ x :: et1 ++ [y]) (.pair w w1 t)

theorem MS.append {et w et2 w2} (h1 : MS et w) (h2 : MS et2 w2) : MS (et ++ et2) (w ++ w2) := by
  induction h2 with
  | nil => simpa using h1
  | skip _ ih => simpa [List.append_assoc] using MS.skip ih
  | pair _ h1' hx hy hp ih _ => simpa [List.append_assoc] using MS.pair ih h1' hx hy hp

theorem MS.nil_of_nil {et w} (h : MS et w) (he : et = []) : w = .nil := by
  cases h with
  | nil => rfl
  | skip _ => simp at he
  | pair _ _ _ _ _ => simp at he

/-- no edge that fills a shape has sum `0` -/
theorem MS.zero_notMem {et w} (h : MS et w) : (0 : Color) ∉ et := by
  induction h with
  | nil => simp
  | skip _ ih => simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨ih, by decide⟩
  | pair _ _ hx hy _ ih ih1 =>
    have hx' : ∀ {x}, Brk x → (0 : Color) ≠ x := by rintro _ (rfl | rfl) <;> decide
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨ih, hx' hx, ih1⟩, hx' hy⟩

/-- blocks of positions `0, …, n` for the color sum `c1`: what Kempe chains cut out -/
structure Blocks (a : ℕ → Color) (n : ℕ) (B : ℕ → ℕ → Prop) : Prop where
  equiv : Equivalence B
  ne : ∀ i < n, a i ≠ a (i + 1)
  edge : ∀ i < n, a i + a (i + 1) = c1 → B i (i + 1)
  cls : ∀ i j, i ≤ n → j ≤ n → B i j → a i + a j = 0 ∨ a i + a j = c1
  noncross : ∀ i j l m, i < j → j < l → l < m → m ≤ n → B i l → B j m → B i j

/-- a set of positions that is a union of blocks -/
def Union (n : ℕ) (B : ℕ → ℕ → Prop) (S : ℕ → Bool) : Prop := ∀ p q, p ≤ n → q ≤ n → B p q → S p = S q

/-- swap on the positions in `S` -/
def swapOn (a : ℕ → Color) (S : ℕ → Bool) (p : ℕ) : Color := if S p then a p + c1 else a p

/-- the stretch of `m` edges from position `i` has a shape all of whose fillings come from swaps inside it -/
def Swaps (a : ℕ → Color) (n : ℕ) (B : ℕ → ℕ → Prop) (i m : ℕ) : Prop :=
  ∃ w, MS (seg a i m) w ∧ ∀ et', MS et' w → ∃ S, Union n B S ∧ (∀ p, p < i ∨ i + m < p → S p = false) ∧
    S i = false ∧ S (i + m) = false ∧ et' = seg (swapOn a S) i m

theorem exists_last {P : ℕ → Prop} {i : ℕ} : ∀ {j : ℕ}, (∃ k, i ≤ k ∧ k < j ∧ P k) →
    ∃ k, i ≤ k ∧ k < j ∧ P k ∧ ∀ l, k < l → l < j → ¬ P l
  | 0, ⟨k, _, h, _⟩ => absurd h (by omega)
  | j + 1, ⟨k, h1, h2, h3⟩ => by
    by_cases hj : i ≤ j ∧ P j
    · exact ⟨j, hj.1, by omega, hj.2, fun l h h' => by omega⟩
    · have : k ≠ j := by rintro rfl; exact hj ⟨h1, h3⟩
      obtain ⟨k', a, b, c, d⟩ := exists_last (j := j) ⟨k, h1, by omega, h3⟩
      refine ⟨k', a, by omega, c, fun l h h' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | rfl
      · exact d l h h'
      · exact fun hP => hj ⟨by omega, hP⟩

theorem brk_iff {x : Color} : Brk x ↔ x ≠ 0 ∧ x ≠ c1 := by
  unfold Brk; revert x; decide

theorem type_step : ∀ {x y z : Color}, x + y ≠ 0 → x + y ≠ c1 → y + z ≠ 0 → y + z ≠ c1 → x + z = 0 ∨ x + z = c1 := by decide

theorem type_trans : ∀ {x y z : Color}, (x + y = 0 ∨ x + y = c1) → (y + z = 0 ∨ y + z = c1) → x + z = 0 ∨ x + z = c1 := by
  decide

section
variable {a : ℕ → Color} {n : ℕ} {B : ℕ → ℕ → Prop}

theorem swaps_skip {i m : ℕ} (hP : Swaps a n B i m)
    (he : a (i + m) + a (i + m + 1) = c1) : Swaps a n B i (m + 1) := by
  obtain ⟨w, hw, H⟩ := hP
  refine ⟨.skip w, by rw [seg, he]; exact .skip hw, fun et' h' => ?_⟩
  cases h' with
  | @skip e _ h0 =>
    obtain ⟨S, hU, ho, hi, hj, rfl⟩ := H _ h0
    have hj' : S (i + m + 1) = false := ho _ (by omega)
    refine ⟨S, hU, fun p hp => ho p (by omega), hi, hj', ?_⟩
    rw [seg, swapOn, swapOn, hj, hj']
    simp [he]

theorem swapOn_congr {S T : ℕ → Bool} {p : ℕ} (h : S p = T p) : swapOn a S p = swapOn a T p := by
  unfold swapOn; rw [h]

theorem pair_flip : ∀ {x y x' y' : Color} {t : Bool}, x ≠ 0 ∧ x ≠ c1 → y ≠ 0 ∧ y ≠ c1 → x' ≠ 0 ∧ x' ≠ c1 → y' ≠ 0 ∧ y' ≠ c1 →
    ((t = false ∧ x = y) ∨ (t = true ∧ x ≠ y)) → ((t = false ∧ x' = y') ∨ (t = true ∧ x' ≠ y')) →
    ∃ b : Bool, x' = x + (if b then c1 else 0) ∧ y' = y + (if b then c1 else 0) := by decide

theorem swaps_pair {i m r : ℕ} (h0 : Swaps a n B i m) (h1 : Swaps a n B (i + m + 1) r)
    (hx : Brk (a (i + m) + a (i + m + 1))) (hy : Brk (a (i + m + 1 + r) + a (i + m + 1 + r + 1)))
    (hin : ∀ p q, i + m + 1 ≤ p → p ≤ i + m + 1 + r → q ≤ n → (q < i + m + 1 ∨ i + m + 1 + r < q) → ¬ B p q)
    (hs : Equivalence B) : Swaps a n B i (m + 1 + r + 1) := by
  obtain ⟨w0, hw0, H0⟩ := h0
  obtain ⟨w1, hw1, H1⟩ := h1
  have split : ∀ b : ℕ → Color, seg b i (m + 1 + r + 1) = seg b i m ++ (b (i + m) + b (i + m + 1)) :: seg b (i + m + 1) r ++
      [b (i + m + 1 + r) + b (i + m + 1 + r + 1)] := by
    intro b
    rw [seg, seg_add, seg, show i + (m + 1 + r) = i + m + 1 + r by omega, show i + (m + 1) = i + m + 1 by omega]
    simp
  have hpop : ∃ t, PopOK t (a (i + m) + a (i + m + 1)) (a (i + m + 1 + r) + a (i + m + 1 + r + 1)) := by
    by_cases h : a (i + m) + a (i + m + 1) = a (i + m + 1 + r) + a (i + m + 1 + r + 1)
    · exact ⟨false, .inl ⟨rfl, h⟩⟩
    · exact ⟨true, .inr ⟨rfl, h⟩⟩
  obtain ⟨t, ht⟩ := hpop
  refine ⟨.pair w0 w1 t, by rw [split]; exact .pair hw0 hw1 hx hy ht, fun et' h' => ?_⟩
  cases h' with
  | @pair e0 _ e1 _ x' y' _ k0 k1 hx' hy' ht' =>
    obtain ⟨S0, u0, o0, i0, j0, rfl⟩ := H0 _ k0
    obtain ⟨S1, u1, o1, i1, j1, rfl⟩ := H1 _ k1
    obtain ⟨b, hb1, hb2⟩ := pair_flip (brk_iff.1 hx) (brk_iff.1 hy) (brk_iff.1 hx') (brk_iff.1 hy') ht ht'
    let I : ℕ → Bool := fun p => decide (i + m + 1 ≤ p ∧ p ≤ i + m + 1 + r)
    let S : ℕ → Bool := fun p => (S0 p ^^ S1 p) ^^ (b && I p)
    have Iin : ∀ p, i + m + 1 ≤ p → p ≤ i + m + 1 + r → I p = true := fun p h h' => decide_eq_true ⟨h, h'⟩
    have Iout : ∀ p, p < i + m + 1 ∨ i + m + 1 + r < p → I p = false := fun p h => decide_eq_false (by omega)
    have hI : Union n B I := by
      intro p q hp hq hpq
      by_cases h1 : i + m + 1 ≤ p ∧ p ≤ i + m + 1 + r
      · by_cases h2 : i + m + 1 ≤ q ∧ q ≤ i + m + 1 + r
        · rw [Iin p h1.1 h1.2, Iin q h2.1 h2.2]
        · exact absurd hpq (hin p q h1.1 h1.2 hq (by omega))
      · by_cases h2 : i + m + 1 ≤ q ∧ q ≤ i + m + 1 + r
        · exact absurd (hs.symm hpq) (hin q p h2.1 h2.2 hp (by omega))
        · rw [Iout p (by omega), Iout q (by omega)]
    have Sl : ∀ p, p ≤ i + m → S p = S0 p := fun p hp => by
      change ((S0 p ^^ S1 p) ^^ (b && I p)) = _
      rw [o1 p (by omega), Iout p (by omega)]; simp
    have Sr : ∀ p, i + m + 1 ≤ p → p ≤ i + m + 1 + r → S p = (S1 p ^^ b) := fun p hp hp' => by
      change ((S0 p ^^ S1 p) ^^ (b && I p)) = _
      rw [o0 p (by omega), Iin p hp hp']; simp
    have So : ∀ p, p < i ∨ i + m + 1 + r < p → S p = false := fun p hp => by
      change ((S0 p ^^ S1 p) ^^ (b && I p)) = _
      rw [o0 p (by omega), o1 p (by omega), Iout p (by omega)]; simp
    refine ⟨S, ?_, fun p hp => So p (by omega), by rw [Sl i (by omega)]; exact i0, So _ (by omega), ?_⟩
    · intro p q hp hq hpq
      change ((S0 p ^^ S1 p) ^^ (b && I p)) = ((S0 q ^^ S1 q) ^^ (b && I q))
      rw [u0 p q hp hq hpq, u1 p q hp hq hpq, hI p q hp hq hpq]
    · rw [split]
      have e1 : seg (swapOn a S) i m = seg (swapOn a S0) i m := seg_congr fun k hk => by
        rw [swapOn_congr (Sl (i + k) (by omega)), swapOn_congr (Sl (i + k + 1) (by omega))]
      have flip2 : ∀ x y : Color, ∀ s t b : Bool, (if (s ^^ b) then x + c1 else x) + (if (t ^^ b) then y + c1 else y) =
          (if s then x + c1 else x) + (if t then y + c1 else y) := by decide
      have e2 : seg (swapOn a S) (i + m + 1) r = seg (swapOn a S1) (i + m + 1) r := seg_congr fun k hk => by
        simp only [swapOn, Sr (i + m + 1 + k) (by omega) (by omega), Sr (i + m + 1 + k + 1) (by omega) (by omega), flip2]
      have one : ∀ x y : Color, ∀ b : Bool, x + (if b then y + c1 else y) = x + y + (if b then c1 else 0) := by decide
      have one' : ∀ x y : Color, ∀ b : Bool, (if b then x + c1 else x) + y = x + y + (if b then c1 else 0) := by decide
      have e3 : swapOn a S (i + m) + swapOn a S (i + m + 1) = x' := by
        simp only [swapOn, Sl (i + m) (by omega), Sr (i + m + 1) (by omega) (by omega), j0, i1, Bool.false_xor]
        rw [hb1]; exact one _ _ _
      have e4 : swapOn a S (i + m + 1 + r) + swapOn a S (i + m + 1 + r + 1) = y' := by
        simp only [swapOn, So (i + m + 1 + r + 1) (by omega), Sr (i + m + 1 + r) (by omega) (by omega), j1, Bool.false_xor]
        rw [hb2]; exact one' _ _ _
      rw [e1, e2, e3, e4]

/-- **Every closed stretch has a shape.** -/
theorem window (h : Blocks a n B) : ∀ m i, i + m ≤ n → (a i + a (i + m) = 0 ∨ a i + a (i + m) = c1) →
    (∀ p q, i ≤ p → p ≤ i + m → q ≤ n → (q < i ∨ i + m < q) → B p q → B p i ∨ B p (i + m)) → Swaps a n B i m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hn ht hc
  have hs := h.equiv
  obtain _ | m := m
  · exact ⟨.nil, .nil, fun et' h' => by
      cases h'; exact ⟨fun _ => false, fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩⟩
  by_cases he : a (i + m) + a (i + m + 1) = c1
  · -- the last edge stays in its block
    have hB := h.edge _ (by omega) he
    refine swaps_skip (ih m (by omega) i (by omega) ?_ ?_) he
    · exact type_trans ht (.inr (by rw [add_comm]; exact he))
    · intro p q h1 h2 hq h3 hpq
      by_cases hq' : q = i + m + 1
      · subst hq'; exact .inr (hs.trans hpq (hs.symm hB))
      · rcases hc p q h1 (by omega) hq (by omega) hpq with k | k
        · exact .inl k
        · exact .inr (hs.trans k (hs.symm hB))
  have hy0 : a (i + m) + a (i + m + 1) ≠ 0 := fun e => h.ne _ (by omega) (add_eq_zero_iff.1 e)
  by_cases hk : ∃ k, i ≤ k ∧ k < i + m + 1 ∧ B k (i + m + 1)
  · -- the block of the end point was met before
    obtain ⟨k, k1, k2, k3, k4⟩ := exists_last hk
    have hkm : k ≠ i + m := by
      rintro rfl
      rcases h.cls _ _ (by omega) (by omega) k3 with e | e
      · exact hy0 e
      · exact he e
    obtain ⟨m0, rfl⟩ := Nat.exists_eq_add_of_le k1
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show m0 + 1 ≤ m by omega)
    have hin : ∀ p q, i + m0 + 1 ≤ p → p ≤ i + m0 + 1 + r → q ≤ n → (q < i + m0 + 1 ∨ i + m0 + 1 + r < q) → ¬ B p q := by
      intro p q h1 h2 hq h3 hpq
      refine k4 p (by omega) (by omega) ?_
      by_cases e1 : q = i + m0
      · subst e1; exact hs.trans hpq k3
      by_cases e2 : q = i + (m0 + 1 + r) + 1
      · subst e2; exact hpq
      rcases Nat.lt_or_ge q (i + m0) with e3 | e3
      · exact hs.trans hpq (hs.trans (h.noncross q (i + m0) p _ e3 (by omega) (by omega) (by omega) (hs.symm hpq) k3) k3)
      · exact hs.trans (hs.symm (h.noncross (i + m0) p _ q (by omega) (by omega) (by omega) hq k3 hpq)) k3
    have hx0 : a (i + m0) + a (i + m0 + 1) ≠ 0 := fun e => h.ne _ (by omega) (add_eq_zero_iff.1 e)
    have hx1 : a (i + m0) + a (i + m0 + 1) ≠ c1 := fun e =>
      hin (i + m0 + 1) (i + m0) (by omega) (by omega) (by omega) (by omega) (hs.symm (h.edge _ (by omega) e))
    have hkt := h.cls _ _ (by omega) (by omega) k3
    rw [show i + (m0 + 1 + r) = i + m0 + 1 + r by omega] at *
    rw [show i + (m0 + 1 + r + 1) = i + m0 + 1 + r + 1 by omega] at ht hc
    refine swaps_pair (ih m0 (by omega) i (by omega) ?_ ?_) (ih r (by omega) _ (by omega) ?_ ?_)
      (brk_iff.2 ⟨hx0, hx1⟩) (brk_iff.2 ⟨hy0, he⟩) hin hs
    · refine type_trans (y := a (i + m0 + 1 + r + 1)) ?_ (by rw [add_comm]; exact hkt)
      exact ht
    · intro p q h1 h2 hq h3 hpq
      by_cases e : p = i + m0
      · subst e; exact .inr (hs.refl _)
      rcases Nat.lt_or_ge q i with e1 | e1
      · rcases hc p q h1 (by omega) hq (by omega) hpq with k | k
        · exact .inl k
        · refine .inr (hs.trans k (hs.symm k3))
      · rcases Nat.lt_trichotomy q (i + m0 + 1 + r + 1) with e2 | rfl | e2
        · exact absurd (hs.symm hpq) (hin q p (by omega) (by omega) (by omega) (by omega))
        · exact .inr (hs.trans hpq (hs.symm k3))
        · rcases hc p q h1 (by omega) hq (by omega) hpq with k | k
          · exact .inl k
          · refine .inr (hs.trans k (hs.symm k3))
    · have h1 : a (i + m0 + 1) + a (i + m0) ≠ 0 := by rwa [add_comm]
      have h2 : a (i + m0 + 1) + a (i + m0) ≠ c1 := by rwa [add_comm]
      have key : ∀ x y z w : Color, x + y ≠ 0 → x + y ≠ c1 → (y + w = 0 ∨ y + w = c1) → z + w ≠ 0 → z + w ≠ c1 →
          x + z = 0 ∨ x + z = c1 := by decide
      exact key _ _ _ _ h1 h2 hkt hy0 he
    · intro p q h1 h2 hq h3 hpq; exact absurd hpq (hin p q h1 h2 hq h3)
  · -- the block of the end point is new: go back to where the block before it began
    push Not at hk
    classical
    have hf : ∃ s, i ≤ s ∧ B s (i + m) := ⟨i + m, by omega, hs.refl _⟩
    obtain ⟨s1, s2⟩ := Nat.find_spec hf
    have s3 : ∀ l, i ≤ l → l < Nat.find hf → ¬ B l (i + m) := fun l h1 h2 h3 => Nat.find_min hf h2 ⟨h1, h3⟩
    have s4 : Nat.find hf ≤ i + m := Nat.find_min' hf ⟨by omega, hs.refl _⟩
    generalize Nat.find hf = s at s1 s2 s3 s4
    have hsi : s ≠ i := by
      rintro rfl
      have t1 := h.cls _ _ (by omega) (by omega) s2
      have : a (s + m) + a (s + m + 1) = 0 ∨ a (s + m) + a (s + m + 1) = c1 :=
        type_trans (by rw [add_comm]; exact t1) ht
      exact this.elim hy0 he
    obtain ⟨m0, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ s by omega)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show m0 + 1 ≤ m by omega)
    subst hr
    rw [show i + 1 + m0 = i + m0 + 1 by omega] at *
    rw [show i + (m0 + 1 + r) = i + m0 + 1 + r by omega] at *
    rw [show i + (m0 + 1 + r + 1) = i + m0 + 1 + r + 1 by omega] at ht hc
    have hA : ∀ p q, i ≤ p → p < i + m0 + 1 → i + m0 + 1 ≤ q → q ≤ i + m0 + 1 + r → ¬ B p q := by
      intro p q h1 h2 h3 h4 hpq
      refine s3 p h1 h2 ?_
      by_cases e1 : q = i + m0 + 1
      · subst e1; exact hs.trans hpq s2
      by_cases e2 : q = i + m0 + 1 + r
      · subst e2; exact hpq
      exact hs.trans (h.noncross p _ q _ h2 (by omega) (by omega) (by omega) hpq s2) s2
    have hin : ∀ p q, i + m0 + 1 ≤ p → p ≤ i + m0 + 1 + r → q ≤ n → (q < i + m0 + 1 ∨ i + m0 + 1 + r < q) → ¬ B p q := by
      intro p q h1 h2 hq h3 hpq
      by_cases e1 : q = i + m0 + 1 + r + 1
      · subst e1; exact hk p (by omega) (by omega) hpq
      by_cases e2 : i ≤ q ∧ q < i + m0 + 1
      · exact hA q p e2.1 e2.2 h1 h2 (hs.symm hpq)
      · rcases hc p q (by omega) (by omega) hq (by omega) hpq with k | k
        · exact hA i p (by omega) (by omega) h1 h2 (hs.symm k)
        · exact hk p (by omega) (by omega) k
    have hx0 : a (i + m0) + a (i + m0 + 1) ≠ 0 := fun e => h.ne _ (by omega) (add_eq_zero_iff.1 e)
    have hx1 : a (i + m0) + a (i + m0 + 1) ≠ c1 := fun e =>
      hin (i + m0 + 1) (i + m0) (by omega) (by omega) (by omega) (by omega) (hs.symm (h.edge _ (by omega) e))
    have hst := h.cls _ _ (by omega) (by omega) s2
    refine swaps_pair (ih m0 (by omega) i (by omega) ?_ ?_) (ih r (by omega) _ (by omega) hst ?_)
      (brk_iff.2 ⟨hx0, hx1⟩) (brk_iff.2 ⟨hy0, he⟩) hin hs
    · have key : ∀ x y z w v : Color, x + y ≠ 0 → x + y ≠ c1 → (y + z = 0 ∨ y + z = c1) → z + w ≠ 0 → z + w ≠ c1 →
          (v + w = 0 ∨ v + w = c1) → v + x = 0 ∨ v + x = c1 := by decide
      exact key _ _ _ _ _ hx0 hx1 hst hy0 he ht
    · intro p q h1 h2 hq h3 hpq
      rcases Nat.lt_or_ge q i with e1 | e1
      · rcases hc p q h1 (by omega) hq (by omega) hpq with k | k
        · exact .inl k
        · exact absurd k (hk p h1 (by omega))
      · rcases Nat.lt_trichotomy q (i + m0 + 1 + r + 1) with e2 | rfl | e2
        · exact absurd hpq (hA p q h1 (by omega) (by omega) (by omega))
        · exact absurd hpq (hk p h1 (by omega))
        · rcases hc p q h1 (by omega) hq (by omega) hpq with k | k
          · exact .inl k
          · exact absurd k (hk p h1 (by omega))
    · intro p q h1 h2 hq h3 hpq; exact absurd hpq (hin p q h1 h2 hq h3)

/-- **The whole ring has a shape**: positions `0` and `n` are the same face. -/
theorem Blocks.exists_shape (h : Blocks a n B) (h0 : a 0 = a n) :
    ∃ w, MS (seg a 0 n) w ∧ ∀ et', MS et' w → ∃ S, Union n B S ∧ et' = seg (swapOn a S) 0 n := by
  obtain ⟨w, hw, H⟩ := window h n 0 (by omega) (by rw [Nat.zero_add, ← h0]; exact .inl (add_self _))
    (fun p q _ _ hq h3 _ => by omega)
  exact ⟨w, hw, fun et' h' => let ⟨S, h1, _, _, _, h2⟩ := H et' h'; ⟨S, h1, h2⟩⟩

end

end Fam
