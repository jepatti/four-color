import FourColor.FastHub.Check
set_option autoImplicit false
/-! Per-module rule pre-filter for the packed hub checks.

Every check of a hub module sorts the whole packed rule list against its part. When all parts of a
module lie inside one packed set `A` (bitwise), a rule that is disjoint from `A` is disjoint from
each part, and a rule that contains `A` contains each part. So the list is sorted once against `A`
(`preB`), and each check then sorts only the rules that straddle `A`, starting from the count of
those that contain it. -/
namespace FourColor.FastHub

/-- Sort packed rules against a packed set: count of rules containing it, rules straddling it
(in order). -/
def preB (lw A : ℕ) (l : List Rule) : ℕ × List Rule :=
  @List.rec Rule (fun _ => ℕ × List Rule) (0, [])
    (fun x _ ih => match cmpB lw A x.2.1, ih with
      | .subset, (k, f) => (Nat.succ k, f)
      | .straddle, (k, f) => (k, x :: f)
      | .disjoint, kf => kf) l

/-- Every range lane of a packed part is non-empty. -/
def laneOkB (lw a : ℕ) : Bool :=
  match cmpB lw a a with
  | .subset => true
  | _ => false

/-- The five-bit lane fold of `cmpB`. -/
def zB (m : ℕ) : ℕ := m ||| (m >>> 1) ||| (m >>> 2) ||| (m >>> 3) ||| (m >>> 4)

theorem cmpB_eq (lw a c : ℕ) :
    cmpB lw a c = cond (Nat.beq (zB (a &&& c) &&& lw) lw)
      (cond (Nat.beq (a &&& c) a) .subset .straddle) .disjoint := rfl

theorem testBit_zB (m j : ℕ) : (zB m).testBit j =
    (m.testBit j || m.testBit (1 + j) || m.testBit (2 + j) || m.testBit (3 + j) ||
      m.testBit (4 + j)) := by
  simp only [zB, Nat.testBit_or, Nat.testBit_shiftRight]

/-- Bitwise inclusion. -/
def BSub (x y : ℕ) : Prop := ∀ j, x.testBit j = true → y.testBit j = true

theorem land_eq_left_iff (x y : ℕ) : x &&& y = x ↔ BSub x y := by
  constructor
  · intro h j hx
    have := congrArg (fun t => t.testBit j) h
    simp only [Nat.testBit_and, hx, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hx : x.testBit j with
    | false => simp
    | true => simp [h j hx]

theorem zB_mono {x y : ℕ} (h : BSub x y) : BSub (zB x) (zB y) := by
  intro j
  simp only [testBit_zB, Bool.or_eq_true]
  rintro ((((h0 | h1) | h2) | h3) | h4)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (h _ h0))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (h _ h1))))
  · exact Or.inl (Or.inl (Or.inr (h _ h2)))
  · exact Or.inl (Or.inr (h _ h3))
  · exact Or.inr (h _ h4)

theorem bsub_land {a A c : ℕ} (h : BSub a A) : BSub (a &&& c) (A &&& c) := by
  intro j hj
  rw [Nat.testBit_and, Bool.and_eq_true] at hj ⊢
  exact ⟨h j hj.1, hj.2⟩

/-- A packed part inside `A` is disjoint from what `A` is disjoint from. -/
theorem cmpB_disj_mono {lw a A c : ℕ} (h : a &&& A = a) (hA : cmpB lw A c = .disjoint) :
    cmpB lw a c = .disjoint := by
  rw [cmpB_eq] at hA ⊢
  have hz := zB_mono (bsub_land (c := c) ((land_eq_left_iff a A).1 h))
  cases h1 : Nat.beq (zB (a &&& c) &&& lw) lw with
  | false => rfl
  | true =>
    exfalso
    rw [Nat.beq_eq] at h1
    have h2 : zB (A &&& c) &&& lw = lw := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and]
      cases hl : lw.testBit j with
      | false => simp
      | true =>
        have := congrArg (fun t => t.testBit j) h1
        simp only [Nat.testBit_and, hl, Bool.and_true] at this
        simp [hz j this]
    rw [h2, Nat.beq_refl] at hA
    rw [Bool.cond_true] at hA
    revert hA
    cases Nat.beq (A &&& c) A <;> decide

/-- A packed part inside `A`, with non-empty lanes, is inside what contains `A`. -/
theorem cmpB_sub_mono {lw a A c : ℕ} (h : a &&& A = a) (ha : laneOkB lw a = true)
    (hA : cmpB lw A c = .subset) : cmpB lw a c = .subset := by
  rw [cmpB_eq] at hA ⊢
  have hAc : A &&& c = A := by
    cases h1 : Nat.beq (zB (A &&& c) &&& lw) lw <;>
      cases h2 : Nat.beq (A &&& c) A <;> simp_all
  have hac : a &&& c = a := by
    rw [← h, Nat.and_assoc, hAc]
  have hl : Nat.beq (zB a &&& lw) lw = true := by
    unfold laneOkB at ha
    rw [cmpB_eq, Nat.and_self] at ha
    cases h1 : Nat.beq (zB a &&& lw) lw with
    | true => rfl
    | false => rw [h1] at ha; simp at ha
  rw [hac, hl, Nat.beq_refl]
  rfl

theorem preB_nil (lw A : ℕ) : preB lw A [] = (0, []) := rfl

theorem preB_cons (lw A : ℕ) (x : Rule) (l : List Rule) :
    preB lw A (x :: l) = match cmpB lw A x.2.1, preB lw A l with
      | .subset, (k, f) => (Nat.succ k, f)
      | .straddle, (k, f) => (k, x :: f)
      | .disjoint, kf => kf := rfl

/-- Sorting against a part inside `A` only needs the rules straddling `A`. -/
theorem sortBR_pre {lw a A : ℕ} (h : a &&& A = a) (ha : laneOkB lw a = true) :
    ∀ (l : List Rule) (k : ℕ) (acc : List Rule),
      sortBR lw a l k acc = sortBR lw a (preB lw A l).2 (k + (preB lw A l).1) acc
  | [], k, acc => rfl
  | x :: l, k, acc => by
    have ih := sortBR_pre h ha l
    rw [preB_cons]
    cases hA : cmpB lw A x.2.1 with
    | subset =>
      have hs := cmpB_sub_mono h ha hA
      rcases hpre : preB lw A l with ⟨k0, f⟩
      rw [hpre] at ih
      simp only
      rw [sortBR_cons, hs]
      simp only
      rw [ih]; simp only; congr 1; omega
    | disjoint =>
      have hd := cmpB_disj_mono h hA
      simp only
      rw [sortBR_cons, hd]
      exact ih k acc
    | straddle =>
      rcases hpre : preB lw A l with ⟨k0, f⟩
      rw [hpre] at ih
      simp only
      rw [sortBR_cons, sortBR_cons]
      cases cmpB lw a x.2.1 with
      | subset => simp only; rw [ih]; congr 1; omega
      | straddle => exact ih k (x :: acc)
      | disjoint => exact ih k acc

theorem sortB_pre {lw a A k0 : ℕ} {l f : List Rule} (h : a &&& A = a)
    (ha : laneOkB lw a = true) (hp : preB lw A l = (k0, f)) :
    sortB lw a l = sortBR lw a f k0 [] := by
  unfold sortB
  rw [sortBR_pre h ha l 0 [], hp, Nat.zero_add]

/-- Sorting against any part inside `A` (with non-empty lanes) may start from `(k, f)`. -/
def PreOK (lw A : ℕ) (l : List Rule) (k : ℕ) (f : List Rule) : Prop :=
  ∀ a : ℕ, a &&& A = a → laneOkB lw a = true → sortB lw a l = sortBR lw a f k []

theorem preOK_of_preB {lw A k : ℕ} {l f : List Rule} (hp : preB lw A l = (k, f)) :
    PreOK lw A l k f := fun _ h ha => sortB_pre h ha hp

/-- Pre-sorting a pre-sorted list again, against a smaller set. -/
theorem preOK_chain {lw A1 A2 k1 k2 : ℕ} {l f1 f2 : List Rule} (h1 : PreOK lw A1 l k1 f1)
    (hA : Nat.beq (A2 &&& A1) A2 = true) (hp : preB lw A2 f1 = (k2, f2)) :
    PreOK lw A2 l (k1 + k2) f2 := by
  intro a h ha
  rw [Nat.beq_eq] at hA
  have h' : a &&& A1 = a := by rw [← h, Nat.and_assoc, hA]
  rw [h1 a h' ha, sortBR_pre h ha f1 k1 [], hp]

/-- The part's code lies in `A` and has non-empty lanes. -/
def inAB (lw A a : ℕ) : Bool := Nat.beq (a &&& A) a && laneOkB lw a

theorem inAB_sound {lw A a : ℕ} (h : inAB lw A a = true) :
    a &&& A = a ∧ laneOkB lw a = true := by
  simp only [inAB, Bool.and_eq_true, Nat.beq_eq] at h
  exact h

/-- `fast1b` with pre-sorted rule lists. -/
def fast1Pb (K : Kc) (redc : Part → ℕ → Bool) (A ks : ℕ) (fs : List Rule) (kt : ℕ)
    (ft : List Rule) (p : Part) (pc : ℕ) (b : ℤ) : Bool :=
  cond (inAB K.lw A pc) (fast1c K redc p pc b (sortBR K.lw pc fs ks []) (sortBR K.lw pc ft kt []))
    false

/-- `fast1` with pre-sorted rule lists. -/
def fast1P (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (A ks : ℕ) (fs : List Rule) (kt : ℕ)
    (ft : List Rule) (p : Part) (b : ℤ) : Bool :=
  cond (Nat.beq p.size n) (fast1Pb K redc A ks fs kt ft p (codeQ n p) b) false

theorem fast1P_sound {n : ℕ} {K : Kc} {redc : Part → ℕ → Bool} {tgt src : List Rule}
    {A ks kt : ℕ} {fs ft : List Rule} {p : Part} {b : ℤ}
    (hs : PreOK K.lw A src ks fs) (ht : PreOK K.lw A tgt kt ft)
    (h : fast1P n K redc A ks fs kt ft p b = true) : fast1 n K redc tgt src p b = true := by
  unfold fast1P at h
  unfold fast1
  cases hc : Nat.beq p.size n with
  | false => rw [hc] at h; exact h
  | true =>
    rw [hc] at h
    simp only [Bool.cond_true, fast1Pb] at h ⊢
    cases hin : inAB K.lw A (codeQ n p) with
    | false => rw [hin] at h; simp at h
    | true =>
      rw [hin, Bool.cond_true] at h
      obtain ⟨h1, h2⟩ := inAB_sound hin
      unfold fast1b
      rw [hs _ h1 h2, ht _ h1 h2]
      exact h

/-- `fast2b` with pre-sorted rule lists. -/
def fast2Pb (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (A ks : ℕ) (fs : List Rule) (kt : ℕ)
    (ft : List Rule) (p : Part) (pc c2 i : ℕ) (b : ℤ) : Bool :=
  cond (inAB K.lw A pc && inAB K.lw A c2)
    (fast2e n K redc p (p.rot i) pc c2 i b (sortBR K.lw pc fs ks []) (sortBR K.lw c2 fs ks [])
      (sortBR K.lw pc ft kt []) (sortBR K.lw c2 ft kt []))
    false

/-- `fast2` with pre-sorted rule lists. -/
def fast2P (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (A ks : ℕ) (fs : List Rule) (kt : ℕ)
    (ft : List Rule) (p : Part) (i : ℕ) (b : ℤ) : Bool :=
  cond (Nat.beq p.size n && Nat.ble i n)
    (fast2Pb n K redc A ks fs kt ft p (codeQ n p) (rotB n i (codeQ n p)) i b) false

theorem fast2P_sound {n : ℕ} {K : Kc} {redc : Part → ℕ → Bool} {tgt src : List Rule}
    {A ks kt : ℕ} {fs ft : List Rule} {p : Part} {i : ℕ} {b : ℤ}
    (hs : PreOK K.lw A src ks fs) (ht : PreOK K.lw A tgt kt ft)
    (h : fast2P n K redc A ks fs kt ft p i b = true) : fast2 n K redc tgt src p i b = true := by
  unfold fast2P at h
  unfold fast2
  cases hc : (Nat.beq p.size n && Nat.ble i n) with
  | false => rw [hc] at h; exact h
  | true =>
    rw [hc] at h
    simp only [Bool.cond_true, fast2Pb] at h ⊢
    cases hin : (inAB K.lw A (codeQ n p) && inAB K.lw A (rotB n i (codeQ n p))) with
    | false => rw [hin] at h; simp at h
    | true =>
      rw [hin, Bool.cond_true] at h
      rw [Bool.and_eq_true] at hin
      obtain ⟨h1, h2⟩ := inAB_sound hin.1
      obtain ⟨h3, h4⟩ := inAB_sound hin.2
      unfold fast2b fast2c
      rw [hs _ h1 h2, ht _ h1 h2, hs _ h3 h4, ht _ h3 h4]
      exact h

/-! Fast equality of rule lists, for checking a printed pre-sorted list in the kernel. -/

/-- Index of a range. -/
def rIdx : PRange → ℕ
  | .pr55 => 0 | .pr66 => 1 | .pr77 => 2 | .pr88 => 3 | .pr99 => 4
  | .pr56 => 5 | .pr67 => 6 | .pr78 => 7 | .pr89 => 8
  | .pr57 => 9 | .pr68 => 10 | .pr79 => 11
  | .pr58 => 12 | .pr69 => 13
  | .pr59 => 14

theorem rIdx_inj (a b : PRange) (h : Nat.beq (rIdx a) (rIdx b) = true) : a = b := by
  revert h; cases a <;> cases b <;> decide

/-- Equality test on parts. -/
def partBeq : Part → Part → Bool
  | .nil, .nil => true
  | .cons a b p, .cons c d q => Nat.beq (rIdx a) (rIdx c) && Nat.beq (rIdx b) (rIdx d) && partBeq p q
  | .cons6 a b p, .cons6 c d q => Nat.beq (rIdx a) (rIdx c) && Nat.beq (rIdx b) (rIdx d) && partBeq p q
  | .cons7 a b e p, .cons7 c d f q => Nat.beq (rIdx a) (rIdx c) && Nat.beq (rIdx b) (rIdx d) &&
      Nat.beq (rIdx e) (rIdx f) && partBeq p q
  | .cons8 a b e g p, .cons8 c d f h q => Nat.beq (rIdx a) (rIdx c) && Nat.beq (rIdx b) (rIdx d) &&
      Nat.beq (rIdx e) (rIdx f) && Nat.beq (rIdx g) (rIdx h) && partBeq p q
  | _, _ => false

theorem eq_of_partBeq : ∀ p q : Part, partBeq p q = true → p = q
  | .nil, .nil, _ => rfl
  | .cons a b p, .cons c d q, h => by
    simp only [partBeq, Bool.and_eq_true] at h
    rw [rIdx_inj _ _ h.1.1, rIdx_inj _ _ h.1.2, eq_of_partBeq p q h.2]
  | .cons6 a b p, .cons6 c d q, h => by
    simp only [partBeq, Bool.and_eq_true] at h
    rw [rIdx_inj _ _ h.1.1, rIdx_inj _ _ h.1.2, eq_of_partBeq p q h.2]
  | .cons7 a b e p, .cons7 c d f q, h => by
    simp only [partBeq, Bool.and_eq_true] at h
    rw [rIdx_inj _ _ h.1.1.1, rIdx_inj _ _ h.1.1.2, rIdx_inj _ _ h.1.2, eq_of_partBeq p q h.2]
  | .cons8 a b e g p, .cons8 c d f h' q, h => by
    simp only [partBeq, Bool.and_eq_true] at h
    rw [rIdx_inj _ _ h.1.1.1.1, rIdx_inj _ _ h.1.1.1.2, rIdx_inj _ _ h.1.1.2, rIdx_inj _ _ h.1.2,
      eq_of_partBeq p q h.2]
  | .nil, .cons .., h | .nil, .cons6 .., h | .nil, .cons7 .., h | .nil, .cons8 .., h => by
    simp [partBeq] at h
  | .cons .., .nil, h | .cons .., .cons6 .., h | .cons .., .cons7 .., h | .cons .., .cons8 .., h => by
    simp [partBeq] at h
  | .cons6 .., .nil, h | .cons6 .., .cons .., h | .cons6 .., .cons7 .., h | .cons6 .., .cons8 .., h => by
    simp [partBeq] at h
  | .cons7 .., .nil, h | .cons7 .., .cons .., h | .cons7 .., .cons6 .., h | .cons7 .., .cons8 .., h => by
    simp [partBeq] at h
  | .cons8 .., .nil, h | .cons8 .., .cons .., h | .cons8 .., .cons6 .., h | .cons8 .., .cons7 .., h => by
    simp [partBeq] at h

/-- Equality test on rule lists. -/
def rulesBeq : List Rule → List Rule → Bool
  | [], [] => true
  | r :: l, s :: m => Nat.beq r.2.1 s.2.1 && Nat.beq r.2.2 s.2.2 && partBeq r.1 s.1 && rulesBeq l m
  | _, _ => false

theorem eq_of_rulesBeq : ∀ l m : List Rule, rulesBeq l m = true → l = m
  | [], [], _ => rfl
  | r :: l, s :: m, h => by
    simp only [rulesBeq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨r1, r2, r3⟩ := r
    obtain ⟨s1, s2, s3⟩ := s
    simp only at h1 h2 h3
    rw [eq_of_partBeq _ _ h3, h1, h2, eq_of_rulesBeq l m h4]
  | [], _ :: _, h => by simp [rulesBeq] at h
  | _ :: _, [], h => by simp [rulesBeq] at h

/-- Check a printed pre-sort. -/
def preOkB (lw A : ℕ) (l : List Rule) (k : ℕ) (f : List Rule) : Bool :=
  match preB lw A l with
  | (k', f') => Nat.beq k' k && rulesBeq f' f

theorem preB_of_ok {lw A k : ℕ} {l f : List Rule} (h : preOkB lw A l k f = true) :
    preB lw A l = (k, f) := by
  unfold preOkB at h
  rcases hp : preB lw A l with ⟨k', f'⟩
  rw [hp] at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rw [h.1, eq_of_rulesBeq _ _ h.2]

end FourColor.FastHub
