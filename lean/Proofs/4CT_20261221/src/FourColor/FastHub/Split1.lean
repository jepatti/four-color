import FourColor.FastHub.PreSort

/-!
# Checking one heavy packed check in pieces

`fast1` runs the one-sided search `chk1Rec` over the target rules that straddle the part.  At the top node the
search takes each straddling rule in turn (the rule applies) and then skips it.  The lemmas below show that the
search succeeds once every one of these top-level "take" branches succeeds, so a check whose kernel evaluation is
too large for one declaration can be checked as several theorems, each over a range of branches (`grp1`), and joined
with `grp1_join`.  Splitting a heavy check into pieces is inspired by R. D. Barish's Lean 4 proof
(RBarish-UTokyo/FourColorTheorem-Lean4, commit 20fa345); no code is taken from it.
-/

namespace FourColor.FastHub

/-- A filler rule for `List.getD`. -/
def dRule : Rule := (Part.nil, 0, 0)

/-- The top-level branch of `chk1Rec` that takes the rule `r`; true when the node is cut by the count test. -/
def take1 (K : Kc) (redc : Part → ℕ → Bool) (m : ℕ) (p : Part) (pc : ℕ) (r : Rule)
    (rt rs ru : List Rule) (nt : ℕ) : Bool :=
  Nat.blt (lenB rt) nt ||
    cond (isD (cmpB K.lw pc r.2.1)) false
      (pr1S K redc (chk1Rec K redc m) (p.meet r.1) (meetB K.kw K.rw pc r.2.2) rt rs ru nt)

/-- The one-sided search succeeds once every top-level take branch succeeds. -/
theorem chk1Rec_of_take (K : Kc) (redc : Part → ℕ → Bool) (p : Part) (pc : ℕ) (rs : List Rule) (nt : ℕ) :
    ∀ (rt ru : List Rule) (m : ℕ), rt.length < m →
      (∀ k, k < rt.length →
        take1 K redc (m - k - 1) p pc (rt.getD k dRule) (rt.drop (k + 1)) rs
          ((rt.take k).reverse ++ ru) nt = true) →
      chk1Rec K redc m p pc rt rs ru nt = true := by
  intro rt
  induction rt with
  | nil =>
    intro ru m hm _
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    rfl
  | cons r rt ih =>
    intro ru m hm hk
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    have h0 := hk 0 (by simp)
    have h1 := ih (r :: ru) m' (by simp at hm; omega) (fun k hk' => by
      have := hk (k + 1) (by simp; omega)
      simpa [Nat.add_sub_cancel, List.take_succ_cons, List.reverse_cons, List.append_assoc] using this)
    simp only [Nat.sub_zero, Nat.add_sub_cancel, List.getD_cons_zero, List.drop_succ_cons,
      List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append] at h0
    show node1B K redc (chk1Rec K redc m') p pc (r :: rt) rs ru nt = true
    simp only [node1B, branch1B]
    cases hb : Nat.blt (lenB rt) nt with
    | true => rfl
    | false =>
      simp only [take1, hb, Bool.false_or] at h0
      simp only [Bool.cond_false, h0, h1, Bool.and_self]

end FourColor.FastHub

/-! ### The two-sided search -/

namespace FourColor.FastHub

/-- The top-level branch of `chk2Rec` that takes the rule `r` of the first side. -/
def take2 (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (m : ℕ) (s₁ s₂ : BS) (r : Rule) (rt₁ : List Rule)
    (i nt : ℕ) : Bool :=
  Nat.blt (lenB rt₁ + lenB s₂.target) nt ||
    cond (isD (cmpB K.lw s₁.code r.2.1)) false
      (meetBrB n K redc (chk2Rec n K redc m) s₁ s₂ r rt₁ i nt (meetB K.kw K.rw s₁.code r.2.2))

/-- Running down the rules of the first side: the search succeeds once every take branch succeeds and the
search with the first side exhausted does. -/
theorem chk2Rec_of_take (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (P : Part) (C : ℕ) (S : List Rule)
    (s₂ : BS) (i nt : ℕ) :
    ∀ (rt ru : List Rule) (m : ℕ), rt.length < m →
      (∀ k, k < rt.length →
        take2 n K redc (m - k - 1) ⟨P, C, rt.drop k, S, (rt.take k).reverse ++ ru⟩ s₂ (rt.getD k dRule)
          (rt.drop (k + 1)) i nt = true) →
      chk2Rec n K redc (m - rt.length) ⟨P, C, [], S, rt.reverse ++ ru⟩ s₂ i nt = true →
      chk2Rec n K redc m ⟨P, C, rt, S, ru⟩ s₂ i nt = true := by
  intro rt
  induction rt with
  | nil => intro ru m _ _ h; simpa using h
  | cons r rt ih =>
    intro ru m hm hk hrest
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    have h0 := hk 0 (by simp)
    have h1 := ih (r :: ru) m' (by simp at hm; omega) (fun k hk' => by
      have := hk (k + 1) (by simp; omega)
      simpa [Nat.add_sub_cancel, List.take_succ_cons, List.reverse_cons, List.append_assoc] using this)
      (by simpa [List.reverse_cons, List.append_assoc, Nat.add_sub_add_right] using hrest)
    simp only [Nat.sub_zero, Nat.add_sub_cancel, List.getD_cons_zero, List.drop_succ_cons,
      List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append] at h0
    show nodeB n K redc (chk2Rec n K redc m') ⟨P, C, r :: rt, S, ru⟩ s₂ i nt = true
    simp only [nodeB, branchB]
    cases hb : Nat.blt (lenB rt + lenB s₂.target) nt with
    | true => rfl
    | false =>
      simp only [take2, hb, Bool.false_or] at h0
      simp only [Bool.cond_false, h0, h1, Bool.and_self]

theorem chk2Rec_succ (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (m : ℕ) :
    chk2Rec n K redc (m + 1) = nodeB n K redc (chk2Rec n K redc m) := rfl

/-- Top-level branch `k` of a two-edge check: first the rules of the part, then those of its rotation. -/
def br2 (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (s : BS × BS) (i nt k : ℕ) : Bool :=
  let L3 := s.1.target.length
  let L4 := s.2.target.length
  if k < L3 then
    take2 n K redc (L3 + (L4 + 3) - k - 1)
      ⟨s.1.part, s.1.code, s.1.target.drop k, s.1.source, (s.1.target.take k).reverse⟩ s.2
      (s.1.target.getD k dRule) (s.1.target.drop (k + 1)) i nt
  else
    let j := k - L3
    take2 n K redc (L4 + 2 - j - 1)
      ⟨s.2.part, s.2.code, s.2.target.drop j, s.2.source, (s.2.target.take j).reverse⟩
      ⟨s.1.part, s.1.code, [], s.1.source, s.1.target.reverse⟩
      (s.2.target.getD j dRule) (s.2.target.drop (j + 1)) (n - i) nt

/-! ### Joining the branches, for any sorts -/

/-- The four sorts of a check (source and target rules against the part and against its rotation). -/
structure Sorts where
  a1 : SR
  a2 : SR
  a3 : SR
  a4 : SR

/-- The count `nt` of a two-edge check from its sorts, if it is not refused at once. -/
def ntS (s : Sorts) (b : ℤ) : Option ℕ :=
  match ((s.a1.n : ℤ) + (s.a2.n : ℤ)) - ((s.a3.n : ℤ) + (s.a4.n : ℤ)) + b with
  | .ofNat nt => some nt
  | .negSucc _ => none

/-- The two sides a two-edge check starts from. -/
def sides (p q : Part) (pc c2 : ℕ) (s : Sorts) : BS × BS :=
  (⟨p, pc, s.a3.st, s.a1.st, []⟩, ⟨q, c2, s.a4.st, s.a2.st, []⟩)

/-- Branches `a, …, a + c - 1` of a two-edge check succeed. -/
def grp2 (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (p q : Part) (pc c2 i : ℕ) (s : Sorts) (nt a c : ℕ) : Bool :=
  (List.range' a c).all fun k => br2 n K redc (sides p q pc c2 s) i nt k

theorem grp2_join {n : ℕ} {K : Kc} {redc : Part → ℕ → Bool} {p q : Part} {pc c2 i : ℕ} {s : Sorts}
    {nt a b c : ℕ} (h1 : grp2 n K redc p q pc c2 i s nt a b = true)
    (h2 : grp2 n K redc p q pc c2 i s nt (a + b) c = true) :
    grp2 n K redc p q pc c2 i s nt a (b + c) = true := by
  unfold grp2 at *
  rw [← List.range'_append_1, List.all_append, h1, h2]; rfl

/-- The core of a two-edge check holds once all its top-level branches do. -/
theorem fast2e_of_grp {n : ℕ} {K : Kc} {redc : Part → ℕ → Bool} {p q : Part} {pc c2 i : ℕ} {s : Sorts}
    {b : ℤ} {nt L : ℕ} (hnt : ntS s b = some nt) (hlen : s.a3.st.length + s.a4.st.length = L)
    (h : grp2 n K redc p q pc c2 i s nt 0 L = true) :
    fast2e n K redc p q pc c2 i b s.a1 s.a2 s.a3 s.a4 = true := by
  subst hlen
  unfold fast2e
  unfold ntS at hnt
  split at hnt
  · rename_i nt' hz
    cases hnt
    rw [hz]
    simp only
    have hall : ∀ k, k < _ → br2 n K redc (sides p q pc c2 s) i nt k = true := fun k hk =>
      List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨Nat.zero_le _, hk⟩)
    simp only [sides, br2] at hall
    rw [lenB_eq, lenB_eq]
    apply chk2Rec_of_take n K redc p pc _ _ i nt _ [] _ (by omega)
    · intro k hk
      have := hall k (by omega)
      simpa [hk, List.append_nil] using this
    · rw [show s.a3.st.length + (s.a4.st.length + 3) - s.a3.st.length = s.a4.st.length + 2 + 1 by omega]
      rw [chk2Rec_succ]
      simp only [nodeB, swapB, List.append_nil]
      split
      · rfl
      · apply chk2Rec_of_take n K redc q _ _ _ (n - i) nt _ [] _ (by omega)
        · intro j hj
          have := hall (s.a3.st.length + j) (by omega)
          simpa [Nat.add_sub_cancel_left] using this
        · rw [show s.a4.st.length + 2 - s.a4.st.length = 1 + 1 by omega]
          rw [chk2Rec_succ]
          simp only [nodeB, swapB]
  · cases hnt

/-- Plain two-edge check from its core. -/
theorem fast2_of_core {n : ℕ} {K : Kc} {redc : Part → ℕ → Bool} {tgt src : List Rule} {p : Part} {i : ℕ}
    {b : ℤ} (hs : (Nat.beq p.size n && Nat.ble i n) = true)
    (h : fast2e n K redc p (p.rot i) (codeQ n p) (rotB n i (codeQ n p)) i b
      (sortB K.lw (codeQ n p) src) (sortB K.lw (rotB n i (codeQ n p)) src)
      (sortB K.lw (codeQ n p) tgt) (sortB K.lw (rotB n i (codeQ n p)) tgt) = true) :
    fast2 n K redc tgt src p i b = true := by
  simp only [fast2, hs, Bool.cond_true, fast2b, fast2c]; exact h

/-- Pre-filtered two-edge check from its core. -/
theorem fast2P_of_core {n : ℕ} {K : Kc} {redc : Part → ℕ → Bool} {A ks kt : ℕ} {fs ft : List Rule}
    {p : Part} {i : ℕ} {b : ℤ} (hs : (Nat.beq p.size n && Nat.ble i n) = true)
    (hA : (inAB K.lw A (codeQ n p) && inAB K.lw A (rotB n i (codeQ n p))) = true)
    (h : fast2e n K redc p (p.rot i) (codeQ n p) (rotB n i (codeQ n p)) i b
      (sortBR K.lw (codeQ n p) fs ks []) (sortBR K.lw (rotB n i (codeQ n p)) fs ks [])
      (sortBR K.lw (codeQ n p) ft kt []) (sortBR K.lw (rotB n i (codeQ n p)) ft kt []) = true) :
    fast2P n K redc A ks fs kt ft p i b = true := by
  simp only [fast2P, hs, Bool.cond_true, fast2Pb, hA]; exact h

/-! ### The same for the one-sided search -/

/-- The count `nt` of a one-edge check from its sorts. -/
def ntS1 (a1 a3 : SR) (b : ℤ) : Option ℕ :=
  match (a1.n : ℤ) - (a3.n : ℤ) + b with
  | .ofNat nt => some nt
  | .negSucc _ => none

/-- Branches `a, …, a + c - 1` of a one-edge check succeed. -/
def grp1 (K : Kc) (redc : Part → ℕ → Bool) (p : Part) (pc : ℕ) (a1 a3 : SR) (nt a c : ℕ) : Bool :=
  (List.range' a c).all fun k =>
    take1 K redc (lenB a3.st + 2 - k - 1) p pc (a3.st.getD k dRule) (a3.st.drop (k + 1)) a1.st
      (a3.st.take k).reverse nt

theorem grp1_join {K : Kc} {redc : Part → ℕ → Bool} {p : Part} {pc : ℕ} {a1 a3 : SR} {nt a b c : ℕ}
    (h1 : grp1 K redc p pc a1 a3 nt a b = true) (h2 : grp1 K redc p pc a1 a3 nt (a + b) c = true) :
    grp1 K redc p pc a1 a3 nt a (b + c) = true := by
  unfold grp1 at *
  rw [← List.range'_append_1, List.all_append, h1, h2]; rfl

theorem fast1c_of_grp {K : Kc} {redc : Part → ℕ → Bool} {p : Part} {pc : ℕ} {a1 a3 : SR} {b : ℤ}
    {nt L : ℕ} (hnt : ntS1 a1 a3 b = some nt) (hlen : a3.st.length = L)
    (h : grp1 K redc p pc a1 a3 nt 0 L = true) : fast1c K redc p pc b a1 a3 = true := by
  subst hlen
  unfold fast1c
  unfold ntS1 at hnt
  split at hnt
  · rename_i nt' hz
    cases hnt
    rw [hz]
    simp only
    apply chk1Rec_of_take K redc p pc _ nt _ [] _ (by rw [lenB_eq]; omega)
    intro k hk
    have := List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simpa using this
  · cases hnt

theorem fast1_of_core {n : ℕ} {K : Kc} {redc : Part → ℕ → Bool} {tgt src : List Rule} {p : Part} {b : ℤ}
    (hs : Nat.beq p.size n = true)
    (h : fast1c K redc p (codeQ n p) b (sortB K.lw (codeQ n p) src) (sortB K.lw (codeQ n p) tgt) = true) :
    fast1 n K redc tgt src p b = true := by
  simp only [fast1, hs, Bool.cond_true, fast1b]; exact h

theorem fast1P_of_core {n : ℕ} {K : Kc} {redc : Part → ℕ → Bool} {A ks kt : ℕ} {fs ft : List Rule}
    {p : Part} {b : ℤ} (hs : Nat.beq p.size n = true) (hA : inAB K.lw A (codeQ n p) = true)
    (h : fast1c K redc p (codeQ n p) b (sortBR K.lw (codeQ n p) fs ks []) (sortBR K.lw (codeQ n p) ft kt []) = true) :
    fast1P n K redc A ks fs kt ft p b = true := by
  simp only [fast1P, hs, Bool.cond_true, fast1Pb, hA]; exact h

end FourColor.FastHub
