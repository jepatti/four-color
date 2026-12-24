module

public import FCT.Meet5Chk
public import FCT.Meet5Tab
public import FCT.Meet5M0
public import FCT.Meet5M1
public import FCT.Meet5M2
public import FCT.Meet5M3
public import FCT.Meet5M4
public import FCT.Meet5M5
public import FCT.Meet5M6
public import FCT.Meet5M7

@[expose] public section

/-!
# Ring size 5: soundness of the class-mask check (`meet5`)
-/

namespace FCT.M5

open FCT.Dred FCT.Bulk

theorem all_true {α : Type} {l : List α} {p : α → Bool} (h : l.all p = true) {x : α} (hx : x ∈ l) : p x = true :=
  List.all_eq_true.1 h x hx

theorem mem_allV {a b c d e : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) (he : e < 4) :
    [a, b, c, d, e] ∈ allV := by
  refine List.mem_map.2 ⟨a + 4 * b + 16 * c + 64 * d + 256 * e, List.mem_range.2 (by omega), ?_⟩
  simp only [List.cons.injEq, and_true]
  omega

theorem ringVec4_shape {v : List ℕ} (h : RingVec 4 v) : ∃ a b c d e, v = [a, b, c, d, e] ∧
    a < 4 ∧ b < 4 ∧ c < 4 ∧ d < 4 ∧ e < 4 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧ e ≠ a := by
  obtain ⟨hl, hd, hp, hw⟩ := h
  match v, hl with
  | [a, b, c, d, e], _ =>
    refine ⟨a, b, c, d, e, rfl, hd a (by simp), hd b (by simp), hd c (by simp), hd d (by simp),
      hd e (by simp), ?_, ?_, ?_, ?_, ?_⟩
    · exact (ne_of_xor (hp 1 le_rfl (by norm_num))).symm
    · exact (ne_of_xor (hp 2 (by norm_num) (by norm_num))).symm
    · exact (ne_of_xor (hp 3 (by norm_num) (by norm_num))).symm
    · exact (ne_of_xor (hp 4 (by norm_num) le_rfl)).symm
    · exact (ne_of_xor hw).symm

theorem checkV_of {v : List ℕ} (h : RingVec 4 v) : checkV v = true := by
  obtain ⟨a, b, c, d, e, rfl, ha, hb, hc, hd, he, h1, h2, h3, h4, h5⟩ := ringVec4_shape h
  have hm := mem_allV ha hb hc hd he
  have := all_true (p := fun v => !proper5 v || checkV v) checkAll hm
  have hpr : proper5 [a, b, c, d, e] = true := by
    simp only [proper5, List.all_eq_true, List.mem_range]
    intro i hi
    interval_cases i <;> simp [Dred.get, h1, h2, h3, h4, h5]
  simpa [hpr] using this

theorem checkV_parts {v : List ℕ} (h : checkV v = true) :
    cls v < 10 ∧ rep (cls v) = canonOf v ∧ (∀ x < 4, relab v x < 4) ∧
    (∀ x < 4, ∀ y < 4, relab v x = relab v y → x = y) ∧ (canonOf v).map (inv5 v) = v ∧
    (∀ x < 4, inv5 v x < 4) ∧ (∀ x < 4, ∀ y < 4, inv5 v x = inv5 v y → x = y) ∧
    (∀ s < 5, treeB s (canonOf v) = treeB s v) ∧ pentB (canonOf v) = pentB v := by
  simp only [checkV, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, h3, fun x hx y hy e => ?_, h5, h6, fun x hx y hy e => ?_, h8, h9⟩
  · rcases h4 x hx y hy with h | h
    · simp [e] at h
    · exact h
  · rcases h7 x hx y hy with h | h
    · simp [e] at h
    · exact h

theorem lam_iff {Λ : List ℕ → Prop} (hP : PermClosed Λ) {v : List ℕ} (hv : RingVec 4 v) :
    Λ v ↔ Λ (rep (cls v)) := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, -, -⟩ := checkV_parts (checkV_of hv)
  rw [h2]
  constructor
  · intro h; exact hP _ h _ h3 h4
  · intro h; have := hP _ h _ h6 h7; rwa [h5] at this

theorem mask_ex (p : ℕ → Prop) : ∀ n, ∃ m < 2 ^ n, ∀ i < n, (m.testBit i = true ↔ p i)
  | 0 => ⟨0, by norm_num, fun i hi => absurd hi (by omega)⟩
  | n + 1 => by
    classical
    obtain ⟨m, hm, h⟩ := mask_ex p n
    by_cases hp : p n
    · refine ⟨2 ^ n + m, by rw [pow_succ]; omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i n with h1 | h1
      · rw [Nat.testBit_two_pow_add_gt h1]; exact h i h1
      · have : i = n := by omega
        subst this; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm]; simp [hp]
    · refine ⟨m, by rw [pow_succ]; omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i n with h1 | h1
      · exact h i h1
      · have : i = n := by omega
        subst this; rw [Nat.testBit_lt_two_pow hm]; simp [hp]

theorem foldl_or_bit {α : Type} (g : α → ℕ) : ∀ (l : List α) (acc j : ℕ),
    (l.foldl (fun a S => a ||| g S) acc).testBit j = true →
      acc.testBit j = true ∨ ∃ S ∈ l, (g S).testBit j = true
  | [], acc, j, h => Or.inl h
  | S :: l, acc, j, h => by
    rcases foldl_or_bit g l _ j h with h1 | ⟨T, hT, h2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨S, List.mem_cons_self .., h1⟩
    · exact Or.inr ⟨T, List.mem_cons_of_mem _ hT, h2⟩

theorem bitOf_bit {w : List ℕ} {j : ℕ} (h : (bitOf w).testBit j = true) : cls w = j := by
  rw [bitOf, Nat.one_shiftLeft, Nat.testBit_two_pow] at h
  simpa using h

theorem rep_len {i : ℕ} (hi : i < 10) : (rep i).length = 5 := by
  interval_cases i <;> rfl

open Classical in
theorem kc_clause {Λ : List ℕ → Prop} (hK : KClosed Λ) (hP : PermClosed Λ)
    (hR : ∀ w, Λ w → RingVec 4 w) {i : ℕ} (hi : i < 10) (hΛ : Λ (rep i)) {c : ℕ} (hc1 : 1 ≤ c)
    (hc3 : c ≤ 3) : ∃ r ∈ rlists, admB (rep i) c r = true ∧
      ∀ j, (maskR (rep i) c r).testBit j = true → j < 10 ∧ Λ (rep j) := by
  obtain ⟨B, hA, hfl⟩ := hK _ hΛ c hc1 hc3
  have hlen := rep_len hi
  set v := rep i with hv
  set r : List ℕ := (List.range 5).map (canon B hA.equiv) with hrdef
  have hr : ∀ a < 5, get r a = canon B hA.equiv a := fun a ha => get_map_range _ ha
  have hsame : ∀ a < 5, ∀ b < 5, (same r a b = true ↔ B a b) := by
    intro a ha b hb
    simp only [same, beq_iff_eq, hr a ha, hr b hb]
    exact ⟨rel_of_canon_eq _ _, canon_eq_of _ _⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · have h0 : canon B hA.equiv 0 = 0 := Nat.le_zero.1 (canon_le _ _ 0)
    have l1 := canon_le B hA.equiv 1
    have l2 := canon_le B hA.equiv 2
    have l3 := canon_le B hA.equiv 3
    have l4 := canon_le B hA.equiv 4
    refine List.mem_map.2 ⟨canon B hA.equiv 1 + 2 * canon B hA.equiv 2 + 6 * canon B hA.equiv 3 +
      24 * canon B hA.equiv 4, List.mem_range.2 (by omega), ?_⟩
    show _ = [canon B hA.equiv 0, canon B hA.equiv 1, canon B hA.equiv 2, canon B hA.equiv 3,
      canon B hA.equiv 4]
    simp only [List.cons.injEq, and_true, h0, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · simp only [admB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
    refine ⟨⟨⟨fun x hx => ?_, ?_⟩, fun a ha b hb => ?_⟩, fun q hq => ?_⟩
    · by_cases e : get v (x + 1) ^^^ get v x = c
      · exact Or.inr ((hsame _ (by omega) _ (by omega)).2 (hA.edge x (by omega) e))
      · exact Or.inl e
    · by_cases e : get v 0 ^^^ get v 4 = c
      · right
        have := hA.wrap (by omega) (by rw [hlen]; exact e)
        rw [hlen] at this
        exact (hsame 0 (by omega) 4 (by omega)).2 this
      · exact Or.inl e
    · by_cases e : same r a b = true
      · right
        have := hA.cls a b (by omega) (by omega) ((hsame a ha b hb).1 e)
        simpa using this
      · left; simpa using e
    · simp only [quads, List.mem_cons, List.not_mem_nil, or_false] at hq
      have key : ∀ a b l m, a < b → b < l → l < m → m < 5 →
          (same r a l && same r b m) = false ∨ same r a b = true := by
        intro a b l m h1 h2 h3 h4
        by_cases e : (same r a l && same r b m) = true
        · right
          rw [Bool.and_eq_true] at e
          exact (hsame a (by omega) b (by omega)).2 (hA.noncross a b l m h1 h2 h3 (by omega)
            ((hsame a (by omega) l (by omega)).1 e.1) ((hsame b (by omega) m (by omega)).1 e.2))
        · left; simpa using e
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        exact key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro j hj
    unfold maskR at hj
    rcases foldl_or_bit _ _ 0 j hj with h | ⟨S, hS, hb⟩
    · simp at h
    · have hcl := bitOf_bit hb
      have hS' := (List.mem_filter.1 hS).2
      have hΛf : Λ (flip5 v c S) := by
        apply hfl (fun a => S.testBit a)
        intro a b ha hb' hB
        rw [hlen] at ha hb'
        have hs := (hsame a ha b hb').2 hB
        have := all_true (all_true hS' (List.mem_range.2 ha)) (List.mem_range.2 hb')
        simp only [hs, Bool.not_true, Bool.false_or, beq_iff_eq] at this
        exact this
      have hRf := hR _ hΛf
      obtain ⟨h1, -⟩ := checkV_parts (checkV_of hRf)
      exact ⟨hcl ▸ h1, hcl ▸ (lam_iff hP hRf).1 hΛf⟩

theorem kcB_of {Λ : List ℕ → Prop} (hK : KClosed Λ) (hP : PermClosed Λ)
    (hR : ∀ w, Λ w → RingVec 4 w) {m : ℕ} (hm : ∀ i < 10, (m.testBit i = true ↔ Λ (rep i))) :
    kcB m = true := by
  unfold kcB
  rw [List.all_eq_true]
  intro x hx
  rw [List.mem_range] at hx
  rw [Bool.or_eq_true, Bool.not_eq_true']
  by_cases hb : m.testBit (x / 3) = true
  · right
    have hΛ := (hm _ (by omega)).1 hb
    obtain ⟨r, hr, hadm, hbits⟩ := kc_clause hK hP hR (i := x / 3) (by omega) hΛ (c := x % 3 + 1)
      (by omega) (by omega)
    have htab : tab.getD x [] = clausesC (rep (x / 3)) (x % 3 + 1) := by
      rw [← tab_eq]; simp [tabC, List.getD_eq_getElem?_getD, hx]
    rw [htab, List.any_eq_true]
    refine ⟨maskR (rep (x / 3)) (x % 3 + 1) r, List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, hadm⟩, rfl⟩, ?_⟩
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases h : (maskR (rep (x / 3)) (x % 3 + 1) r).testBit j
    · simp
    · obtain ⟨hj, hj'⟩ := hbits j h
      simp [(hm j hj).2 hj']
  · left; simpa using hb

theorem typesB_of {Λ : List ℕ → Prop} (hP : PermClosed Λ) (hR : ∀ w, Λ w → RingVec 4 w) {m : ℕ}
    (hm : ∀ i < 10, (m.testBit i = true ↔ Λ (rep i)))
    (ht : ∀ s < 5, ∃ v, Λ v ∧ get v s ≠ get v ((s + 2) % 5) ∧ get v s ≠ get v ((s + 3) % 5))
    (hp : ∃ v, Λ v ∧ ∃ c < 4, ∀ i < 5, get v i ≠ c) : typesB m = true := by
  unfold typesB
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · intro s hs
    obtain ⟨v, hv, h1, h2⟩ := ht s hs
    have hRv := hR _ hv
    obtain ⟨hc, hrep, -, -, -, -, -, htr, -⟩ := checkV_parts (checkV_of hRv)
    refine ⟨cls v, hc, (hm _ hc).2 ((lam_iff hP hRv).1 hv), ?_⟩
    rw [rep] at hrep
    rw [rep, hrep, htr s hs]
    simp [treeB, h1, h2]
  · obtain ⟨v, hv, c, hc4, hcv⟩ := hp
    have hRv := hR _ hv
    obtain ⟨hc, hrep, -, -, -, -, -, -, hpe⟩ := checkV_parts (checkV_of hRv)
    refine ⟨cls v, hc, (hm _ hc).2 ((lam_iff hP hRv).1 hv), ?_⟩
    rw [rep] at hrep
    rw [rep, hrep, hpe]
    simp only [pentB, List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
    exact ⟨c, hc4, fun i hi => hcv i hi⟩

theorem meetP {m1 : ℕ} (h1 : m1 < 1024) : (!validB m1 ||
    (List.range 1024).all fun m2 => (m1 &&& m2 != 0) || !validB m2) = true := by
  have hc : m1 / 128 < 8 := by omega
  interval_cases h : m1 / 128
  · exact all_true meetB0 (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact all_true meetB1 (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact all_true meetB2 (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact all_true meetB3 (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact all_true meetB4 (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact all_true meetB5 (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact all_true meetB6 (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact all_true meetB7 (List.mem_range'_1.2 ⟨by omega, by omega⟩)

/-- **Ring size 5.** Two Kempe-closed, permutation-closed sets of proper 5-ring vectors meet,
once each holds, for every position `s`, a vector whose color at `s` differs from those at
`s+2` and `s+3` (tree fillings), and a vector with at most three colors (pentagon filling). -/
theorem meet5 {Λ1 Λ2 : List ℕ → Prop} (hK1 : KClosed Λ1) (hP1 : PermClosed Λ1)
    (hR1 : ∀ v, Λ1 v → RingVec 4 v) (hK2 : KClosed Λ2) (hP2 : PermClosed Λ2)
    (hR2 : ∀ v, Λ2 v → RingVec 4 v)
    (t1 : ∀ s < 5, ∃ v, Λ1 v ∧ get v s ≠ get v ((s + 2) % 5) ∧ get v s ≠ get v ((s + 3) % 5))
    (p1 : ∃ v, Λ1 v ∧ ∃ c < 4, ∀ i < 5, get v i ≠ c)
    (t2 : ∀ s < 5, ∃ v, Λ2 v ∧ get v s ≠ get v ((s + 2) % 5) ∧ get v s ≠ get v ((s + 3) % 5))
    (p2 : ∃ v, Λ2 v ∧ ∃ c < 4, ∀ i < 5, get v i ≠ c) : ∃ v, Λ1 v ∧ Λ2 v := by
  obtain ⟨m1, hm1, e1⟩ := mask_ex (fun i => Λ1 (rep i)) 10
  obtain ⟨m2, hm2, e2⟩ := mask_ex (fun i => Λ2 (rep i)) 10
  have v1 : validB m1 = true := by
    simp [validB, kcB_of hK1 hP1 hR1 e1, typesB_of hP1 hR1 e1 t1 p1]
  have v2 : validB m2 = true := by
    simp [validB, kcB_of hK2 hP2 hR2 e2, typesB_of hP2 hR2 e2 t2 p2]
  have hne : m1 &&& m2 ≠ 0 := by
    have := meetP (show m1 < 1024 by norm_num at hm1; omega)
    simp only [v1, Bool.not_true, Bool.false_or] at this
    have := all_true this (List.mem_range.2 (show m2 < 1024 by norm_num at hm2; omega))
    simp only [v2, Bool.not_true, Bool.or_false, bne_iff_ne, ne_eq] at this
    exact this
  have : ∃ j, (m1 &&& m2).testBit j = true := by
    by_contra hc
    push Not at hc
    exact hne (Nat.eq_of_testBit_eq fun j => by simpa using hc j)
  obtain ⟨j, hj⟩ := this
  rw [Nat.testBit_and, Bool.and_eq_true] at hj
  have hj10 : j < 10 := by
    by_contra hc
    have : m1 < 2 ^ j := lt_of_lt_of_le hm1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow this] at hj
    exact absurd hj.1 (by simp)
  exact ⟨rep j, (e1 j hj10).1 hj.1, (e2 j hj10).1 hj.2⟩

end FCT.M5
