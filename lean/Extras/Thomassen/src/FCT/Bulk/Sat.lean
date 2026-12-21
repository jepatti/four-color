import FCT.Bulk.Stacked

/-!
# Saturation and block removal, at the level of words

`gW n j T i` applies the toggles of the generator `T` to word `i` (inside block `j`). Toggles
commute, so the words reachable from `i` by a list of generators `G` (`RW`) are the images under
sub-lists. `sat` keeps exactly the words all of whose reachable words lie in the set
(`sat_spec`), and `remBlk` removes exactly the words of block `j` that, for every labelling, reach
a word outside (`remBlk_spec`).

Ours; nothing here comes from the Lean port.
-/

namespace FCT.Bulk

/-! ### Toggles on words -/

theorem digit_togB_ne_zero {n j s i q : ℕ} (hq : q < n) :
    digit (togB n j s i) q = 0 ↔ digit i q = 0 := by
  rw [digit_togB hq]
  have := digit_lt i q
  split_ifs with h
  · have h12 : digit i q = 1 ∨ digit i q = 2 := by omega
    rcases h12 with h' | h' <;> rw [h'] <;> simp [swapc] <;> omega
  · rfl

theorem cnt_togB {n j s i : ℕ} : ∀ r, r ≤ n → cnt (togB n j s i) r = cnt i r
  | 0, _ => rfl
  | r + 1, hr => by
    simp only [cnt]
    rw [cnt_togB r (by omega)]
    by_cases h : digit i r = 0
    · rw [if_pos h, if_pos ((digit_togB_ne_zero (by omega)).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((digit_togB_ne_zero (by omega)).mp h'))]

theorem swapc_swapc {c : ℕ} (h : c < 3) : swapc (swapc c) = c := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem togB_comm {n j s t i : ℕ} (hi : i < 3 ^ n) :
    togB n j s (togB n j t i) = togB n j t (togB n j s i) := by
  apply eq_of_digits n _ _ (togB_lt (togB_lt hi)) (togB_lt (togB_lt hi))
  intro q hq
  rw [digit_togB hq, digit_togB hq, digit_togB hq, digit_togB hq, cnt_togB n le_rfl,
    cnt_togB n le_rfl, cnt_togB q (le_of_lt hq), cnt_togB q (le_of_lt hq)]
  simp only [ne_eq, digit_togB_ne_zero hq]
  split_ifs <;> first | rfl | omega

/-- Apply a generator to a word. -/
def gW (n j : ℕ) : List ℕ → ℕ → ℕ
  | [], i => i
  | s :: T, i => togB n j s (gW n j T i)

theorem gW_lt {n j : ℕ} : ∀ (T : List ℕ) {i : ℕ}, i < 3 ^ n → gW n j T i < 3 ^ n
  | [], _, hi => hi
  | _ :: T, _, hi => togB_lt (gW_lt T hi)

theorem cnt_gW {n j : ℕ} : ∀ (T : List ℕ) (i : ℕ), cnt (gW n j T i) n = cnt i n
  | [], _ => rfl
  | _ :: T, i => by simp only [gW]; rw [cnt_togB n le_rfl, cnt_gW T i]

theorem gW_togB {n j s : ℕ} : ∀ (T : List ℕ) {i : ℕ}, i < 3 ^ n →
    gW n j T (togB n j s i) = togB n j s (gW n j T i)
  | [], _, _ => rfl
  | t :: T, i, hi => by
    simp only [gW]; rw [gW_togB T hi, togB_comm (gW_lt T hi)]

theorem gW_comm {n j : ℕ} (T : List ℕ) : ∀ (U : List ℕ) {i : ℕ}, i < 3 ^ n →
    gW n j T (gW n j U i) = gW n j U (gW n j T i)
  | [], _, _ => rfl
  | s :: U, i, hi => by
    simp only [gW]; rw [gW_togB T (gW_lt U hi), gW_comm T U hi]

/-- Words reachable by sub-lists of generators. -/
def RW (n j : ℕ) : List (List ℕ) → ℕ → ℕ → Prop
  | [], i, i' => i' = i
  | T :: G, i, i' => RW n j G i i' ∨ RW n j G (gW n j T i) i'

theorem RW_lt {n j : ℕ} : ∀ (G : List (List ℕ)) {i i' : ℕ}, i < 3 ^ n → RW n j G i i' → i' < 3 ^ n
  | [], _, _, hi, h => by simp only [RW] at h; rw [h]; exact hi
  | T :: G, _, _, hi, h => h.elim (RW_lt G hi) (RW_lt G (gW_lt T hi))

theorem RW_gW {n j : ℕ} (T : List ℕ) : ∀ (G : List (List ℕ)) {i i' : ℕ}, i < 3 ^ n →
    (RW n j G (gW n j T i) i' ↔ ∃ i'', RW n j G i i'' ∧ i' = gW n j T i'')
  | [], i, i', _ => by simp [RW]
  | U :: G, i, i', hi => by
    simp only [RW]
    rw [RW_gW T G hi, gW_comm U T hi, RW_gW T G (gW_lt U hi)]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩

theorem cnt_RW {n j : ℕ} : ∀ (G : List (List ℕ)) {i i' : ℕ}, RW n j G i i' → cnt i' n = cnt i n
  | [], _, _, h => by simp only [RW] at h; rw [h]
  | T :: G, i, _, h => h.elim (cnt_RW G) (fun h => (cnt_RW G h).trans (cnt_gW T i))

/-! ### Saturation in stacked coordinates -/

section layout

variable {n : ℕ} (hn : n ≤ 40) {B : List (ℕ × ℕ)} (hB : NetWF B) {Q : ℕ → ℕ → ℕ} {Qall : ℕ}
  (hQ : ∀ q < n, ∀ c < 3, net B (plane n q c) = Q q c) (hA : net B (ones (3 ^ n)) = Qall)
include hn hB hQ hA

/-- Local position of word `i` in block `j`. -/
abbrev loc (B : List (ℕ × ℕ)) (n j i : ℕ) : ℕ := beta B i - off n j

/-- The checks of block `j`. -/
def BlockOK (Q : ℕ → ℕ → ℕ) (Qall n j : ℕ) : Prop :=
  regOK Q Qall n j = true ∧ ∀ s, 1 ≤ s → s ≤ j → togOK Q Qall n j s = true

omit hn hB hQ hA in
theorem testBit_tog_of_gt {n j s : ℕ} (h : j < s) (S b : ℕ) : (tog n j s S).testBit b = S.testBit b := by
  unfold tog
  have : Nat.ble s j = false := by
    rw [Bool.eq_false_iff]; intro h'; rw [Nat.ble_eq] at h'; omega
  simp [this]

omit hn hB hQ hA in
theorem cnt_mono (i : ℕ) : ∀ {r r'}, r ≤ r' → cnt i r ≤ cnt i r'
  | r, 0, h => by rw [Nat.le_zero.mp h]
  | r, r' + 1, h => by
    rcases Nat.lt_or_ge r (r' + 1) with h' | h'
    · have := cnt_mono i (show r ≤ r' by omega); simp only [cnt]; split_ifs <;> omega
    · rw [show r = r' + 1 by omega]

omit hn hB hQ hA in
theorem togB_of_gt {j s i : ℕ} (hi : i < 3 ^ n) (hj : cnt i n = j) (h : j < s) : togB n j s i = i := by
  apply eq_of_digits n _ _ (togB_lt hi) hi
  intro q hq
  rw [digit_togB hq, if_neg]
  rintro ⟨-, hz, hc⟩
  have h1 : cnt i (q + 1) ≤ cnt i n := cnt_mono i (by omega)
  simp only [cnt, if_neg hz] at h1
  omega

omit hn hB hQ hA in
theorem RW_refl {j : ℕ} (i : ℕ) : ∀ (G : List (List ℕ)), RW n j G i i
  | [] => rfl
  | _ :: G => Or.inl (RW_refl i G)

theorem loc_lt {j i : ℕ} (hreg : regOK Q Qall n j = true) (hi : i < 3 ^ n) (hj : cnt i n = j) :
    off n j ≤ beta B i ∧ loc B n j i < bsize n j := by
  have := (beta_region hn hB hQ hA hreg i hi).mpr hj
  exact ⟨this.1, by simp only [loc]; omega⟩

theorem testBit_tog_loc {j s : ℕ} (hok : BlockOK Q Qall n j) (hs : 1 ≤ s) {i : ℕ}
    (hi : i < 3 ^ n) (hj : cnt i n = j) (S : ℕ) :
    (tog n j s S).testBit (loc B n j i) = S.testBit (loc B n j (togB n j s i)) := by
  by_cases hsj : s ≤ j
  · have ht := hok.2 s hs hsj
    have hfb := tf_beta hn hB hQ hA ht i hi
    have hreg := (beta_region hn hB hQ hA hok.1 i hi).mpr hj
    have ht' := ht
    simp only [togOK, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at ht'
    have hwf : WF (ch n j * 2 ^ (s - 1)) (ymask n j s) := ht'.1.1.1.2
    unfold tog
    have : Nat.ble s j = true := Nat.ble_eq.mpr hsj
    simp only [this]
    rw [testBit_dswap hwf]
    unfold tfIdx at hfb
    rw [if_pos hreg] at hfb
    simp only [loc]
    congr 1
    omega
  · rw [testBit_tog_of_gt (by omega), togB_of_gt hi hj (by omega)]

theorem testBit_gapp_loc {j : ℕ} (hok : BlockOK Q Qall n j) :
    ∀ (T : List ℕ), (∀ s ∈ T, 1 ≤ s) → ∀ {i : ℕ}, i < 3 ^ n → cnt i n = j → ∀ S,
      (gapp n j T S).testBit (loc B n j i) = S.testBit (loc B n j (gW n j T i))
  | [], _, _, _, _, S => rfl
  | s :: T, hT, i, hi, hj, S => by
    simp only [gapp, gW]
    rw [testBit_gapp_loc hok T (fun s hs => hT s (List.mem_cons_of_mem _ hs)) hi hj,
      testBit_tog_loc hn hB hQ hA hok (hT s (List.mem_cons_self ..)) (gW_lt T hi)
        ((cnt_gW T i).trans hj)]

theorem sat_spec {j : ℕ} (hok : BlockOK Q Qall n j) :
    ∀ (G : List (List ℕ)), (∀ T ∈ G, ∀ s ∈ T, 1 ≤ s) → ∀ {i : ℕ}, i < 3 ^ n → cnt i n = j → ∀ S,
      (sat n j G S).testBit (loc B n j i) = true ↔
        ∀ i', RW n j G i i' → S.testBit (loc B n j i') = true
  | [], _, i, _, _, S => by simp [sat, RW]
  | T :: G, hG, i, hi, hj, S => by
    simp only [sat]
    have hT : ∀ s ∈ T, 1 ≤ s := hG T (List.mem_cons_self ..)
    have hG' : ∀ T ∈ G, ∀ s ∈ T, 1 ≤ s := fun T h => hG T (List.mem_cons_of_mem _ h)
    by_cases h0 : S = 0
    · subst h0
      simp only [Nat.beq_refl, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨i, Or.inl (RW_refl i G), by simp⟩
    · have : Nat.beq S 0 = false := by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact h0
      rw [this]
      simp only
      rw [sat_spec hok G hG' hi hj]
      simp only [RW]
      constructor
      · intro h i' hi'
        rcases hi' with hi' | hi'
        · have := h i' hi'
          change (S &&& gapp n j T S).testBit _ = true at this
          rw [Nat.testBit_and] at this
          exact (Bool.and_eq_true _ _).mp this |>.1
        · obtain ⟨x, hx, rfl⟩ := (RW_gW T G hi).mp hi'
          have := h x hx
          change (S &&& gapp n j T S).testBit _ = true at this
          rw [Nat.testBit_and, testBit_gapp_loc hn hB hQ hA hok T hT (RW_lt G hi hx)
            ((cnt_RW G hx).trans hj)] at this
          exact (Bool.and_eq_true _ _).mp this |>.2
      · intro h i' hi'
        change (S &&& gapp n j T S).testBit _ = true
        rw [Nat.testBit_and, testBit_gapp_loc hn hB hQ hA hok T hT (RW_lt G hi hi')
          ((cnt_RW G hi').trans hj)]
        exact (Bool.and_eq_true _ _).mpr ⟨h i' (Or.inl hi'),
          h _ (Or.inr ((RW_gW T G hi).mpr ⟨i', hi', rfl⟩))⟩

omit hn hB hQ hA in
theorem testBit_stay (j X b : ℕ) : ∀ (Gs : List (List (List ℕ))),
    (stay n j X Gs).testBit b = true ↔ ∃ G ∈ Gs, (sat n j G X).testBit b = true
  | [] => by simp [stay]
  | G :: Gs => by
    simp only [stay]
    change (sat n j G X ||| stay n j X Gs).testBit b = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_stay j X b Gs]
    simp

end layout

end FCT.Bulk
