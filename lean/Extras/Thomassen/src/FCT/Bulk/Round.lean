import FCT.Bulk.Sat

/-!
# One round of the bulk checker is sound

`round_sound`: if a set of words `Λ` is closed under the six relabellings of the nonzero digit
codes and is Kempe closed for color 1 in the labelling form (`KOne`), and lies in `L`, then it
lies in `round gt n B L`, given the per-ring-size checks (network, planes, `BlockOK`, `closOK`)
and that every generator entry is `≥ 1`.

Ours; nothing here comes from the Lean port.
-/

namespace FCT.Bulk

theorem testBit_diff (a b i : ℕ) : (diff a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold diff
  change (a ^^^ (a &&& b)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem fromDigits_congr (f g : ℕ → ℕ) : ∀ r, (∀ q < r, f q = g q) → fromDigits f r = fromDigits g r
  | 0, _ => rfl
  | r + 1, h => by
    simp only [fromDigits]; rw [fromDigits_congr f g r (fun q hq => h q (by omega)), h r (by omega)]

/-- Relabel the digit codes of a word by `π`. -/
def rl (n : ℕ) (π : ℕ → ℕ) (i : ℕ) : ℕ := fromDigits (fun q => π (digit i q)) n

theorem swp_lt {a b c : ℕ} (ha : a < 3) (hb : b < 3) (hc : c < 3) : swp a b c < 3 := by
  unfold swp; split_ifs <;> omega

theorem swp_swp {a b c : ℕ} : swp a b (swp a b c) = c := by
  unfold swp; split_ifs <;> omega

/-! ### Relabellings -/

def trIdx (n a b : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | q + 1, i => dsIdx ((b - a) * 3 ^ q) (plane n q a) (trIdx n a b q i)

theorem testBit_trAll {n a b : ℕ} (hwf : ∀ q < n, WF ((b - a) * 3 ^ q) (plane n q a)) :
    ∀ q, q ≤ n → ∀ S i, (trAll n a b q S).testBit i = S.testBit (trIdx n a b q i)
  | 0, _, S, i => rfl
  | q + 1, hq, S, i => by
    simp only [trAll, trIdx]
    rw [testBit_trAll hwf q (by omega), trq, testBit_dswap (hwf q (by omega))]

theorem trAll_spec {n a b : ℕ} (hn : n ≤ 40) (ha : a < 3) (hb : b < 3) (hok : trOK n a b = true) :
    ∀ S, ∀ i < 3 ^ n, (trAll n a b n S).testBit i = S.testBit (rl n (swp a b) i) := by
  simp only [trOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at hok
  obtain ⟨⟨hwf, hall⟩, hpl⟩ := hok
  have hT := testBit_trAll (n := n) (a := a) (b := b) hwf n le_rfl
  have key := perm_of_planes hn hT hall (g := rl n (swp a b))
    (fun i _ => fromDigits_lt _ (fun q => swp_lt ha hb (digit_lt _ _)) n) (by
      intro q hq c hc i hi
      rw [hpl q hq c hc, testBit_plane hn hq (swp_lt ha hb hc)]
      unfold rl
      rw [digit_fromDigits _ (fun q => swp_lt ha hb (digit_lt _ _)) n q hq]
      simp only [hi, true_and]
      apply decide_eq_decide.mpr
      constructor
      · intro h; rw [h, swp_swp]
      · intro h; rw [← h, swp_swp])
  intro S i hi
  rw [hT, key i hi]

theorem clos_spec {n : ℕ} (hn : n ≤ 40) (hok : closOK n = true) (S : ℕ) {i : ℕ} (hi : i < 3 ^ n)
    (h : (clos n S).testBit i = true) : ∃ π : ℕ → ℕ, (∀ c < 3, π c < 3) ∧
      (∀ c < 3, ∀ c' < 3, π c = π c' → c = c') ∧ S.testBit (rl n π i) = true := by
  simp only [closOK, Bool.and_eq_true] at hok
  obtain ⟨⟨h12, h01⟩, h02⟩ := hok
  have ht12 := trAll_spec hn (by norm_num) (by norm_num) h12
  have ht01 := trAll_spec hn (by norm_num) (by norm_num) h01
  have ht02 := trAll_spec hn (by norm_num) (by norm_num) h02
  have hrl : ∀ {a b : ℕ}, a < 3 → b < 3 → ∀ i, rl n (swp a b) i < 3 ^ n :=
    fun ha hb i => fromDigits_lt _ (fun q => swp_lt ha hb (digit_lt _ _)) n
  have inj : ∀ {a b : ℕ}, ∀ c < 3, ∀ c' < 3, swp a b c = swp a b c' → c = c' := by
    intro a b c _ c' _ h
    have := congrArg (swp a b) h; rwa [swp_swp, swp_swp] at this
  have comp : ∀ {a b a' b' : ℕ}, a' < 3 → b' < 3 → ∀ i,
      rl n (swp a b) (rl n (swp a' b') i) = rl n (fun c => swp a b (swp a' b' c)) i := by
    intro a b a' b' ha' hb' i
    unfold rl
    exact fromDigits_congr _ _ n (fun q hq => by
      rw [digit_fromDigits _ (fun q => swp_lt ha' hb' (digit_lt _ _)) n q hq])
  have bij1 : ∀ {a b : ℕ}, a < 3 → b < 3 →
      (∀ c < 3, swp a b c < 3) ∧ (∀ c < 3, ∀ c' < 3, swp a b c = swp a b c' → c = c') :=
    fun ha hb => ⟨fun c hc => swp_lt ha hb hc, inj⟩
  have bij2 : ∀ {a b a' b' : ℕ}, a < 3 → b < 3 → a' < 3 → b' < 3 →
      (∀ c < 3, swp a b (swp a' b' c) < 3) ∧
      (∀ c < 3, ∀ c' < 3, swp a b (swp a' b' c) = swp a b (swp a' b' c') → c = c') :=
    fun ha hb ha' hb' => ⟨fun c hc => swp_lt ha hb (swp_lt ha' hb' hc), fun c hc c' hc' h =>
      inj c hc c' hc' (inj _ (swp_lt ha' hb' hc) _ (swp_lt ha' hb' hc') h)⟩
  unfold clos at h
  change (((S ||| trAll n 1 2 n S) ||| trAll n 0 1 n (S ||| trAll n 1 2 n S)) |||
    trAll n 0 2 n (S ||| trAll n 1 2 n S)).testBit i = true at h
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  rw [ht01 _ i hi, ht02 _ i hi, Nat.testBit_or, Nat.testBit_or, ht12 _ i hi,
    ht12 _ _ (hrl (by norm_num) (by norm_num) i), ht12 _ _ (hrl (by norm_num) (by norm_num) i),
    comp (by norm_num) (by norm_num), comp (by norm_num) (by norm_num)] at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h | h) | h | h
  · exact ⟨id, fun c hc => hc, fun c _ c' _ h => h, by
      have : rl n id i = i := by
        unfold rl
        exact eq_of_digits n _ _ (fromDigits_lt _ (fun q => digit_lt i q) n) hi (fun q hq =>
          digit_fromDigits (fun q => id (digit i q)) (fun q => digit_lt i q) n q hq)
      rw [this]; exact h⟩
  · exact ⟨_, (bij1 (by norm_num) (by norm_num)).1, (bij1 (by norm_num) (by norm_num)).2, h⟩
  · exact ⟨_, (bij1 (by norm_num) (by norm_num)).1, (bij1 (by norm_num) (by norm_num)).2, h⟩
  · exact ⟨_, (bij2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1,
      (bij2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2, h⟩
  · exact ⟨_, (bij1 (by norm_num) (by norm_num)).1, (bij1 (by norm_num) (by norm_num)).2, h⟩
  · exact ⟨_, (bij2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1,
      (bij2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2, h⟩

/-! ### Block removal and the round -/

section layout

variable {n : ℕ} (hn : n ≤ 40) {B : List (ℕ × ℕ)} (hB : NetWF B) {Q : ℕ → ℕ → ℕ} {Qall : ℕ}
  (hQ : ∀ q < n, ∀ c < 3, net B (plane n q c) = Q q c) (hA : net B (ones (3 ^ n)) = Qall)
include hn hB hQ hA

theorem xb_bit {j : ℕ} (hreg : regOK Q Qall n j = true) (L : ℕ) {i : ℕ} (hi : i < 3 ^ n)
    (hj : cnt i n = j) : (getBlk n j (net B L)).testBit (loc B n j i) = L.testBit i := by
  obtain ⟨h1, h2⟩ := loc_lt hn hB hQ hA hreg hi hj
  rw [testBit_getBlk]
  simp only [h2, decide_true, Bool.true_and]
  rw [show off n j + loc B n j i = beta B i by simp only [loc]; omega, testBit_net_beta hn hB hQ hA]

theorem remBlk_spec (gt : ℕ → List (List (List ℕ))) {j : ℕ} (hok : BlockOK Q Qall n j)
    (hg : ∀ G ∈ gt (mOf j), ∀ T ∈ G, ∀ s ∈ T, 1 ≤ s) (L : ℕ) {i : ℕ} (hi : i < 3 ^ n)
    (hj : cnt i n = j) :
    (remBlk gt n j (net B L)).testBit (beta B i) = true ↔
      L.testBit i = true ∧ ∀ G ∈ gt (mOf j), ∃ i', RW n j G i i' ∧ L.testBit i' = false := by
  obtain ⟨h1, h2⟩ := loc_lt hn hB hQ hA hok.1 hi hj
  have hx := xb_bit hn hB hQ hA hok.1 L hi hj
  unfold remBlk
  by_cases h0 : getBlk n j (net B L) = 0
  · have : Nat.beq (getBlk n j (net B L)) 0 = true := by rw [h0]; rfl
    simp only [this, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    rw [h0, Nat.zero_testBit] at hx
    intro h; rw [h] at hx; exact absurd hx (by simp)
  · have : Nat.beq (getBlk n j (net B L)) 0 = false := by
      rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact h0
    simp only [this]
    change ((diff _ _) <<< off n j).testBit _ = true ↔ _
    rw [Nat.testBit_shiftLeft, testBit_diff]
    simp only [ge_iff_le, h1, decide_true, Bool.true_and]
    change ((getBlk n j (net B L)).testBit (loc B n j i) &&
      !(stay n j _ _).testBit (loc B n j i)) = true ↔ _
    rw [hx, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, testBit_stay]
    apply and_congr_right; intro _
    rw [not_exists]
    apply forall_congr'; intro G
    rw [not_and]
    apply imp_congr_right; intro hG
    rw [sat_spec hn hB hQ hA hok G (hg G hG) hi hj]
    simp only [not_forall, Bool.not_eq_true]
    apply exists_congr; intro i'
    constructor
    · rintro ⟨hr, hb⟩
      refine ⟨hr, ?_⟩
      rw [xb_bit hn hB hQ hA hok.1 L (RW_lt G hi hr) ((cnt_RW G hr).trans hj)] at hb
      exact hb
    · rintro ⟨hr, hb⟩
      refine ⟨hr, ?_⟩
      rw [xb_bit hn hB hQ hA hok.1 L (RW_lt G hi hr) ((cnt_RW G hr).trans hj)]
      exact hb

omit hn hB hQ hA in
theorem remBlk_region (gt : ℕ → List (List (List ℕ))) (j X p : ℕ)
    (h : (remBlk gt n j X).testBit p = true) : off n j ≤ p ∧ p < off n j + bsize n j := by
  unfold remBlk at h
  simp only at h
  cases hb : Nat.beq (getBlk n j X) 0
  · rw [hb] at h
    change ((diff _ _) <<< off n j).testBit _ = true at h
    rw [Nat.testBit_shiftLeft, testBit_diff, testBit_getBlk] at h
    simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · rw [hb] at h; simp at h

theorem remAll_spec (gt : ℕ → List (List (List ℕ))) (hok : ∀ j, 1 ≤ j → j ≤ n → BlockOK Q Qall n j)
    (X : ℕ) {i : ℕ} (hi : i < 3 ^ n) : ∀ J, J ≤ n →
    ((remAll gt n X J).testBit (beta B i) = true ↔
      1 ≤ cnt i n ∧ cnt i n ≤ J ∧ (remBlk gt n (cnt i n) X).testBit (beta B i) = true)
  | 0, _ => by simp [remAll]; omega
  | J + 1, hJ => by
    simp only [remAll]
    change ((remAll gt n X J) ||| (remBlk gt n (J + 1) X)).testBit _ = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, remAll_spec gt hok X hi J (by omega)]
    constructor
    · rintro (⟨h1, h2, h3⟩ | h)
      · exact ⟨h1, by omega, h3⟩
      · have := remBlk_region gt (J + 1) X _ h
        have hc := (beta_region hn hB hQ hA (hok (J + 1) (by omega) hJ).1 i hi).mp this
        exact ⟨by omega, by omega, hc ▸ h⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases h : cnt i n ≤ J
      · exact Or.inl ⟨h1, h, h3⟩
      · right; rwa [show cnt i n = J + 1 by omega] at h3

/-- Kempe closedness for color 1 in labelling form: every word with `j ≥ 1` nonzero digits has a
generator list in the table all of whose reachable words stay in the set. -/
def KOne (gt : ℕ → List (List (List ℕ))) (n : ℕ) (Λ : ℕ → Prop) : Prop :=
  ∀ i, Λ i → 1 ≤ cnt i n → ∃ G ∈ gt (mOf (cnt i n)), ∀ i', RW n (cnt i n) G i i' → Λ i'

/-- Closed under the relabellings of the nonzero digits. -/
def RClosed (n : ℕ) (Λ : ℕ → Prop) : Prop :=
  ∀ i, Λ i → ∀ π : ℕ → ℕ, (∀ c < 3, π c < 3) → (∀ c < 3, ∀ c' < 3, π c = π c' → c = c') →
    Λ (rl n π i)

theorem round_sound (gt : ℕ → List (List (List ℕ))) (hok : ∀ j, 1 ≤ j → j ≤ n → BlockOK Q Qall n j)
    (hcl : closOK n = true) (hg : ∀ m, ∀ G ∈ gt m, ∀ T ∈ G, ∀ s ∈ T, 1 ≤ s)
    {Λ : ℕ → Prop} (hlt : ∀ i, Λ i → i < 3 ^ n) (hK : KOne gt n Λ) (hR : RClosed n Λ) {L : ℕ}
    (hL : ∀ i, Λ i → L.testBit i = true) : ∀ i, Λ i → (round gt n B L).testBit i = true := by
  intro i hi
  unfold round
  rw [testBit_diff, hL i hi, Bool.true_and, Bool.not_eq_true']
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  obtain ⟨π, hπ1, hπ2, hπ⟩ := clos_spec hn hcl _ (hlt i hi) hc
  set i'' := rl n π i
  have hi'' : Λ i'' := hR i hi π hπ1 hπ2
  have hlt'' := hlt i'' hi''
  rw [testBit_net _ (netWF_reverse B hB), remAll_spec hn hB hQ hA gt hok _ hlt'' n le_rfl] at hπ
  obtain ⟨h1, -, h3⟩ := hπ
  rw [remBlk_spec hn hB hQ hA gt (hok _ h1 (cnt_le _ _)) (hg _) L hlt'' rfl] at h3
  obtain ⟨G, hG, hall⟩ := hK i'' hi'' h1
  obtain ⟨i', hr, hb⟩ := h3.2 G hG
  rw [hL i' (hall i' hr)] at hb
  exact absurd hb (by simp)

end layout

end FCT.Bulk
