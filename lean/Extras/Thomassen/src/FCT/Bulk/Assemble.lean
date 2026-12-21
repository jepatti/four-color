import FCT.Bulk.GluePlan

/-!
# Bulk certificate ⇒ `DRedX`

The initial set `L 0` = proper words minus the glued good set contains the words of every
admissible `Λ` (proper ring vectors, none good); each kernel-checked round keeps them
(`round_sound` with `kone_of_kclosed`, `rclosed_of_perm`); the last set is empty.

Ours; nothing here comes from the Lean port.
-/

namespace FCT.Bulk

open Glue

/-- Xor of the first `r` digits (as nonzero digits `code + 1`). -/
def Xw (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Xw w r ^^^ (digit w r + 1)

theorem Xw_lt (w : ℕ) : ∀ r, Xw w r < 4
  | 0 => by simp [Xw]
  | r + 1 => xor_lt4 (Xw_lt w r) (by have := digit_lt w r; omega)

theorem xorPl_step : ∀ X d : Fin 4, d.val < 3 →
    ((X.val = 1 ∧ d.val = 0) ∨ (X.val = 2 ∧ d.val = 1) ∨ (X.val = 3 ∧ d.val = 2) ↔
      X.val ^^^ (d.val + 1) = 0) ∧
    ((X.val = 0 ∧ d.val = 0) ∨ (X.val = 3 ∧ d.val = 1) ∨ (X.val = 2 ∧ d.val = 2) ↔
      X.val ^^^ (d.val + 1) = 1) ∧
    ((X.val = 3 ∧ d.val = 0) ∨ (X.val = 0 ∧ d.val = 1) ∨ (X.val = 1 ∧ d.val = 2) ↔
      X.val ^^^ (d.val + 1) = 2) ∧
    ((X.val = 2 ∧ d.val = 0) ∨ (X.val = 1 ∧ d.val = 1) ∨ (X.val = 0 ∧ d.val = 2) ↔
      X.val ^^^ (d.val + 1) = 3) := by decide

theorem xorPl_spec {n : ℕ} (hn : n ≤ 40) : ∀ r, r ≤ n → ∀ w,
    (xorPl n r).1.testBit w = decide (w < 3 ^ n ∧ Xw w r = 0) ∧
    (xorPl n r).2.1.testBit w = decide (w < 3 ^ n ∧ Xw w r = 1) ∧
    (xorPl n r).2.2.1.testBit w = decide (w < 3 ^ n ∧ Xw w r = 2) ∧
    (xorPl n r).2.2.2.testBit w = decide (w < 3 ^ n ∧ Xw w r = 3)
  | 0, _, w => by simp [xorPl, Xw, testBit_ones]
  | r + 1, hr, w => by
    have ih := xorPl_spec hn r (by omega) w
    rcases h : xorPl n r with ⟨a0, a1, a2, a3⟩
    rw [h] at ih
    obtain ⟨i0, i1, i2, i3⟩ := ih
    simp only [xorPl, h]
    have hq : r < n := by omega
    simp only [Nat.lor, Nat.land]
    change (a1 &&& plane n r 0 ||| (a2 &&& plane n r 1 ||| a3 &&& plane n r 2)).testBit w = _ ∧
      (a0 &&& plane n r 0 ||| (a3 &&& plane n r 1 ||| a2 &&& plane n r 2)).testBit w = _ ∧
      (a3 &&& plane n r 0 ||| (a0 &&& plane n r 1 ||| a1 &&& plane n r 2)).testBit w = _ ∧
      (a2 &&& plane n r 0 ||| (a1 &&& plane n r 1 ||| a0 &&& plane n r 2)).testBit w = _
    simp only [Nat.testBit_or, Nat.testBit_and, i0, i1, i2, i3, testBit_plane hn hq (by norm_num : 0 < 3),
      testBit_plane hn hq (by norm_num : 1 < 3), testBit_plane hn hq (by norm_num : 2 < 3), Xw]
    have hs := xorPl_step ⟨Xw w r, Xw_lt w r⟩ ⟨digit w r, by have := digit_lt w r; omega⟩
      (digit_lt w r)
    simp only at hs
    obtain ⟨s0, s1, s2, s3⟩ := hs
    by_cases hw : w < 3 ^ n
    · simp only [hw, true_and]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact s0
      · rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact s1
      · rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact s2
      · rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact s3
    · simp [hw]


theorem ringVec_of_proper {n : ℕ} {v : List ℕ} (hl : v.length = n + 1) (h4 : ∀ d ∈ v, d < 4)
    (hp : FCT.Dred.properV (n + 1) v = true) : RingVec n v := by
  simp only [FCT.Dred.properV, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hp
  refine ⟨hl, h4, fun p h1 h2 => ?_, ?_⟩
  · have := hp p (by omega)
    rw [show (p + (n + 1) - 1) % (n + 1) = p - 1 by
      rw [show p + (n + 1) - 1 = (p - 1) + (n + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]] at this
    rwa [ne_eq, Nat.xor_eq_zero_iff]
  · have := hp 0 (by omega)
    rw [show (0 + (n + 1) - 1) % (n + 1) = n by rw [Nat.mod_eq_of_lt (by omega)]; omega] at this
    rwa [ne_eq, Nat.xor_eq_zero_iff]

theorem xtele : ∀ a b c : Fin 4, b.val ^^^ c.val ^^^ (a.val ^^^ b.val) = a.val ^^^ c.val := by decide

theorem Xw_dI {n : ℕ} {v : List ℕ} (hv : RingVec n v) : ∀ r, r ≤ n →
    Xw (dI v n) r = Dred.get v r ^^^ Dred.get v 0
  | 0, _ => by simp [Xw]
  | r + 1, hr => by
    obtain ⟨hl, h4, hp, hp0⟩ := hv
    simp only [Xw]
    rw [Xw_dI ⟨hl, h4, hp, hp0⟩ r (by omega), digit_dI h4 hp (show r < n by omega)]
    have h0 := hp (r + 1) (by omega) hr
    simp only [Nat.add_sub_cancel] at h0
    rw [show (Dred.get v (r + 1) ^^^ Dred.get v r) - 1 + 1 = Dred.get v (r + 1) ^^^ Dred.get v r by omega]
    exact xtele ⟨_, get_lt4 h4 (r + 1)⟩ ⟨_, get_lt4 h4 r⟩ ⟨_, get_lt4 h4 0⟩

theorem valid_word {n : ℕ} (hn : n ≤ 40) {v : List ℕ} (hv : RingVec n v) :
    (valid n).testBit (dI v n) = true := by
  have hlt : dI v n < 3 ^ n := dI_lt hv.2.1 hv.2.2.1
  unfold valid
  rw [testBit_diff, testBit_ones, (xorPl_spec hn n le_rfl _).1, Xw_dI hv n le_rfl]
  have := hv.2.2.2
  simp only [hlt, decide_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
    true_implies]
  rw [Nat.xor_comm]; exact this

/-- **Bulk certificate ⇒ reducibility interface.** -/
theorem bulk_dredX (C : FCT.Dred.Conf) {n W : ℕ} (hk : C.k = n + 1) (hkF : C.k ≤ C.nF)
    (hn : n ≤ 40) {B : List (ℕ × ℕ)} (hB : NetWF B) {Q : ℕ → ℕ → ℕ} {Qall : ℕ}
    (hQ : ∀ q < n, ∀ c < 3, net B (plane n q c) = Q q c) (hA : net B (ones (3 ^ n)) = Qall)
    (gt : ℕ → List (List (List ℕ)))
    (hgt : ∀ j ≤ n, ∀ l ∈ ncAux (mOf j), gensOf (mOf j) l ∈ gt (mOf j))
    (hg1 : ∀ m, ∀ G ∈ gt m, ∀ T ∈ G, ∀ s ∈ T, 1 ≤ s)
    (hok : ∀ j, 1 ≤ j → j ≤ n → BlockOK Q Qall n j) (hcl : closOK n = true)
    {ops : List (ℕ × ℕ × ℕ)} {xs : List ℕ} {sw : List (ℕ × ℕ)}
    (hplan : planOK C.pairs W (n + 1) ops xs sw = true)
    (L : ℕ → ℕ) (T : ℕ) (h0 : diff (valid n) (good W (n + 1) ops sw) = L 0)
    (hstep : ∀ t < T, round gt n B (L t) = L (t + 1)) (hT : L T = 0) : FCT.Dred.DRedX C := by
  intro Λ hK hP hl hng v hv
  have hΛ : ∀ v, Λ v → RingVec n v := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := hl v hv
    rw [hk] at h1 h3
    exact ringVec_of_proper h1 h2 h3
  set Λw := wordsOf n Λ
  have hlt : ∀ i, Λw i → i < 3 ^ n := by
    rintro _ ⟨u, hu, rfl⟩; exact dI_lt (hΛ u hu).2.1 (hΛ u hu).2.2.1
  have hKO := kone_of_kclosed hgt hK hΛ
  have hRC := rclosed_of_perm hΛ hP
  have hL0 : ∀ i, Λw i → (L 0).testBit i = true := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← h0, testBit_diff, valid_word hn (hΛ u hu), Bool.true_and, Bool.not_eq_true']
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    have hu' := hΛ u hu
    have : C.Good u := glue_good hplan hk hkF (by simpa using hu') (by simpa using hc)
    exact hng u hu this
  have hall : ∀ t, t ≤ T → ∀ i, Λw i → (L t).testBit i = true := by
    intro t
    induction t with
    | zero => intro _; exact hL0
    | succ t ih =>
      intro ht
      rw [← hstep t (by omega)]
      exact round_sound hn hB hQ hA gt hok hcl hg1 hlt hKO hRC (ih (by omega))
  have := hall T le_rfl _ ⟨v, hv, rfl⟩
  rw [hT] at this
  simp at this

end FCT.Bulk
