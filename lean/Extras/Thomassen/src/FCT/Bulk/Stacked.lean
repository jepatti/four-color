import FCT.Bulk.Digits

/-!
# The stacked layout, from kernel-checked plane identities

Given a network `B` (well formed), literal planes `Q q c = net B (plane n q c)` and the checks
`togOK`, `regOK`, the position `β i = netIdx B.reverse i` of word `i` in stacked coordinates
satisfies: `β i` lies in block `j` iff `i` has `j` nonzero digits (`beta_region`), and the toggle
`tog n j s` moves `β i` to `β (togB n j s i)` (`tf_beta`). No decoding of the layout is needed.

Ours; nothing here comes from the Lean port.
-/

namespace FCT.Bulk

theorem testBit_eform {n : ℕ} (hn : n ≤ 40) {j s q c : ℕ} (hs : 1 ≤ s) (hq : q < n) (hc : c < 3)
    (i : ℕ) : (eform (plane n) (ones (3 ^ n)) n j s q c).testBit i =
      decide (i < 3 ^ n ∧ digit (togB n j s i) q = c) := by
  unfold eform
  simp only [cntPl_getD]
  change ((plane n q c ^^^ (plane n q c &&& ((cntF _ _ n j) &&& ((plane n q 1 ||| plane n q 2) &&&
      cntF _ _ q (s - 1))))) ||| (plane n q (swapc c) &&& ((cntF _ _ n j) &&&
      ((plane n q 1 ||| plane n q 2) &&& cntF _ _ q (s - 1))))).testBit i = _
  have hsc : swapc c < 3 := by unfold swapc; split <;> omega
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, testBit_plane hn hq hc,
    testBit_plane hn hq hsc, testBit_plane hn hq (show 1 < 3 by norm_num),
    testBit_plane hn hq (show 2 < 3 by norm_num), testBit_cntF hn i n le_rfl,
    testBit_cntF hn i q (le_of_lt hq), digit_togB hq]
  have hd := digit_lt i q
  by_cases hi : i < 3 ^ n
  · simp only [hi, true_and]
    by_cases hj : cnt i n = j
    · by_cases hz : digit i q = 0
      · simp [hj, hz]
      · by_cases hk : cnt i q = s - 1
        · have hk' : cnt i q + 1 = s := by omega
          have h12 : digit i q = 1 ∨ digit i q = 2 := by omega
          rcases h12 with h | h <;> rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
            simp [hj, h, hk, hk', swapc, Nat.sub_add_cancel hs]
        · have hk' : ¬ cnt i q + 1 = s := by omega
          simp [hj, hz, hk, hk']
    · simp [hj]
  · simp [hi]

theorem testBit_region (n j i : ℕ) :
    (region n j).testBit i = decide (off n j ≤ i ∧ i < off n j + bsize n j) := by
  unfold region
  change (ones (bsize n j) <<< off n j).testBit i = _
  rw [Nat.testBit_shiftLeft, testBit_ones]
  by_cases h : off n j ≤ i
  · simp [h]; omega
  · simp [h]

theorem testBit_getBlk (n j X b : ℕ) :
    (getBlk n j X).testBit b = (decide (b < bsize n j) && X.testBit (off n j + b)) := by
  unfold getBlk
  change ((X >>> off n j) &&& ones (bsize n j)).testBit b = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_ones, Bool.and_comm]

/-- Index map of `togF` (for `s ≤ j`). -/
def tfIdx (n j s i : ℕ) : ℕ :=
  if off n j ≤ i ∧ i < off n j + bsize n j then
    off n j + dsIdx (ch n j * 2 ^ (s - 1)) (ymask n j s) (i - off n j)
  else i

theorem dsIdx_lt {d M b w : ℕ} (hM : M < 2 ^ w) (hMd : M <<< d < 2 ^ w) (hb : b < w) :
    dsIdx d M b < w := by
  unfold dsIdx
  split_ifs with h1 h2
  · have : (M <<< d).testBit (b + d) = true := by
      rw [Nat.testBit_shiftLeft]; simp [h1]
    exact lt_of_testBit_lt hMd this
  · omega
  · exact hb

theorem dsIdx_ge {d M b w : ℕ} (hMd : M <<< d < 2 ^ w) (hb : w ≤ b) : dsIdx d M b = b := by
  unfold dsIdx
  have hM : M < 2 ^ w := lt_of_le_of_lt (by
    rw [Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_right _ (by positivity)) hMd
  split_ifs with h1 h2
  · exact absurd (lt_of_testBit_lt hM h1) (by omega)
  · obtain ⟨hd, hm⟩ := h2
    have : (M <<< d).testBit b = true := by
      rw [Nat.testBit_shiftLeft]; simp [hd, hm]
    exact absurd (lt_of_testBit_lt hMd this) (by omega)
  · rfl

theorem testBit_togF {n j s : ℕ} (hsj : s ≤ j)
    (hwf : WF (ch n j * 2 ^ (s - 1)) (ymask n j s))
    (hrng : ymask n j s <<< (ch n j * 2 ^ (s - 1)) < 2 ^ bsize n j) (X i : ℕ) :
    (togF n j s X).testBit i = X.testBit (tfIdx n j s i) := by
  have hM : ymask n j s < 2 ^ bsize n j := lt_of_le_of_lt (by
    rw [Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_right _ (by positivity)) hrng
  unfold togF tog
  have hb : Nat.ble s j = true := Nat.ble_eq.mpr hsj
  simp only [hb]
  change ((X ^^^ (X &&& region n j)) ||| (dswap (getBlk n j X) _ _ <<< off n j)).testBit i = _
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, testBit_region, Nat.testBit_shiftLeft]
  unfold tfIdx
  by_cases hr : off n j ≤ i ∧ i < off n j + bsize n j
  · rw [if_pos hr]
    simp only [hr, decide_true, Bool.and_true, Bool.xor_self, Bool.false_or, ge_iff_le, hr.1,
      Bool.true_and]
    rw [testBit_dswap hwf, testBit_getBlk]
    have := dsIdx_lt (b := i - off n j) hM hrng (by omega)
    simp [this]
  · rw [if_neg hr]
    simp only [hr, decide_false, Bool.and_false, Bool.xor_false]
    by_cases h1 : off n j ≤ i
    · have h2 : bsize n j ≤ i - off n j := by omega
      simp only [ge_iff_le, h1, decide_true, Bool.true_and]
      rw [testBit_dswap hwf, dsIdx_ge hrng h2, testBit_getBlk]
      simp [show ¬ (i - off n j < bsize n j) by omega]
    · simp [h1]

theorem cntF_congr {pl pl' : ℕ → ℕ → ℕ} (all : ℕ) {n : ℕ}
    (h : ∀ q < n, ∀ c < 3, pl q c = pl' q c) : ∀ r, r ≤ n → ∀ t, cntF pl all r t = cntF pl' all r t
  | 0, _, t => rfl
  | r + 1, hr, t => by
    simp only [cntF]
    rw [cntF_congr all h r (by omega), cntF_congr all h r (by omega),
      h r (by omega) 0 (by norm_num), h r (by omega) 1 (by norm_num), h r (by omega) 2 (by norm_num)]

theorem eform_congr {pl pl' : ℕ → ℕ → ℕ} {all n : ℕ} (h : ∀ q < n, ∀ c < 3, pl q c = pl' q c)
    {j s q c : ℕ} (hq : q < n) (hc : c < 3) : eform pl all n j s q c = eform pl' all n j s q c := by
  have hsc : swapc c < 3 := by unfold swapc; split <;> omega
  unfold eform
  simp only [cntPl_getD]
  rw [cntF_congr all h n le_rfl, cntF_congr all h q (le_of_lt hq), h q hq c hc, h q hq _ hsc,
    h q hq 1 (by norm_num), h q hq 2 (by norm_num)]

theorem perm_eform {F : ℕ → ℕ} {f : ℕ → ℕ} (hF : ∀ S i, (F S).testBit i = S.testBit (f i))
    (pl : ℕ → ℕ → ℕ) (all n j s q c : ℕ) :
    F (eform pl all n j s q c) = eform (fun q c => F (pl q c)) (F all) n j s q c := by
  unfold eform
  simp only [cntPl_getD]
  simp only [perm_lor hF, perm_diff hF, perm_land hF, perm_cntF hF]

section layout

variable {n : ℕ} (hn : n ≤ 40) {B : List (ℕ × ℕ)} (hB : NetWF B) {Q : ℕ → ℕ → ℕ} {Qall : ℕ}
  (hQ : ∀ q < n, ∀ c < 3, net B (plane n q c) = Q q c) (hA : net B (ones (3 ^ n)) = Qall)
include hn hB hQ hA

/-- Position of word `i` in stacked coordinates. -/
abbrev beta (B : List (ℕ × ℕ)) (i : ℕ) : ℕ := netIdx B.reverse i

theorem testBit_net_beta (X i : ℕ) : (net B X).testBit (beta B i) = X.testBit i := by
  rw [testBit_net B hB, netIdx_rev' B hB]

theorem tf_beta {j s : ℕ} (hok : togOK Q Qall n j s = true) :
    ∀ i < 3 ^ n, tfIdx n j s (beta B i) = beta B (togB n j s i) := by
  simp only [togOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq,
    Nat.ble_eq, Nat.blt_eq] at hok
  obtain ⟨⟨⟨⟨⟨hs1, hsj⟩, hwf⟩, hrng⟩, hall⟩, hpl⟩ := hok
  have hT := testBit_togF hsj hwf hrng
  let F : ℕ → ℕ := fun X => net B.reverse (togF n j s (net B X))
  have hF : ∀ S i, (F S).testBit i = S.testBit (netIdx B (tfIdx n j s (netIdx B.reverse i))) := by
    intro S i
    simp only [F]
    rw [testBit_net _ (netWF_reverse B hB), hT, testBit_net B hB]
  have hall' : F (ones (3 ^ n)) = ones (3 ^ n) := by
    simp only [F]; rw [hA, hall, ← hA, net_reverse_net B hB]
  have key := perm_of_planes hn hF hall' (g := togB n j s) (fun i hi => togB_lt hi) (by
    intro q hq c hc i hi
    simp only [F]
    rw [hQ q hq c hc, hpl q hq c hc]
    have e1 : eform Q Qall n j s q c = net B (eform (plane n) (ones (3 ^ n)) n j s q c) := by
      rw [perm_eform (testBit_net B hB), hA]
      exact eform_congr (fun q hq c hc => (hQ q hq c hc).symm) hq hc
    rw [e1, net_reverse_net B hB, testBit_eform hn hs1 hq hc]
    simp [hi])
  intro i hi
  have := congrArg (netIdx B.reverse) (key i hi)
  rwa [netIdx_rev B hB] at this

theorem beta_region {j : ℕ} (hreg : regOK Q Qall n j = true) :
    ∀ i < 3 ^ n, (off n j ≤ beta B i ∧ beta B i < off n j + bsize n j) ↔ cnt i n = j := by
  simp only [regOK, Nat.beq_eq] at hreg
  intro i hi
  have e : cntF Q Qall n j = net B (cntF (plane n) (ones (3 ^ n)) n j) := by
    rw [perm_cntF (testBit_net B hB), hA]
    exact cntF_congr Qall (fun q hq c hc => (hQ q hq c hc).symm) n le_rfl j
  have := congrArg (fun X => X.testBit (beta B i)) hreg
  rw [cntPl_getD, e, testBit_net_beta hn hB hQ hA, testBit_cntF hn i n le_rfl] at this
  change (Qall &&& region n j).testBit (beta B i) = _ at this
  rw [Nat.testBit_and, ← hA, testBit_net_beta hn hB hQ hA, testBit_ones, testBit_region] at this
  simp only [hi, decide_true, Bool.true_and, true_and] at this
  exact decide_eq_decide.mp this

end layout

end FCT.Bulk
