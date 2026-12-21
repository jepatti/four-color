import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Basic
import FCT.Bulk.Sat

/-!
# Generic facts about words, generators and the labelling table

* `digit_gW`: a generator toggles digit `q` iff it is nonzero and the toggle index `cnt + 1`
  occurs an odd number of times.
* `count_tglK`: the toggle indices of class `K` are the edges between a run of `K` and a run
  outside `K`.
* `mem_ncAux`: every min-form non-crossing labelling is listed by `ncAux`.

Ours; nothing here comes from the Lean port.
-/

namespace FCT.Bulk

theorem swapc_lt {c : ℕ} (h : c < 3) : swapc c < 3 := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> decide

theorem swapc_eq_zero {c : ℕ} : swapc c = 0 ↔ c = 0 := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ 3 ≤ c by omega) with rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · unfold swapc
    split <;> omega

theorem cnt_congr {i i' : ℕ} : ∀ r, (∀ q < r, (digit i q = 0 ↔ digit i' q = 0)) → cnt i r = cnt i' r
  | 0, _ => rfl
  | r + 1, h => by
    simp only [cnt]
    rw [cnt_congr r (fun q hq => h q (by omega))]
    have := h r (by omega)
    by_cases h0 : digit i r = 0
    · rw [if_pos h0, if_pos (this.mp h0)]
    · rw [if_neg h0, if_neg (fun h' => h0 (this.mpr h'))]

theorem cnt_gW_le {n j : ℕ} : ∀ (T : List ℕ) (i r : ℕ), r ≤ n → cnt (gW n j T i) r = cnt i r
  | [], _, _, _ => rfl
  | _ :: T, i, r, hr => by
    simp only [gW]; rw [cnt_togB r hr, cnt_gW_le T i r hr]

/-- Digit `q` after a generator. -/
theorem digit_gW {n j q : ℕ} (hq : q < n) : ∀ (T : List ℕ) (i : ℕ),
    digit (gW n j T i) q = if cnt i n = j ∧ digit i q ≠ 0 ∧ T.count (cnt i q + 1) % 2 = 1
      then swapc (digit i q) else digit i q
  | [], i => by simp [gW]
  | s :: T, i => by
    simp only [gW]
    rw [digit_togB hq, cnt_gW_le T i n le_rfl, cnt_gW_le T i q (by omega), digit_gW hq T i,
      List.count_cons]
    have hd := digit_lt i q
    generalize digit i q = d at *
    generalize T.count (cnt i q + 1) = a
    generalize cnt i q = c
    have ha := Nat.mod_two_eq_zero_or_one a
    have hb : (a + 1) % 2 = 1 - a % 2 := by omega
    by_cases hj : cnt i n = j <;> by_cases e : s = c + 1 <;>
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;>
      rcases ha with ha | ha <;> simp_all [swapc] <;> omega

/-- Toggle indices of a class. -/
theorem count_tglK (m : ℕ) (ks : List ℕ) (K s : ℕ) :
    (tglK m ks K).count s % 2 = 1 ↔
      1 ≤ s ∧ s ≤ 2 * m ∧ (ks.getD (s - 1) 0 == K) ≠ (ks.getD (s % (2 * m)) 0 == K) := by
  have hnd : (tglK m ks K).Nodup := by
    unfold tglK
    apply List.Nodup.filterMap _ List.nodup_range
    intro a a' b ha ha'
    split_ifs at ha ha' <;> simp_all <;> omega
  have hmem : s ∈ tglK m ks K ↔
      1 ≤ s ∧ s ≤ 2 * m ∧ (ks.getD (s - 1) 0 == K) ≠ (ks.getD (s % (2 * m)) 0 == K) := by
    unfold tglK
    simp only [List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨r, hr, h⟩
      split_ifs at h with hc
      · simp only [Option.some.injEq] at h
        subst h
        refine ⟨by omega, by omega, ?_⟩
        simp only [Nat.add_sub_cancel]
        simpa using hc
    · rintro ⟨h1, h2, h3⟩
      refine ⟨s - 1, by omega, ?_⟩
      rw [show s - 1 + 1 = s by omega, if_pos]
      simpa using h3
  rw [← hmem]
  constructor
  · intro h
    by_contra hn
    rw [List.count_eq_zero_of_not_mem hn] at h
    simp at h
  · intro h
    rw [List.count_eq_one_of_mem hnd h]

/-! ### Completeness of the labelling table -/

/-- Min-form non-crossing labelling: each label is the least member of its block. -/
def MinNC (l : List ℕ) : Prop :=
  (∀ J < l.length, l.getD J 0 ≤ J ∧ l.getD (l.getD J 0) 0 = l.getD J 0) ∧
  ∀ a b c d, a < b → b < c → c < d → d < l.length →
    l.getD a 0 = l.getD c 0 → l.getD b 0 = l.getD d 0 → l.getD a 0 = l.getD b 0

theorem getD_concat_lt {l : List ℕ} {x J : ℕ} (h : J < l.length) : (l ++ [x]).getD J 0 = l.getD J 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_concat_len {l : List ℕ} {x : ℕ} : (l ++ [x]).getD l.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

theorem mem_ncAux : ∀ (t : ℕ) (l : List ℕ), l.length = t → MinNC l → l ∈ ncAux t
  | 0, l, hl, _ => by rw [List.length_eq_zero_iff.mp hl]; simp [ncAux]
  | t + 1, l, hl, hM => by
    have hne : l ≠ [] := by intro h; rw [h] at hl; simp at hl
    set l' := l.dropLast with hl'
    set x := l.getLast hne with hx
    have hcat : l = l' ++ [x] := (List.dropLast_append_getLast hne).symm
    have hlen' : l'.length = t := by simp [l', hl]
    have gl : ∀ J < t, l.getD J 0 = l'.getD J 0 := by
      intro J hJ; rw [hcat, getD_concat_lt (by omega)]
    have gx : l.getD t 0 = x := by rw [hcat, ← hlen', getD_concat_len]
    have hM' : MinNC l' := by
      refine ⟨fun J hJ => ?_, fun a b c d hab hbc hcd hd h1 h2 => ?_⟩
      · rw [hlen'] at hJ
        obtain ⟨h1, h2⟩ := hM.1 J (by omega)
        rw [gl J hJ] at h1 h2
        rw [gl _ (by omega)] at h2
        exact ⟨h1, h2⟩
      · rw [hlen'] at hd
        have := hM.2 a b c d hab hbc hcd (by omega)
        rw [gl a (by omega), gl b (by omega), gl c (by omega), gl d (by omega)] at this
        exact this h1 h2
    have ih := mem_ncAux t l' hlen' hM'
    obtain ⟨hxle, hxx⟩ := hM.1 t (by omega)
    rw [gx] at hxle hxx
    rw [hcat]
    simp only [ncAux, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    refine ⟨l', ih, x, by omega, ?_⟩
    rw [if_pos]
    unfold okExt
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff, bne_iff_ne, ne_eq,
      decide_eq_false_iff_not]
    refine ⟨?_, ?_⟩
    · rcases Nat.lt_or_ge x t with h | h
      · right; refine ⟨by omega, ?_⟩
        rw [← gl x h]
        rcases Nat.lt_or_ge x t with _ | _
        · have : l.getD x 0 = x := by
            have e := hxx
            rw [gl x h] at e
            rw [gl x h]; exact e
          exact this
        · omega
      · left; omega
    · intro j1 hj1 j2 hj2 j3 hj3
      by_contra hc
      simp only [not_or, not_not, Bool.not_eq_false, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨h12, h23⟩, h13⟩, h2x⟩, hne12⟩ := hc
      rw [hlen'] at hj1 hj2 hj3
      have := hM.2 j1 j2 j3 t h12 h23 hj3 (by omega)
      rw [gl j1 hj1, gl j2 hj2, gl j3 hj3, gx] at this
      have := this h13 h2x
      rw [this] at hne12; simp at hne12

end FCT.Bulk
