import FCT.Bulk.Round

/-!
# Semantics of the gluing transports

Every gluing step is a union of transports `gmv` (two slots) or `gmv1` (one slot). A word in the
image of a transport comes from a word of the source with the given codes in those slots and the
same codes elsewhere (`gmv_spec`, `gmv1_spec`).

Ours; nothing here comes from the Lean port.
-/

namespace FCT.Bulk

open Glue

theorem fromDigits_digit {W x : ℕ} (hx : x < 3 ^ W) : fromDigits (fun r => digit x r) W = x :=
  eq_of_digits W _ _ (fromDigits_lt _ (fun q => digit_lt x q) W) hx
    (fun q hq => digit_fromDigits _ (fun q => digit_lt x q) W q hq)

theorem fromDigits_update (f : ℕ → ℕ) (p b : ℕ) :
    ∀ r, p < r → fromDigits (Function.update f p b) r + f p * 3 ^ p = fromDigits f r + b * 3 ^ p
  | 0, h => absurd h (by omega)
  | r + 1, h => by
    simp only [fromDigits]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have ih := fromDigits_update f p b r h'
      rw [Function.update_of_ne (by omega)]
      omega
    · subst h'
      rw [fromDigits_congr (Function.update f p b) f p
        (fun q hq => Function.update_of_ne (by omega) _ _), Function.update_self]
      ring

theorem testBit_gmv_aux {S s s' w : ℕ} (h : (Nat.shiftLeft (Nat.shiftRight S s) s').testBit w = true) :
    s' ≤ w ∧ S.testBit (s + (w - s')) = true := by
  change ((S >>> s) <<< s').testBit w = true at h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at h
  exact h

/-- A word in the image of a two-slot transport. -/
theorem gmv_spec {W p a q b a' b' S w : ℕ} (hW : W ≤ 40) (hp : p < W) (hq : q < W) (hpq : p ≠ q)
    (ha : a < 3) (hb : b < 3) (h : (gmv W p a q b a' b' S).testBit w = true) :
    ∃ w0, S.testBit w0 = true ∧ w0 < 3 ^ W ∧ digit w0 p = a ∧ digit w0 q = b ∧
      w = fromDigits (Function.update (Function.update (fun r => digit w0 r) p a') q b') W := by
  unfold gmv at h
  obtain ⟨hle, h⟩ := testBit_gmv_aux h
  set w0 := a * 3 ^ p + b * 3 ^ q + (w - (a' * 3 ^ p + b' * 3 ^ q)) with hw0
  change (S &&& plane W p a &&& plane W q b).testBit w0 = true at h
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
    testBit_plane hW hp ha, testBit_plane hW hq hb] at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨⟨hS, hlt, hdp⟩, -, hdq⟩ := h
  refine ⟨w0, hS, hlt, hdp, hdq, ?_⟩
  have e0 := fromDigits_digit hlt
  have e1 := fromDigits_update (fun r => digit w0 r) p a' W hp
  have e2 := fromDigits_update (Function.update (fun r => digit w0 r) p a') q b' W hq
  rw [Function.update_of_ne (Ne.symm hpq)] at e2

  rw [hdp] at e1; rw [hdq] at e2; rw [e0] at e1
  omega

/-- A word in the image of a one-slot transport. -/
theorem gmv1_spec {W p a a' S w : ℕ} (hW : W ≤ 40) (hp : p < W) (ha : a < 3)
    (h : (gmv1 W p a a' S).testBit w = true) :
    ∃ w0, S.testBit w0 = true ∧ w0 < 3 ^ W ∧ digit w0 p = a ∧
      w = fromDigits (Function.update (fun r => digit w0 r) p a') W := by
  unfold gmv1 at h
  obtain ⟨hle, h⟩ := testBit_gmv_aux h
  set w0 := a * 3 ^ p + (w - a' * 3 ^ p) with hw0
  change (S &&& plane W p a).testBit w0 = true at h
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_plane hW hp ha] at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hS, hlt, hdp⟩ := h
  refine ⟨w0, hS, hlt, hdp, ?_⟩
  have e0 := fromDigits_digit hlt
  have e1 := fromDigits_update (fun r => digit w0 r) p a' W hp

  rw [hdp, e0] at e1
  omega

theorem testBit_foldl_lor {α : Type} (F : α → ℕ) (w : ℕ) :
    ∀ (l : List α) (z : ℕ), (l.foldl (fun acc x => Nat.lor acc (F x)) z).testBit w = true →
      z.testBit w = true ∨ ∃ x ∈ l, (F x).testBit w = true
  | [], z, h => Or.inl h
  | x :: l, z, h => by
    rcases testBit_foldl_lor F w l _ h with h | ⟨y, hy, h⟩
    · change (z ||| F x).testBit w = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨x, by simp, h⟩
    · exact Or.inr ⟨y, by simp [hy], h⟩

theorem foldl_lor_zero {α : Type} (F : α → ℕ) (w : ℕ) (l : List α)
    (h : (l.foldl (fun acc x => Nat.lor acc (F x)) 0).testBit w = true) :
    ∃ x ∈ l, (F x).testBit w = true := by
  rcases testBit_foldl_lor F w l 0 h with h | h
  · simp at h
  · exact h

theorem digit_upd {W : ℕ} {f : ℕ → ℕ} (hf : ∀ r, f r < 3) {q : ℕ} (hq : q < W) :
    digit (fromDigits f W) q = f q := digit_fromDigits f hf W q hq

/-- Dead slots from `q` on. -/
theorem testBit_deadFrom {W : ℕ} (hW : W ≤ 40) : ∀ f q, W ≤ f + q → ∀ w,
    (deadFrom W f q).testBit w = true → w < 3 ^ W ∧ ∀ r, q ≤ r → r < W → digit w r = 0
  | 0, q, h, w, hb => by
    simp only [deadFrom, testBit_ones, decide_eq_true_eq] at hb
    exact ⟨hb, fun r h1 h2 => by omega⟩
  | f + 1, q, h, w, hb => by
    simp only [deadFrom] at hb
    cases hc : Nat.ble W q with
    | true =>
      rw [hc] at hb
      simp only [testBit_ones, decide_eq_true_eq] at hb
      have := Nat.ble_eq.mp hc
      exact ⟨hb, fun r h1 h2 => by omega⟩
    | false =>
      rw [hc] at hb
      have hqW : q < W := by
        have : ¬ W ≤ q := fun h' => by rw [Nat.ble_eq_true_of_le h'] at hc; exact absurd hc (by simp)
        omega
      change (plane W q 0 &&& deadFrom W f (q + 1)).testBit w = true at hb
      rw [Nat.testBit_and, Bool.and_eq_true, testBit_plane hW hqW (by norm_num)] at hb
      simp only [decide_eq_true_eq] at hb
      obtain ⟨⟨hlt, h0⟩, hb⟩ := hb
      obtain ⟨-, hr⟩ := testBit_deadFrom hW f (q + 1) (by omega) w hb
      refine ⟨hlt, fun r h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · rw [← e]; exact h0
      · exact hr r (by omega) h2

/-- Words of the start triangle. -/
theorem init_spec {W w : ℕ} (hW : W ≤ 40) (h3 : 3 ≤ W) (h : (init W).testBit w = true) :
    w < 3 ^ W ∧ (∀ r, 3 ≤ r → r < W → digit w r = 0) ∧
      ∃ ab ∈ pairs, digit w 0 = ab.1 - 1 ∧ digit w 1 = ab.2 - 1 ∧ digit w 2 = (ab.1 ^^^ ab.2) - 1 := by
  unfold init at h
  obtain ⟨ab, hab, h⟩ := foldl_lor_zero _ w _ h
  have hl : ab.1 - 1 < 3 ∧ ab.2 - 1 < 3 ∧ (ab.1 ^^^ ab.2) - 1 < 3 := by
    simp only [pairs, List.mem_cons, List.mem_nil_iff, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  change (deadFrom W W 3 &&& plane W 0 (ab.1 - 1) &&& plane W 1 (ab.2 - 1) &&&
    plane W 2 ((ab.1 ^^^ ab.2) - 1)).testBit w = true at h
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_plane hW (show 0 < W by omega) hl.1,
    testBit_plane hW (show 1 < W by omega) hl.2.1, testBit_plane hW (show 2 < W by omega) hl.2.2,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, ⟨hlt, h0⟩⟩, -, h1⟩, -, h2⟩ := h
  obtain ⟨-, hr⟩ := testBit_deadFrom hW W 3 (by omega) w hd
  exact ⟨hlt, hr, ab, hab, h0, h1, h2⟩

end FCT.Bulk
