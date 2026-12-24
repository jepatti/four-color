module

public import FCT.Wheel.Trie

@[expose] public section

/-!
# Words that contain a given pattern

A code `J` says which classes are excluded at every letter, so it stands for a set of words. `up` and `dn` bound from above and below how
many patterns of a tree fit such a word, `has` finds a pattern that fits all of them. `Sp.ok` decides, letter by letter where that is
needed, that every word of `J` that avoids `C` either fits no pattern of `R`, or fits at most `T` patterns of `P` more than of `G`.
-/
namespace FCT.Wheel
open FCT.LD

/-- does some letter have all five classes excluded? the bits of `O` are the first bits of the letters -/
noncomputable def full (O x : ℕ) : Bool :=
  !Nat.beq (Nat.land O (Nat.land x (Nat.land (Nat.shiftRight x 1) (Nat.land (Nat.shiftRight x 2) (Nat.land (Nat.shiftRight x 3) (Nat.shiftRight x 4)))))) 0

noncomputable def up (O : ℕ) (t : Tr) : ℕ → ℕ → ℕ :=
  Tr.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun _ _ => 0)
    (fun m _ _ s r k J => Nat.rec (motive := fun _ => ℕ) (Nat.add (r 0 J) (Bool.rec (motive := fun _ => ℕ) 1 0 (full O (Nat.lor m J))))
      (fun k _ => Nat.add (r (Nat.succ k) J) (Bool.rec (motive := fun _ => ℕ) (s k (Nat.shiftRight J 5)) 0 (Nat.beq (Nat.lor m (Nat.land J 31)) 31))) k) t

noncomputable def dn (t : Tr) : ℕ → ℕ → ℕ :=
  Tr.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun _ _ => 0)
    (fun m _ _ s r k J => Nat.rec (motive := fun _ => ℕ) (Nat.add (r 0 J) (Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq (Nat.lor m J) J)))
      (fun k _ => Nat.add (r (Nat.succ k) J) (Bool.rec (motive := fun _ => ℕ) 0 (s k (Nat.shiftRight J 5)) (Nat.beq (Nat.lor m (Nat.land J 31)) (Nat.land J 31)))) k) t

noncomputable def has (t : Tr) : ℕ → ℕ → Bool :=
  Tr.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false) (fun _ _ => true)
    (fun m _ _ s r k J => Nat.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (r 0 J) true (Nat.beq (Nat.lor m J) J))
      (fun k _ => Bool.rec (motive := fun _ => Bool) (r (Nat.succ k) J)
        (Bool.rec (motive := fun _ => Bool) (r (Nat.succ k) J) true (s k (Nat.shiftRight J 5))) (Nat.beq (Nat.lor m (Nat.land J 31)) (Nat.land J 31))) k) t

/-- how to settle a set of words -/
inductive Sp where
  | quiet
  | low
  | red
  | split (u : ℕ) (a b c d e : Sp)

/-- the bits of all classes but `k` at the letter `u` -/
def but (u k : ℕ) : ℕ := Nat.shiftLeft (Nat.xor 31 (Nat.pow 2 k)) (Nat.mul 5 u)

noncomputable def Sp.ok (n O T : ℕ) (R P G C : Tr) (s : Sp) : ℕ → Bool :=
  Sp.rec (motive := fun _ => ℕ → Bool) (fun J => Nat.beq (up O R n J) 0) (fun J => Nat.ble (up O P n J) (Nat.add (dn G n J) T)) (fun J => has C n J)
    (fun u _ _ _ _ _ a b c d e J =>
      let on (k : ℕ) (h : ℕ → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (h (Nat.lor J (but u k))) true (Nat.testBit J (Nat.add (Nat.mul 5 u) k))
      and (on 0 a) (and (on 1 b) (and (on 2 c) (and (on 3 d) (on 4 e))))) s

variable {c : ℕ → ℕ}

theorem Fit.or {K J : ℕ} (h : Fit c K) (h' : Fit c J) : Fit c (Nat.lor K J) := fun u => by
  show (K ||| J).testBit _ = false
  rw [Nat.testBit_or, h u, h' u]; rfl

theorem Fit.of_le {K J : ℕ} (e : Nat.beq (Nat.lor K J) J = true) (h : Fit c J) : Fit c K := fun u => by
  have : (K ||| J).testBit (5 * u + c u) = false := by rw [show K ||| J = J from Nat.eq_of_beq_eq_true e]; exact h u
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1

theorem not_full {O x : ℕ} (hO : ∀ i, O.testBit i = true → 5 ∣ i) (hc : ∀ u, c u < 5) (h : Fit c x) : full O x = false := by
  unfold full
  rw [Bool.not_eq_false', Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  show (O &&& (x &&& ((x >>> 1) &&& ((x >>> 2) &&& ((x >>> 3) &&& (x >>> 4)))))).testBit i = _
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
  cases h1 : O.testBit i
  · rfl
  obtain ⟨u, rfl⟩ := hO i h1
  have h2 := h u
  have h3 := hc u
  interval_cases h4 : c u <;> simp_all [Nat.add_comm]

/-- one spoke of `J` -/
theorem fit_low {J m : ℕ} (hc : ∀ u, c u < 5) (h : Fit c J) (hm : m.testBit (c 0) = false) : (Nat.lor m (Nat.land J 31)).testBit (c 0) = false := by
  show (m ||| _).testBit _ = _
  rw [Nat.testBit_or, hm, low5 (hc 0)]; simpa using h 0

theorem le_up {O : ℕ} (hO : ∀ i, O.testBit i = true → 5 ∣ i) : ∀ (t : Tr) (k J : ℕ) (c : ℕ → ℕ), (∀ u, c u < 5) → Fit c J → t.cnt k c ≤ up O t k J
  | .nil, _, _, _, _, _ => by simp [Tr.cnt]
  | .one, _, _, _, _, _ => by simp [Tr.cnt]
  | .cons m s r, 0, J, c, hc, h => by
    have ih := le_up hO r 0 J c hc h
    show _ ≤ up O r 0 J + Bool.rec (motive := fun _ => ℕ) 1 0 (full O (Nat.lor m J))
    rw [Tr.cnt]
    split_ifs with hm
    · rw [not_full hO hc (hm.or h)]; exact Nat.add_le_add_right ih 1
    · omega
  | .cons m s r, k + 1, J, c, hc, h => by
    have ih := le_up hO r (k + 1) J c hc h
    have ih' := le_up hO s k (Nat.shiftRight J 5) (shift c 1) (fun u => hc _) ((fit_shift c J).mp h).2
    show _ ≤ up O r (k + 1) J + Bool.rec (motive := fun _ => ℕ) (up O s k (Nat.shiftRight J 5)) 0 (Nat.beq (Nat.lor m (Nat.land J 31)) 31)
    rw [Tr.cnt]
    split_ifs with hm
    · have : Nat.beq (Nat.lor m (Nat.land J 31)) 31 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; intro e
        have h1 := fit_low hc h hm
        rw [e, show (31 : ℕ) = 2 ^ 5 - 1 by norm_num, Nat.testBit_two_pow_sub_one] at h1; simp [hc 0] at h1
      rw [this]; exact Nat.add_le_add ih ih'
    · omega

theorem spoke_of_le {J m : ℕ} (hc : ∀ u, c u < 5) (h : Fit c J) (e : Nat.beq (Nat.lor m (Nat.land J 31)) (Nat.land J 31) = true) :
    m.testBit (c 0) = false := by
  have : (m ||| Nat.land J 31).testBit (c 0) = false := by
    rw [show m ||| Nat.land J 31 = Nat.land J 31 from Nat.eq_of_beq_eq_true e, low5 (hc 0)]; simpa using h 0
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1

theorem dn_le : ∀ (t : Tr) (k J : ℕ) (c : ℕ → ℕ), (∀ u, c u < 5) → Fit c J → dn t k J ≤ t.cnt k c
  | .nil, _, _, _, _, _ => Nat.zero_le _
  | .one, _, _, _, _, _ => Nat.zero_le _
  | .cons m s r, 0, J, c, hc, h => by
    have ih := dn_le r 0 J c hc h
    show dn r 0 J + Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq (Nat.lor m J) J) ≤ _
    rw [Tr.cnt]
    cases e : Nat.beq (Nat.lor m J) J
    · exact le_trans ih (Nat.le_add_right _ _)
    · rw [ite_eq_left (Fit.of_le e h)]; exact Nat.add_le_add_right ih 1
  | .cons m s r, k + 1, J, c, hc, h => by
    have ih := dn_le r (k + 1) J c hc h
    have ih' := dn_le s k (Nat.shiftRight J 5) (shift c 1) (fun u => hc _) ((fit_shift c J).mp h).2
    show dn r (k + 1) J + Bool.rec (motive := fun _ => ℕ) 0 (dn s k (Nat.shiftRight J 5)) (Nat.beq (Nat.lor m (Nat.land J 31)) (Nat.land J 31)) ≤ _
    rw [Tr.cnt]
    cases e : Nat.beq (Nat.lor m (Nat.land J 31)) (Nat.land J 31)
    · exact le_trans ih (Nat.le_add_right _ _)
    · rw [ite_eq_left (spoke_of_le hc h e)]; exact Nat.add_le_add ih ih'

theorem hit_of_has : ∀ (t : Tr) (k J : ℕ) (c : ℕ → ℕ), (∀ u, c u < 5) → Fit c J → has t k J = true → t.Hit k c
  | .nil, _, _, _, _, _, e => by cases e
  | .one, _, _, _, _, _, _ => by simp [Tr.Hit]
  | .cons m s r, 0, J, c, hc, h, e => by
    have ih := hit_of_has r 0 J c hc h
    change Bool.rec (motive := fun _ => Bool) (has r 0 J) true (Nat.beq (Nat.lor m J) J) = true at e
    rw [Tr.Hit]
    cases e' : Nat.beq (Nat.lor m J) J <;> rw [e'] at e
    · exact Or.inr (ih e)
    · exact Or.inl (Fit.of_le e' h)
  | .cons m s r, k + 1, J, c, hc, h, e => by
    have ih := hit_of_has r (k + 1) J c hc h
    have ih' := hit_of_has s k (Nat.shiftRight J 5) (shift c 1) (fun u => hc _) ((fit_shift c J).mp h).2
    change Bool.rec (motive := fun _ => Bool) (has r (k + 1) J) (Bool.rec (motive := fun _ => Bool) (has r (k + 1) J) true (has s k (Nat.shiftRight J 5)))
      (Nat.beq (Nat.lor m (Nat.land J 31)) (Nat.land J 31)) = true at e
    rw [Tr.Hit]
    cases e' : Nat.beq (Nat.lor m (Nat.land J 31)) (Nat.land J 31) <;> rw [e'] at e
    · exact Or.inr (ih e)
    · cases e2 : has s k (Nat.shiftRight J 5) <;> rw [e2] at e
      · exact Or.inr (ih e)
      · exact Or.inl ⟨spoke_of_le hc h e', ih' e2⟩

theorem fit_but {J u : ℕ} (hc : ∀ u, c u < 5) (h : Fit c J) : Fit c (Nat.lor J (but u (c u))) := by
  refine h.or fun v => ?_
  show ((31 ^^^ 2 ^ c u) <<< (5 * u)).testBit (5 * v + c v) = false
  rw [Nat.testBit_shiftLeft, Nat.testBit_xor, show (31 : ℕ) = 2 ^ 5 - 1 by norm_num, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  have h1 := hc u; have h2 := hc v
  by_cases hv : v = u
  · subst hv; simp [h1]
  · rw [Bool.and_eq_false_iff]
    by_cases h5 : 5 * u ≤ 5 * v + c v
    · right
      have : 5 ≤ 5 * v + c v - 5 * u := by omega
      have e1 : ¬ 5 * v + c v - 5 * u < 5 := by omega
      have e2 : ¬ c u = 5 * v + c v - 5 * u := by omega
      simp [e1, e2]
    · left; simpa using h5

theorem Sp.ok_sound {n O T : ℕ} (hO : ∀ i, O.testBit i = true → 5 ∣ i) {R P G C : Tr} (hc : ∀ u, c u < 5) (hC : ¬ C.Hit n c) :
    ∀ (s : Sp) (J : ℕ), Fit c J → s.ok n O T R P G C J = true → R.cnt n c = 0 ∨ P.cnt n c ≤ G.cnt n c + T
  | .quiet, J, h, e => by
    have := le_up hO R n J c hc h
    rw [Nat.eq_of_beq_eq_true (show Nat.beq (up O R n J) 0 = true from e)] at this
    exact Or.inl (by omega)
  | .low, J, h, e => by
    have h1 := le_up hO P n J c hc h
    have h2 := dn_le G n J c hc h
    have h3 : up O P n J ≤ dn G n J + T := Nat.le_of_ble_eq_true e
    exact Or.inr (by omega)
  | .red, J, h, e => absurd (hit_of_has C n J c hc h e) hC
  | .split u s0 s1 s2 s3 s4, J, h, e => by
    have key : ∀ (k : ℕ) (s : Sp), c u = k → Bool.rec (motive := fun _ => Bool) (s.ok n O T R P G C (Nat.lor J (but u k))) true
        (Nat.testBit J (Nat.add (Nat.mul 5 u) k)) = true → s.ok n O T R P G C (Nat.lor J (but u (c u))) = true := by
      rintro k s rfl hk
      rwa [show Nat.testBit J (Nat.add (Nat.mul 5 u) (c u)) = false from h u] at hk
    obtain ⟨e0, e⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨e1, e⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨e2, e⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨e3, e4⟩ := Bool.and_eq_true_iff.mp e
    have h' := fit_but (u := u) hc h
    have h5 := hc u
    rcases (by omega : c u = 0 ∨ c u = 1 ∨ c u = 2 ∨ c u = 3 ∨ c u = 4) with hu | hu | hu | hu | hu
    · exact Sp.ok_sound hO hc hC s0 _ h' (key 0 s0 hu e0)
    · exact Sp.ok_sound hO hc hC s1 _ h' (key 1 s1 hu e1)
    · exact Sp.ok_sound hO hc hC s2 _ h' (key 2 s2 hu e2)
    · exact Sp.ok_sound hO hc hC s3 _ h' (key 3 s3 hu e3)
    · exact Sp.ok_sound hO hc hC s4 _ h' (key 4 s4 hu e4)
end FCT.Wheel
