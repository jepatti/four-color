module

public import FCT.LD.PopFast
public import FCT.Wheel.Transpose

@[expose] public section

/-!
# The search over partial wheels

A partial wheel is a pair `(S, d)`. `S` is a set of patterns that are bad for a counterexample so far:
receiving patterns already excluded, and sending or forbidden ones not yet excluded. `d` counts the
receiving and sending patterns whose fate is settled badly. A partial wheel is dropped when another one
has a smaller set and a smaller count: whatever completes the first into a counterexample completes the
second (`flt_cov`). The comparison with all kept wheels is one subtraction of long numbers.
-/
namespace FCT.Wheel
open FCT.LD

inductive Q where
  | nil
  | cons (S d : ℕ) (t : Q)

def Q.Mem (S d : ℕ) : Q → Prop
  | .nil => False
  | .cons S' d' t => (S = S' ∧ d = d') ∨ t.Mem S d

/-- some member is at least as good as `(S, d)` -/
def Q.Cov (q : Q) (S d : ℕ) : Prop := ∃ S' d', q.Mem S' d' ∧ S' &&& S = S' ∧ d' ≤ d

def Q.Small (W : ℕ) (q : Q) : Prop := ∀ S d, q.Mem S d → S < 2 ^ W ∧ d < 1024

/-! ### comparing one wheel with all kept ones -/

/-- `X` holds the kept wheels in lanes of width `B`, `R` a one in every lane -/
noncomputable def beaten (_B H mask X R S d : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.mul R (Nat.add H d)) (Nat.land X (Nat.mul R (Nat.sub mask (Nat.mul S 1024))))) (Nat.mul R H)) 0

noncomputable def flt (B H mask : ℕ) (q : Q) : ℕ → ℕ → Q → Q :=
  Q.rec (motive := fun _ => ℕ → ℕ → Q → Q) (fun _ _ acc => acc)
    (fun S d _ ih X R acc =>
      Bool.rec (motive := fun _ => Q) (ih X R acc)
        (ih (Nat.add (Nat.mul X B) (Nat.add (Nat.mul S 1024) d)) (Nat.succ (Nat.mul R B)) (.cons S d acc))
        (beaten B H mask X R S d)) q

theorem land_lanes (k a b x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    (a * 2 ^ k + x) &&& (b * 2 ^ k + y) = (a &&& b) * 2 ^ k + (x &&& y) := by
  have hxy : x &&& y < 2 ^ k := Nat.and_lt_two_pow _ hy
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.mul_comm a, Nat.mul_comm b, Nat.mul_comm (a &&& b), Nat.testBit_two_pow_mul_add _ hx,
    Nat.testBit_two_pow_mul_add _ hy, Nat.testBit_two_pow_mul_add _ hxy]
  split_ifs <;> rw [Nat.testBit_and]

/-- the lanes of a list of wheels -/
def Lanes (W : ℕ) : Q → ℕ → ℕ → Prop
  | .nil, X, R => X = 0 ∧ R = 0
  | .cons S d t, X, R => ∃ X' R', X = X' * 2 ^ (W + 11) + (S * 1024 + d) ∧ R = R' * 2 ^ (W + 11) + 1 ∧ Lanes W t X' R'

theorem compl_lt {W S : ℕ} (hS : S < 2 ^ W) : 2 ^ (W + 10) - 1 - S * 1024 = (2 ^ W - 1 - S) * 2 ^ 10 + 1023 := by
  have : 2 ^ (W + 10) = 2 ^ W * 1024 := by rw [pow_add]; norm_num
  omega

theorem beaten_sound {W : ℕ} {S d : ℕ} (hS : S < 2 ^ W) (hd : d < 1024) : ∀ (acc : Q) (X R : ℕ), Lanes W acc X R → acc.Small W →
    beaten (2 ^ (W + 11)) (2 ^ (W + 10)) (2 ^ (W + 10) - 1) X R S d = false → acc.Cov S d := by
  set H := 2 ^ (W + 10) with hH
  have hB : 2 ^ (W + 11) = 2 * H := by rw [hH, pow_succ]; ring
  have h10 : 1024 ≤ H := by rw [hH, pow_add]; have : 0 < 2 ^ W := by positivity
                            omega
  have hHW : H = 2 ^ W * 1024 := by rw [hH, pow_add]; norm_num
  set nc := H - 1 - S * 1024 with hnc
  have hncH : nc < H := by omega
  intro acc
  induction acc with
  | nil =>
    rintro X R ⟨rfl, rfl⟩ _ h
    simp [beaten] at h
  | cons S' d' t ih =>
    rintro X R ⟨X', R', rfl, rfl, hL⟩ hsm h
    have hs' := hsm S' d' (Or.inl ⟨rfl, rfl⟩)
    have hv : S' * 1024 + d' < 2 ^ (W + 11) := by omega
    have hle : X' &&& (R' * nc) ≤ R' * (H + d) := le_trans Nat.and_le_right (Nat.mul_le_mul_left _ (by omega))
    have hy : (S' * 1024 + d') &&& nc ≤ nc := Nat.and_le_right
    have e : Nat.land (Nat.sub (Nat.mul (R' * 2 ^ (W + 11) + 1) (Nat.add H d))
        (Nat.land (X' * 2 ^ (W + 11) + (S' * 1024 + d')) (Nat.mul (R' * 2 ^ (W + 11) + 1) (Nat.sub (H - 1) (Nat.mul S 1024)))))
        (Nat.mul (R' * 2 ^ (W + 11) + 1) H) =
        ((R' * (H + d) - (X' &&& (R' * nc))) &&& (R' * H)) * 2 ^ (W + 11) + ((H + d - ((S' * 1024 + d') &&& nc)) &&& H) := by
      show ((R' * 2 ^ (W + 11) + 1) * (H + d) - ((X' * 2 ^ (W + 11) + (S' * 1024 + d')) &&& ((R' * 2 ^ (W + 11) + 1) * nc))) &&&
        ((R' * 2 ^ (W + 11) + 1) * H) = _
      have e1 : ∀ z, (R' * 2 ^ (W + 11) + 1) * z = (R' * z) * 2 ^ (W + 11) + z := fun z => by ring
      rw [e1, e1, e1, land_lanes _ _ _ _ _ hv (by omega)]
      have e2 : R' * (H + d) * 2 ^ (W + 11) + (H + d) - ((X' &&& R' * nc) * 2 ^ (W + 11) + ((S' * 1024 + d') &&& nc)) =
          (R' * (H + d) - (X' &&& (R' * nc))) * 2 ^ (W + 11) + (H + d - ((S' * 1024 + d') &&& nc)) := by
        rw [Nat.sub_mul]
        have := Nat.mul_le_mul_right (2 ^ (W + 11)) hle
        omega
      rw [e2, land_lanes _ _ _ _ _ (by omega) (by omega)]
    unfold beaten at h
    rw [e] at h
    by_cases h0 : (R' * (H + d) - (X' &&& (R' * nc))) &&& (R' * H) = 0
    · rw [h0] at h
      have h1 : (H + d - ((S' * 1024 + d') &&& nc)) &&& H ≠ 0 := by
        intro h'; rw [h'] at h; simp at h
      have h2 : (S' * 1024 + d') &&& nc ≤ d := by
        by_contra hc
        apply h1
        have hlt : H + d - ((S' * 1024 + d') &&& nc) < 2 ^ (W + 10) := by omega
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, hH, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hi : W + 10 = i
        · subst hi; rw [Nat.testBit_lt_two_pow hlt]; rfl
        · simp [hi]
      rw [hnc, hH, compl_lt hS, show S' * 1024 + d' = S' * 2 ^ 10 + d' by norm_num, land_lanes _ _ _ _ _ (by omega) (by norm_num),
        show (1023 : ℕ) = 2 ^ 10 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)] at h2
      refine ⟨S', d', Or.inl ⟨rfl, rfl⟩, ?_, by omega⟩
      have h3 : S' &&& (2 ^ W - 1 - S) = 0 := by omega
      apply Nat.eq_of_testBit_eq; intro i
      have h4 := congrArg (fun z => z.testBit i) h3
      simp only [Nat.testBit_and, Nat.zero_testBit] at h4
      rw [show 2 ^ W - 1 - S = 2 ^ W - (S + 1) by omega, Nat.testBit_two_pow_sub_succ hS] at h4
      rw [Nat.testBit_and]
      cases h5 : S'.testBit i
      · rfl
      · have hi : i < W := by
          by_contra hi
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hs'.1 (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h5
          simp at h5
        simpa [h5, hi] using h4
    · have h1 : beaten (2 ^ (W + 11)) H (H - 1) X' R' S d = false := by
        unfold beaten
        show Nat.beq ((R' * (H + d) - (X' &&& (R' * nc))) &&& (R' * H)) 0 = false
        cases hb : Nat.beq ((R' * (H + d) - (X' &&& (R' * nc))) &&& (R' * H)) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h0
      obtain ⟨a, b, hm, h⟩ := ih X' R' hL (fun S d h => hsm S d (Or.inr h)) h1
      exact ⟨a, b, Or.inr hm, h⟩

theorem Q.Cov.trans {q : Q} {S d S' d' : ℕ} (h : q.Cov S' d') (hS : S' &&& S = S') (hd : d' ≤ d) : q.Cov S d := by
  obtain ⟨a, b, hm, h1, h2⟩ := h
  refine ⟨a, b, hm, ?_, h2.trans hd⟩
  rw [← h1, Nat.and_assoc, hS]

theorem flt_spec {W : ℕ} : ∀ (q : Q) (X R : ℕ) (acc : Q), Lanes W acc X R → acc.Small W → q.Small W →
    (flt (2 ^ (W + 11)) (2 ^ (W + 10)) (2 ^ (W + 10) - 1) q X R acc).Small W ∧
    ∀ S d, (acc.Cov S d ∨ q.Cov S d) → (flt (2 ^ (W + 11)) (2 ^ (W + 10)) (2 ^ (W + 10) - 1) q X R acc).Cov S d
  | .nil, X, R, acc, _, hs, _ => ⟨hs, fun S d h => h.elim id (fun ⟨_, _, h, _⟩ => h.elim)⟩
  | .cons S0 d0 q, X, R, acc, hL, hs, hq => by
    have h0 := hq S0 d0 (Or.inl ⟨rfl, rfl⟩)
    have hq' : q.Small W := fun S d h => hq S d (Or.inr h)
    show Q.Small W (Bool.rec (motive := fun _ => Q) (flt _ _ _ q X R acc)
      (flt _ _ _ q (X * 2 ^ (W + 11) + (S0 * 1024 + d0)) (R * 2 ^ (W + 11) + 1) (.cons S0 d0 acc)) (beaten _ _ _ X R S0 d0)) ∧
      ∀ S d, _ → Q.Cov (Bool.rec (motive := fun _ => Q) (flt _ _ _ q X R acc)
      (flt _ _ _ q (X * 2 ^ (W + 11) + (S0 * 1024 + d0)) (R * 2 ^ (W + 11) + 1) (.cons S0 d0 acc)) (beaten _ _ _ X R S0 d0)) S d
    cases hb : beaten (2 ^ (W + 11)) (2 ^ (W + 10)) (2 ^ (W + 10) - 1) X R S0 d0
    · obtain ⟨i1, i2⟩ := flt_spec q X R acc hL hs hq'
      refine ⟨i1, fun S d h => i2 S d ?_⟩
      rcases h with h | ⟨a, b, hm | hm, h1, h2⟩
      · exact Or.inl h
      · obtain ⟨rfl, rfl⟩ := hm
        exact Or.inl ((beaten_sound h0.1 h0.2 acc X R hL hs hb).trans h1 h2)
      · exact Or.inr ⟨a, b, hm, h1, h2⟩
    · obtain ⟨i1, i2⟩ := flt_spec q (X * 2 ^ (W + 11) + (S0 * 1024 + d0)) (R * 2 ^ (W + 11) + 1) (.cons S0 d0 acc)
        ⟨X, R, rfl, rfl, hL⟩ (by rintro S d (⟨rfl, rfl⟩ | h); exacts [h0, hs S d h]) hq'
      refine ⟨i1, fun S d h => i2 S d ?_⟩
      rcases h with ⟨a, b, hm, h1, h2⟩ | ⟨a, b, hm | hm, h1, h2⟩
      · exact Or.inl ⟨a, b, Or.inr hm, h1, h2⟩
      · exact Or.inl ⟨a, b, Or.inl hm, h1, h2⟩
      · exact Or.inr ⟨a, b, hm, h1, h2⟩

/-- two passes, so that neither order hides a beaten wheel -/
noncomputable def thin (W : ℕ) (q : Q) : Q :=
  flt (Nat.pow 2 (Nat.add W 11)) (Nat.pow 2 (Nat.add W 10)) (ones (Nat.add W 10))
    (flt (Nat.pow 2 (Nat.add W 11)) (Nat.pow 2 (Nat.add W 10)) (ones (Nat.add W 10)) q 0 0 .nil) 0 0 .nil

theorem thin_spec {W : ℕ} {q : Q} (hq : q.Small W) : (thin W q).Small W ∧ ∀ S d, q.Cov S d → (thin W q).Cov S d := by
  have h0 : Q.nil.Small W := fun _ _ h => h.elim
  obtain ⟨a1, a2⟩ := flt_spec q 0 0 .nil ⟨rfl, rfl⟩ h0 hq
  obtain ⟨b1, b2⟩ := flt_spec _ 0 0 .nil ⟨rfl, rfl⟩ h0 a1
  exact ⟨b1, fun S d h => b2 S d (Or.inr (a2 S d (Or.inr h)))⟩
end FCT.Wheel
