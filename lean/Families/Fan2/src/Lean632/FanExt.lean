import FourColor.Chromogram
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod

/-!
# The fan configuration's colorings (fan lemma, obligation O2)

The n − 2 fan with n = m + 2 odd, m = 2T + 1: hub `h`, fives `v_1 .. v_m`, ring of length
`m + 3 = 2T + 4` in the order `h_2, r_0, r_1, .., r_m, h_1`, i.e. position `0` is `h_2`, position
`j + 1` is `r_j`, position `2T + 3` is `h_1`; a ring coloring is `φ : ℕ → Color` with
`φ (2T + 4) = φ 0`.  Five `v_i` touches the hub and the ring positions `i, i + 1`; `v_1` also
touches position `0` and `v_m` also position `m + 1 = 2T + 2`... (`h_1`, position `2T + 3`).

`Ext T φ`: the ring coloring extends to hub and fives.  `extRun` decides it by a left-to-right
automaton over pairs of ring positions; `ext_of_run` is its soundness.  The families of ring
colorings used by the hand proof are shown to extend by finite invariants (`decide`).
-/

namespace FourColor
namespace Fan

open Color

/-- Ring coloring extends to hub and fives (hub color `c`). -/
def Ext (T : ℕ) (φ : ℕ → Color) : Prop :=
  ∃ c : Color, ∃ v : ℕ → Color, c ≠ φ 0 ∧ c ≠ φ (2 * T + 3) ∧
    (∀ i, 1 ≤ i → i ≤ 2 * T + 1 → v i ≠ c ∧ v i ≠ φ i ∧ v i ≠ φ (i + 1)) ∧
    (∀ i, 1 ≤ i → i < 2 * T + 1 → v i ≠ v (i + 1)) ∧
    v 1 ≠ φ 0 ∧ v (2 * T + 1) ≠ φ (2 * T + 3)

/-- A set of non-zero colors, as membership bits for `c1, c2, c3`. -/
abbrev CS := Bool × Bool × Bool

def CS.mem : CS → Color → Bool
  | _, .c0 => false
  | (b, _, _), .c1 => b
  | (_, b, _), .c2 => b
  | (_, _, b), .c3 => b

/-- The colors avoiding `0, u, v, w`. -/
def allowed3 (u v w : Color) : CS :=
  (decide (c1 ≠ u ∧ c1 ≠ v ∧ c1 ≠ w), decide (c2 ≠ u ∧ c2 ≠ v ∧ c2 ≠ w),
    decide (c3 ≠ u ∧ c3 ≠ v ∧ c3 ≠ w))

/-- The colors of the next five: avoiding `0, u, v` and some color of the previous five. -/
def stepCS (S : CS) (u v : Color) : CS :=
  (decide (c1 ≠ u ∧ c1 ≠ v ∧ (S.mem c2 || S.mem c3) = true),
   decide (c2 ≠ u ∧ c2 ≠ v ∧ (S.mem c1 || S.mem c3) = true),
   decide (c3 ≠ u ∧ c3 ≠ v ∧ (S.mem c1 || S.mem c2) = true))

/-- Two fives at once: ring colors `last, p, q` around `v_{2t+2}, v_{2t+3}`. -/
def pairStep (st : CS × Color) (pq : Color × Color) : CS × Color :=
  (stepCS (stepCS st.1 st.2 pq.1) pq.1 pq.2, pq.2)

theorem allowed3_mem : ∀ u v w c, (allowed3 u v w).mem c = true →
    c ≠ 0 ∧ c ≠ u ∧ c ≠ v ∧ c ≠ w := by decide

theorem stepCS_mem : ∀ S u v c, (stepCS S u v).mem c = true →
    c ≠ 0 ∧ c ≠ u ∧ c ≠ v ∧ ∃ d, S.mem d = true ∧ d ≠ c := by
  have : ∀ S u v c, (stepCS S u v).mem c = true →
      c ≠ 0 ∧ c ≠ u ∧ c ≠ v ∧ ∃ d ∈ [c1, c2, c3], S.mem d = true ∧ d ≠ c := by decide
  intro S u v c h
  obtain ⟨h1, h2, h3, d, -, hd⟩ := this S u v c h
  exact ⟨h1, h2, h3, d, hd⟩

/-- The automaton run: state after the fives `v_1 .. v_{2t+1}`. -/
def extRun (φ : ℕ → Color) : ℕ → CS × Color
  | 0 => (allowed3 (φ 0) (φ 1) (φ 2), φ 2)
  | t + 1 => pairStep (extRun φ t) (φ (2 * t + 3), φ (2 * t + 4))

theorem extRun_snd (φ : ℕ → Color) : ∀ t, (extRun φ t).2 = φ (2 * t + 2)
  | 0 => rfl
  | t + 1 => by simp [extRun, pairStep]; ring_nf

/-- Valid colors of `v_1 .. v_n` (hub color `c`). -/
def ValidTo (φ : ℕ → Color) (c : Color) (v : ℕ → Color) (n : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → v i ≠ c ∧ v i ≠ φ i ∧ v i ≠ φ (i + 1)) ∧
    (∀ i, 1 ≤ i → i < n → v i ≠ v (i + 1)) ∧ v 1 ≠ φ 0

theorem validTo_step {φ : ℕ → Color} {v : ℕ → Color} {n : ℕ} (hn : 1 ≤ n)
    (hv : ValidTo φ 0 v n) (d : Color) (hd : d ≠ 0 ∧ d ≠ φ (n + 1) ∧ d ≠ φ (n + 2))
    (hne : v n ≠ d) :
    ValidTo φ 0 (Function.update v (n + 1) d) (n + 1) := by
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨fun i hi1 hi2 => ?_, fun i hi1 hi2 => ?_, ?_⟩
  · rcases (show i ≤ n ∨ i = n + 1 by omega) with h | rfl
    · rw [Function.update_of_ne (by omega)]; exact h1 i hi1 h
    · simp only [Function.update_self]; exact ⟨hd.1, hd.2.1, hd.2.2⟩
  · rcases (show i + 1 ≤ n ∨ i = n by omega) with h | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h2 i hi1 (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_self]; exact hne
  · rw [Function.update_of_ne (by omega)]; exact h3

theorem extRun_sound (φ : ℕ → Color) : ∀ t c, (extRun φ t).1.mem c = true →
    ∃ v, v (2 * t + 1) = c ∧ ValidTo φ 0 v (2 * t + 1)
  | 0, c, h => by
    obtain ⟨h0, hu, hv, hw⟩ := allowed3_mem _ _ _ _ h
    refine ⟨fun _ => c, rfl, fun i hi1 hi2 => ?_, fun i hi1 hi2 => by omega, hu⟩
    obtain rfl : i = 1 := by omega
    exact ⟨h0, hv, hw⟩
  | t + 1, c, h => by
    simp only [extRun, pairStep] at h
    obtain ⟨hc0, hcu, hcv, d, hd, hdc⟩ := stepCS_mem _ _ _ _ h
    obtain ⟨hd0, hdu, hdv, e, he, hed⟩ := stepCS_mem _ _ _ _ hd
    obtain ⟨v, hve, hv⟩ := extRun_sound φ t e he
    rw [extRun_snd] at hdu
    have h1 := validTo_step (by omega) hv d
      ⟨hd0, by rw [show 2 * t + 1 + 1 = 2 * t + 2 by ring]; exact hdu,
        by rw [show 2 * t + 1 + 2 = 2 * t + 3 by ring]; exact hdv⟩ (by rw [hve]; exact hed)
    have h2 := validTo_step (by omega) h1 c
      ⟨hc0, by rw [show 2 * t + 1 + 1 + 1 = 2 * t + 3 by ring]; exact hcu,
        by rw [show 2 * t + 1 + 1 + 2 = 2 * t + 4 by ring]; exact hcv⟩
      (by simp only [Function.update_self]; exact hdc)
    refine ⟨_, ?_, by rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring]; exact h2⟩
    simp [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring]

/-- **Soundness of the automaton.** -/
theorem ext_of_run {T : ℕ} {φ : ℕ → Color} (h0 : φ 0 ≠ 0) (h1 : φ (2 * T + 3) ≠ 0)
    (c : Color) (hc : (extRun φ T).1.mem c = true) (hcb : c ≠ φ (2 * T + 3)) : Ext T φ := by
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := extRun_sound φ T c hc
  exact ⟨0, v, h0.symm, h1.symm, hv2, hv3, hv4, by rw [hv1]; exact hcb⟩

/-! ### Runs through a pattern automaton -/

/-- If the pairs of a ring coloring follow a pattern automaton (`tr`) whose product with the
run keeps an invariant `inv`, the invariant holds at the end. -/
theorem run_inv {Ph : Type} (tr : Ph → Color × Color → Ph → Prop)
    (inv : Ph → CS × Color → Prop)
    (hinv : ∀ p st pq p', inv p st → tr p pq p' → inv p' (pairStep st pq))
    (φ : ℕ → Color) (ph : ℕ → Ph) (T : ℕ) (h0 : inv (ph 0) (extRun φ 0))
    (htr : ∀ t < T, tr (ph t) (φ (2 * t + 3), φ (2 * t + 4)) (ph (t + 1))) :
    inv (ph T) (extRun φ T) := by
  induction T with
  | zero => exact h0
  | succ T ih =>
    exact hinv _ _ _ _ (ih fun t ht => htr t (by omega)) (htr T (by omega))


/-- `run_inv` from pair `t₀` on. -/
theorem run_inv_from {Ph : Type} (tr : Ph → Color × Color → Ph → Prop)
    (inv : Ph → CS × Color → Prop)
    (hinv : ∀ p st pq p', inv p st → tr p pq p' → inv p' (pairStep st pq))
    (φ : ℕ → Color) (ph : ℕ → Ph) (t₀ : ℕ) (h0 : inv (ph t₀) (extRun φ t₀)) :
    ∀ T, t₀ ≤ T → (∀ t, t₀ ≤ t → t < T → tr (ph t) (φ (2 * t + 3), φ (2 * t + 4)) (ph (t + 1))) →
      inv (ph T) (extRun φ T) := by
  intro T hT htr
  induction T with
  | zero => obtain rfl : t₀ = 0 := by omega
            exact h0
  | succ T ih =>
    rcases (show t₀ = T + 1 ∨ t₀ ≤ T by omega) with h | h
    · subst h; exact h0
    · exact hinv _ _ _ _ (ih h fun t h1 h2 => htr t h1 (by omega)) (htr T h (by omega))

/-! ### Lemma M: the level-0 colorings extend -/

def CS.card (S : CS) : ℕ := (if S.1 then 1 else 0) + (if S.2.1 then 1 else 0) + (if S.2.2 then 1 else 0)

/-- Invariant of Lemma M (computed: the reachable states are `{a}` and the 2-sets). -/
def invM (a : Color) (st : CS × Color) : Bool :=
  st.2 == 0 && (st.1.card == 2 || (st.1.card == 1 && st.1.mem a))

theorem famM_start : ∀ a x y : Color, a ≠ 0 → x ≠ a → y ≠ 0 → y ≠ a → x ≠ y →
    invM a (pairStep (allowed3 a x a, a) (y, 0)) = true := by decide

theorem famM_step : ∀ (a : Color) (st : CS × Color) (s : Color), invM a st = true → s ≠ 0 →
    invM a (pairStep st (s, 0)) = true := by decide

theorem famM_end : ∀ (a : Color) (st : CS × Color) (b : Color), invM a st = true → b ≠ 0 →
    b ≠ a → ∃ c ∈ [c1, c2, c3], st.1.mem c = true ∧ c ≠ b := by decide

/-- **Lemma M** (level 0): with `h_2 = r_1 = a`, `r_0 = x`, `r_2 = y ≠ x`, odd `r_j = 0`
(`j ≥ 3`, hub color `0`) and `h_1 ∉ {0, a}`, the ring coloring extends. -/
theorem ext_M {T : ℕ} (hT : 1 ≤ T) {φ : ℕ → Color} (ha : φ 0 ≠ 0) (h2 : φ 2 = φ 0)
    (hx : φ 1 ≠ φ 0) (hy0 : φ 3 ≠ 0) (hya : φ 3 ≠ φ 0) (hxy : φ 1 ≠ φ 3)
    (hodd : ∀ t < T, φ (2 * t + 4) = 0) (hs : ∀ t < T, φ (2 * t + 3) ≠ 0)
    (hb0 : φ (2 * T + 3) ≠ 0) (hba : φ (2 * T + 3) ≠ φ 0) : Ext T φ := by
  have h1 : invM (φ 0) (extRun φ 1) = true := by
    simp only [extRun, h2]
    have := famM_start (φ 0) (φ 1) (φ 3) ha hx hy0 hya hxy
    rw [show 2 * 0 + 3 = 3 by rfl, show 2 * 0 + 4 = 4 by rfl, show (4 : ℕ) = 2 * 0 + 4 by rfl,
      hodd 0 (by omega)]
    exact this
  have hrun := run_inv_from (Ph := Unit) (fun _ pq _ => pq.2 = 0 ∧ pq.1 ≠ 0)
    (fun _ st => invM (φ 0) st = true)
    (fun _ st pq _ hst ⟨hq, hp⟩ => by
      obtain ⟨p, q⟩ := pq; simp only at hq hp; subst hq; exact famM_step _ _ _ hst hp)
    φ (fun _ => ()) 1 h1 T hT (fun t _ ht => ⟨hodd t ht, hs t ht⟩)
  obtain ⟨c, -, hc, hcb⟩ := famM_end _ _ _ hrun hb0 hba
  exact ext_of_run ha hb0 c hc hcb

/-! ### Step 3: one swap, `r_1` recolored `0` -/

def inv3List : List (Color × Color × Bool × (CS × Color)) := [
  (c2, c2, true, ((true, true, false), c0)),
  (c2, c2, true, ((true, false, true), c0)),
  (c2, c2, true, ((false, true, true), c0)),
  (c2, c2, true, ((false, false, true), c0)),
  (c2, c3, false, ((false, false, true), c0)),
  (c2, c3, true, ((true, true, false), c0)),
  (c2, c3, true, ((true, false, true), c0)),
  (c2, c3, true, ((false, true, true), c0)),
  (c3, c2, false, ((false, true, false), c0)),
  (c3, c2, true, ((true, true, false), c0)),
  (c3, c2, true, ((true, false, true), c0)),
  (c3, c2, true, ((false, true, true), c0)),
  (c3, c3, true, ((true, true, false), c0)),
  (c3, c3, true, ((true, false, true), c0)),
  (c3, c3, true, ((false, true, true), c0)),
  (c3, c3, true, ((false, true, false), c0))]

def inv3 (y b : Color) (fl : Bool) (st : CS × Color) : Bool := (y, b, fl, st) ∈ inv3List

theorem fam3_start : ∀ y b : Color, (y = c2 ∨ y = c3) → (b = c2 ∨ b = c3) →
    inv3 y b (b == y) (pairStep (allowed3 c1 y 0, 0) (y, 0)) = true := by decide

theorem fam3_step : ∀ (y b : Color) (fl : Bool) (st : CS × Color) (s : Color),
    inv3 y b fl st = true → s ≠ 0 → inv3 y b (fl || s == b) (pairStep st (s, 0)) = true := by
  decide

theorem fam3_end : ∀ (y b : Color) (st : CS × Color), inv3 y b true st = true →
    ∃ c ∈ [c1, c2, c3], st.1.mem c = true ∧ c ≠ b := by decide

/-- **Step 3, same chain**: `h_2 = a = c1`, `r_0 = r_2 = y ∈ {c2, c3}`, `r_1 = 0`, odd `r_j = 0`,
`h_1 = b ∈ {c2, c3}` with `b = y` or `b` among the even `r_j` (`j ≥ 4`): extends. -/
theorem ext_3 {T : ℕ} (hT : 1 ≤ T) {φ : ℕ → Color} (ha : φ 0 = c1) (h2 : φ 2 = 0)
    (hy : φ 3 = c2 ∨ φ 3 = c3) (h1 : φ 1 = φ 3)
    (hodd : ∀ t < T, φ (2 * t + 4) = 0) (hs : ∀ t < T, φ (2 * t + 3) ≠ 0)
    (hb : φ (2 * T + 3) = c2 ∨ φ (2 * T + 3) = c3)
    (hseen : φ (2 * T + 3) = φ 3 ∨ ∃ t, 1 ≤ t ∧ t < T ∧ φ (2 * t + 3) = φ (2 * T + 3)) :
    Ext T φ := by
  set y := φ 3; set b := φ (2 * T + 3)
  -- the flag: `b` seen among `r_2, .., r_{2t}`
  classical
  let F : ℕ → Prop := fun t => b = y ∨ ∃ t', 1 ≤ t' ∧ t' < t ∧ φ (2 * t' + 3) = b
  let fl : ℕ → Bool := fun t => decide (F t)
  have hfl1 : fl 1 = (b == y) := by
    simp only [fl, F]; by_cases h : b = y <;> simp [h] <;> omega
  have hflS : ∀ t, 1 ≤ t → fl (t + 1) = (fl t || φ (2 * t + 3) == b) := by
    intro t ht
    simp only [fl, F]
    by_cases hx : φ (2 * t + 3) = b
    · simp only [hx, beq_self_eq_true, Bool.or_true, decide_eq_true_eq]
      exact Or.inr ⟨t, ht, by omega, hx⟩
    · have : (φ (2 * t + 3) == b) = false := by simpa using hx
      rw [this, Bool.or_false]
      apply decide_eq_decide.2
      constructor
      · rintro (h | ⟨t', h1', h2', h3'⟩)
        · exact Or.inl h
        · rcases (show t' < t ∨ t' = t by omega) with h' | rfl
          · exact Or.inr ⟨t', h1', h', h3'⟩
          · exact absurd h3' hx
      · rintro (h | ⟨t', h1', h2', h3'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨t', h1', by omega, h3'⟩
  have hst1 : inv3 y b (fl 1) (extRun φ 1) = true := by
    rw [hfl1]
    have := fam3_start y b hy hb
    simp only [extRun, ha, h1, h2] at this ⊢
    rw [show 2 * 0 + 3 = 3 by rfl, show 2 * 0 + 4 = 4 by rfl, show (4 : ℕ) = 2 * 0 + 4 by rfl,
      hodd 0 (by omega)]
    exact this
  have hrun := run_inv_from (Ph := Bool)
    (fun f pq f' => pq.2 = 0 ∧ pq.1 ≠ 0 ∧ f' = (f || pq.1 == b))
    (fun f st => inv3 y b f st = true)
    (fun f st pq f' hst ⟨hq, hp, hf⟩ => by
      obtain ⟨p, q⟩ := pq; simp only at hq hp hf; subst hq hf; exact fam3_step _ _ _ _ _ hst hp)
    φ fl 1 hst1 T hT (fun t ht1 ht => ⟨hodd t ht, hs t ht, hflS t ht1⟩)
  have hflT : fl T = true := by
    simp only [fl, F, decide_eq_true_eq]
    rcases hseen with h | ⟨t, h1', h2', h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, h1', h2', h3⟩
  rw [hflT] at hrun
  obtain ⟨c, -, hc, hcb⟩ := fam3_end _ _ _ hrun
  have hb0 : b ≠ 0 := by rcases hb with h | h <;> rw [h] <;> decide
  exact ext_of_run (by rw [ha]; decide) hb0 c hc hcb


/-! ### Step 4, case C: two swaps, then rule P -/

/-- The pattern of the ring after the case-C swaps (`g = c1`, `b = a + c1`), on the pairs
`(r_{2t+2}, r_{2t+3})`.  Phases: `0` start with `r_1 = a`, `1` start with `r_1 = b`, `2` before
`l` (`r_j ∈ {g, b}`), `3` the window `W` (pairs `(0, g)`; entered by `(b, g)` at `l`), `4` after
`u` (entered by `(a, 0)`; then `r_j ∈ {a, g}`). -/
def trC (a : Color) : Fin 5 → Color × Color → Fin 5 → Bool
  | 0, pq, p' => pq == (0, c1) && p' == 3
  | 1, pq, p' => pq == (c1, 0) && p' == 2
  | 2, pq, p' => ((pq == (c1, 0) || pq == (a + c1, 0)) && p' == 2) || (pq == (a + c1, c1) && p' == 3)
  | 3, pq, p' => (pq == (0, c1) && p' == 3) || (pq == (a, 0) && p' == 4)
  | 4, pq, p' => (pq == (a, 0) || pq == (c1, 0)) && p' == 4

def invCList : List (Color × Fin 5 × (CS × Color)) := [
  (c2, 0, ((true, false, true), c2)),
  (c2, 1, ((true, false, false), c3)),
  (c2, 2, ((true, true, false), c0)),
  (c2, 2, ((false, true, true), c0)),
  (c2, 2, ((false, false, true), c0)),
  (c2, 3, ((false, true, true), c1)),
  (c2, 3, ((false, true, false), c1)),
  (c2, 4, ((true, false, true), c0)),
  (c2, 4, ((true, false, false), c0)),
  (c2, 4, ((false, true, true), c0)),
  (c3, 0, ((true, true, false), c3)),
  (c3, 1, ((true, false, false), c2)),
  (c3, 2, ((true, false, true), c0)),
  (c3, 2, ((false, true, true), c0)),
  (c3, 2, ((false, true, false), c0)),
  (c3, 3, ((false, true, true), c1)),
  (c3, 3, ((false, false, true), c1)),
  (c3, 4, ((true, true, false), c0)),
  (c3, 4, ((true, false, false), c0)),
  (c3, 4, ((false, true, true), c0))]

def invC (a : Color) (p : Fin 5) (st : CS × Color) : Bool := (a, p, st) ∈ invCList

theorem famC_start : ∀ a : Color, (a = c2 ∨ a = c3) →
    invC a 0 (allowed3 a 0 a, a) = true ∧ invC a 1 (allowed3 a 0 (a + c1), a + c1) = true := by
  decide

theorem famC_step : ∀ (a : Color) (p : Fin 5) (st : CS × Color) (pq : Color × Color) (p' : Fin 5),
    (a = c2 ∨ a = c3) → invC a p st = true → trC a p pq p' = true →
    invC a p' (pairStep st pq) = true := by decide

theorem famC_end : ∀ (a : Color) (p : Fin 5) (st : CS × Color), invC a p st = true →
    (p = 3 ∨ p = 4) → ∃ c ∈ [c1, c2, c3], st.1.mem c = true ∧ c ≠ a + c1 := by decide

/-- **Case C coloring** (rule P, checked by the automaton): if the ring after the two swaps
follows the pattern `trC`, it extends. -/
theorem ext_C {T : ℕ} {φ : ℕ → Color} {a : Color} (ha : a = c2 ∨ a = c3) (h0 : φ 0 = a)
    (h1 : φ 1 = 0) (h2 : φ 2 = a ∨ φ 2 = a + c1) (hb : φ (2 * T + 3) = a + c1)
    (ph : ℕ → Fin 5) (hph0 : ph 0 = if φ 2 = a then 0 else 1)
    (htr : ∀ t < T, trC a (ph t) (φ (2 * t + 3), φ (2 * t + 4)) (ph (t + 1)) = true)
    (hend : ph T = 3 ∨ ph T = 4) : Ext T φ := by
  have hst0 : invC a (ph 0) (extRun φ 0) = true := by
    obtain ⟨hA, hB⟩ := famC_start a ha
    simp only [extRun, h0, h1]
    rcases h2 with h | h
    · rw [hph0, if_pos h, h]; exact hA
    · have : φ 2 ≠ a := by rw [h]; rcases ha with rfl | rfl <;> decide
      rw [hph0, if_neg this, h]; exact hB
  have hrun := run_inv (Ph := Fin 5) (fun p pq p' => trC a p pq p' = true)
    (fun p st => invC a p st = true)
    (fun p st pq p' hst htr => famC_step a p st pq p' ha hst htr) φ ph T hst0 htr
  obtain ⟨c, -, hc, hcb⟩ := famC_end _ _ _ hrun hend
  have ha0 : φ 0 ≠ 0 := by rw [h0]; rcases ha with rfl | rfl <;> decide
  have hb0 : φ (2 * T + 3) ≠ 0 := by rw [hb]; rcases ha with rfl | rfl <;> decide
  exact ext_of_run ha0 hb0 c hc (by rw [hb]; exact hcb)

end Fan
end FourColor
