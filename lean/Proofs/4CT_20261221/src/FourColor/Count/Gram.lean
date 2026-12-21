-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Kempe

/-!
# Counting with chromograms

Pure word lemmas used by the counting version of the Kempe closure theorem:
* `matchg_stack_unique` — a chromogram and a trace determine the open-chord stack;
* `pairSum_kempeRot` — summing the matches of `s1 :: s2 :: w` over the pairs `(a, b)` with
  `a ≠ b`, `a + b = c` gives `mult s1 s2` times the match of `kempeRot s1 s2 w` against `c`;
* `dupSum` — the two duplicated prefixes of case (a).
-/

namespace FourColor
namespace Count

open Color

theorem matchStep_inj {e : Color} {s : GramSymbol} {lb lb' l1 l1' : List Bool}
    (h : matchStep e s lb = some l1) (h' : matchStep e s lb' = some l1') (he : l1 = l1') :
    lb = lb' := by
  subst he
  cases e <;> cases s <;>
    (rcases lb with _ | ⟨b, lb⟩ <;> rcases lb' with _ | ⟨b', lb'⟩ <;>
      (try cases b) <;> (try cases b') <;> simp [matchStep] at h h' <;>
      (try subst h) <;> simp_all)

/-- A chromogram and a trace determine the stack of open chords. -/
theorem matchg_stack_unique : ∀ (et : List Color) (w : Chromogram) (lb lb' : List Bool),
    matchg lb et w = true → matchg lb' et w = true → lb = lb' := by
  intro et
  induction et with
  | nil =>
    intro w lb lb' h h'
    cases w with
    | nil =>
      simp [matchg] at h h'
      subst h; subst h'; rfl
    | cons s w => simp [matchg] at h
  | cons e et ih =>
    intro w lb lb' h h'
    cases w with
    | nil => simp [matchg] at h
    | cons s w =>
      simp only [matchg] at h h'
      rcases h1 : matchStep e s lb with _ | l1 <;> rw [h1] at h
      · simp at h
      rcases h2 : matchStep e s lb' with _ | l2 <;> rw [h2] at h'
      · simp at h'
      exact matchStep_inj h1 h2 (ih w l1 l2 h h')

/-- The multiplicity of the merged chromogram in case (b). -/
def mult : GramSymbol → GramSymbol → ℕ
  | .push, .pop1 => 2
  | .push, .push => 1
  | .push, .skip => 1
  | .skip, .push => 1
  | _, _ => 0

/-- Indicator of a Boolean. -/
def ind (b : Bool) : ℕ := if b then 1 else 0


theorem sum_color {M : Type*} [AddCommMonoid M] (f : Color → M) :
    ∑ c, f c = f c0 + f c1 + f c2 + f c3 := by
  rw [show (Finset.univ : Finset Color) = {c0, c1, c2, c3} from rfl]
  simp [add_assoc]

theorem add_00 : (c0 : Color) + c0 = c0 := rfl
theorem add_01 : (c0 : Color) + c1 = c1 := rfl
theorem add_02 : (c0 : Color) + c2 = c2 := rfl
theorem add_03 : (c0 : Color) + c3 = c3 := rfl
theorem add_10 : (c1 : Color) + c0 = c1 := rfl
theorem add_11 : (c1 : Color) + c1 = c0 := rfl
theorem add_12 : (c1 : Color) + c2 = c3 := rfl
theorem add_13 : (c1 : Color) + c3 = c2 := rfl
theorem add_20 : (c2 : Color) + c0 = c2 := rfl
theorem add_21 : (c2 : Color) + c1 = c3 := rfl
theorem add_22 : (c2 : Color) + c2 = c0 := rfl
theorem add_23 : (c2 : Color) + c3 = c1 := rfl
theorem add_30 : (c3 : Color) + c0 = c3 := rfl
theorem add_31 : (c3 : Color) + c1 = c2 := rfl
theorem add_32 : (c3 : Color) + c2 = c1 := rfl
theorem add_33 : (c3 : Color) + c3 = c0 := rfl

attribute [local simp] add_00 add_01 add_02 add_03 add_10 add_11 add_12 add_13 add_20 add_21 add_22 add_23 add_30 add_31 add_32 add_33

/-- The number of ordered pairs `(a, b)`, `a ≠ b`, `a + b = c`, for which `a :: b :: R`
matches `w`. -/
def pairCount (c : Color) (R : List Color) (w : Chromogram) : ℕ :=
  ∑ ab : Color × Color, if ab.1 ≠ ab.2 ∧ ab.1 + ab.2 = c then ind (matchg [] (ab.1 :: ab.2 :: R) w) else 0

theorem ind_or_of_not_both {x y : Bool} (h : ¬ (x = true ∧ y = true)) :
    ind x + ind y = ind (x || y) := by
  cases x <;> cases y <;> simp_all [ind]

/-- **Counting form of `matchg_kempeRot_iff`.** -/
theorem pairCount_cons_cons (c : Color) (R : List Color) (s1 s2 : GramSymbol) (w : Chromogram) :
    pairCount c R (s1 :: s2 :: w) = mult s1 s2 * ind (matchg [] (c :: R) (kempeRot s1 s2 w)) := by
  have huniq : ¬ (matchg [true, false] R w = true ∧ matchg [false, true] R w = true) := by
    rintro ⟨h1, h2⟩
    exact absurd (matchg_stack_unique R w _ _ h1 h2) (by decide)
  unfold pairCount
  rw [Fintype.sum_prod_type]
  simp only [sum_color]
  cases c <;> cases s1 <;> cases s2 <;>
    simp [matchg, matchStep, kempeRot, mult, matchg_gramNeg, matchg_gramFlip] <;>
    (try simp [ind]) <;> (try (split_ifs <;> simp_all))

theorem pairCount_short (c : Color) (R : List Color) (w : Chromogram) (hw : w.length < 2) :
    pairCount c R w = 0 := by
  unfold pairCount
  refine Finset.sum_eq_zero fun ab _ => ?_
  split_ifs
  · have : matchg [] (ab.1 :: ab.2 :: R) w = false := by
      cases h : matchg [] (ab.1 :: ab.2 :: R) w
      · rfl
      · have := matchg_length _ _ _ h
        simp at this; omega
    simp [ind, this]
  · rfl

end Count
end FourColor
