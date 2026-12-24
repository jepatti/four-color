module

public import Bernhart.Finite

@[expose] public section

/-! # Turning a ring and reading it backwards -/

namespace Traces
open Fam Fam.Color

/-- the shape read backwards -/
def mir : Shape → Shape
  | .nil => .nil
  | .skip w => .skip .nil ++ mir w
  | .pair w v t => .pair .nil (mir v) t ++ mir w

theorem app_assoc (a b : Shape) : ∀ c : Shape, a ++ b ++ c = a ++ (b ++ c)
  | .nil => rfl
  | .skip c => by simp [app_assoc a b c]
  | .pair c d t => by simp [app_assoc a b c]
theorem mir_append (a : Shape) : ∀ b : Shape, mir (a ++ b) = mir b ++ mir a
  | .nil => by simp [mir]
  | .skip b => by simp only [Shape.append_skip, mir, mir_append a b, app_assoc]
  | .pair b d t => by simp only [Shape.append_pair, mir, mir_append a b, app_assoc]
theorem mir_mir : ∀ a : Shape, mir (mir a) = a
  | .nil => rfl
  | .skip a => by simp [mir, mir_append, mir_mir a]
  | .pair a b t => by simp [mir, mir_append, mir_mir a, mir_mir b]

theorem ms_mir {t : List Color} {w : Shape} (h : MS t w) : MS t.reverse (mir w) := by
  induction h with
  | nil => exact .nil
  | skip _ ih => simpa [mir] using (MS.skip .nil).append ih
  | pair _ _ hx hy hp i1 i2 =>
    simpa [mir] using (MS.pair .nil i2 hy hx (hp.imp (And.imp_right Eq.symm) (And.imp_right Ne.symm))).append i1

/-- the traces of `P`, read backwards -/
def revSet (P : List Color → Prop) (t : List Color) : Prop := P t.reverse

theorem leads_reverse {P : List Color → Prop} {t : List Color} (h : Leads P t) : Leads (revSet P) t.reverse := by
  refine leads_transfer (Dom := fun _ => True) List.reverse (fun t _ ht => by simpa [revSet] using ht) (fun g t => by simp) (fun _ _ _ => trivial)
    (fun t _ w' hw => ?_) trivial h
  obtain ⟨w, rfl⟩ := exists_shape hw
  refine ⟨spell (mir w), fits_spell.2 ?_, fun u hu => ⟨trivial, fits_spell.2 ?_⟩⟩
  · simpa using ms_mir (fits_spell.1 hw)
  · have := ms_mir (fits_spell.1 hu); rwa [mir_mir] at this

end Traces

namespace Bernhart
open List Fam Fam.Color

/-- the turns of a ring: by `2 (k / 2)` letters, and read backwards for odd `k` -/
def turn (k : ℕ) (t : List Color) : List Color :=
  let u := t.drop (2 * (k / 2)) ++ t.take (2 * (k / 2))
  bif Nat.beq (k % 2) 1 then u.reverse else u

theorem drop_take (t : List Color) (m : ℕ) : ∃ j, j ≤ m ∧ (j = m ∨ j = 0) ∧ t.drop m ++ t.take m = t.rotate j := by
  by_cases h : m ≤ t.length
  · exact ⟨m, le_rfl, .inl rfl, (rotate_eq_drop_append_take h).symm⟩
  · exact ⟨0, by omega, .inr rfl, by rw [drop_eq_nil_of_le (by omega), take_of_length_le (by omega)]; simp⟩

/-- A set of traces that is kept by the turns keeps what leads to it. -/
theorem leads_turn {P : List Color → Prop} (h1 : ∀ j t, P t → P (t.rotate (2 * j))) (h2 : ∀ t, P t → P t.reverse) (k : ℕ) (t : List Color)
    (h : Traces.Leads P t) : Traces.Leads P (turn k t) := by
  have : Traces.Leads P (t.drop (2 * (k / 2)) ++ t.take (2 * (k / 2))) := by
    obtain ⟨j, -, hj, e⟩ := drop_take t (2 * (k / 2))
    rw [e]
    refine (Traces.leads_rotate j h).mono ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases hj with rfl | rfl
    · exact h1 _ _ hs
    · simpa using hs
  unfold turn
  dsimp only
  cases Nat.beq (k % 2) 1
  · exact this
  · refine (Traces.leads_reverse this).mono fun t ht => ?_
    have := h2 _ ht; rwa [reverse_reverse] at this

end Bernhart
