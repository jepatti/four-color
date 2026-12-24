module

public import Traces.Basic
public import Mathlib.Tactic.Eval
public meta import Traces.Basic
public meta import Gen

@[expose] public section

/-!
# Closed sets from tables

A table lists the traces of a set, each with a word all of whose traces are in the set (`closed_of_table`).

The search programs in `Gen` write colors and symbols as numbers. During the build, `eval%` reads what they find and puts it into a definition.
-/

namespace Traces

/-- all traces that fit a word -/
def fills : List Bool → Word → List (List Color)
  | [], [] => [[]]
  | S, .skip :: w => (fills S w).map (c1 :: ·)
  | S, .opn :: w => (fills (false :: S) w).map (c2 :: ·) ++ (fills (true :: S) w).map (c3 :: ·)
  | b :: S, .same :: w => (fills S w).map ((if b then c3 else c2) :: ·)
  | b :: S, .diff :: w => (fills S w).map ((if b then c2 else c3) :: ·)
  | _, _ => []

theorem mem_fills : ∀ (w : Word) (S : List Bool) (t : List Color), fits S t w = true → t ∈ fills S w
  | [], [], [], _ => by simp [fills]
  | [], _ :: _, [], h => by simp at h
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h
  | s :: w, S, e :: t, h => by
    have ih := fun S' => mem_fills w S' t
    rcases S with _ | ⟨b, S⟩ <;> cases s <;> cases e <;> (try cases b) <;> simp [step] at h <;> simp [fills, ih _ h]

def allPerms : List Ren := [.same, .swap23, .swap12, .rot, .tor, .swap13]

theorem allPerms_mem (g : Ren) : g ∈ allPerms := by cases g <;> simp [allPerms]

/-- every trace of the table fits its word, and all traces of that word are in `P`, and so are all renamings of the trace -/
def tableOK (P : List Color → Bool) (T : List (List Color × Word)) : Bool :=
  T.all fun r => fits [] r.1 r.2 && (fills [] r.2).all P && allPerms.all fun g => P (r.1.map g)

/-- **A set of traces with a table of words is closed.** -/
theorem closed_of_table {P : List Color → Bool} {T : List (List Color × Word)} (hT : tableOK P T = true)
    (hP : ∀ t, P t = true → ∃ w, (t, w) ∈ T) : Closed fun t => P t = true := by
  intro t ht
  obtain ⟨w, hw⟩ := hP t ht
  have h := List.all_eq_true.1 hT _ hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun g => h.2 g (allPerms_mem g), w, h.1.1, fun t' h' => h.1.2 _ (mem_fills _ _ _ h')⟩

theorem mem_of_lookup {T : List (List Color × Word)} {l : List (List Color)} {P : List Color → Bool}
    (h : (l.all fun t => !P t || (T.lookup t).isSome) = true) {t : List Color} (hl : t ∈ l) (ht : P t = true) :
    ∃ w, (t, w) ∈ T := by
  have := List.all_eq_true.1 h t hl
  rw [ht, Bool.not_true, Bool.false_or, Option.isSome_iff_exists] at this
  obtain ⟨w, hw⟩ := this
  obtain ⟨a, b, rfl, -⟩ := List.lookup_eq_some_iff.1 hw
  exact ⟨w, by simp⟩

open Lean

public meta section

def color : ℕ → Color := Fam.Color.of

def sym : ℕ → Sym
  | 0 => .opn
  | 1 => .skip
  | 2 => .same
  | _ => .diff

def word (u : List ℕ) : Word := u.map sym

/-- a trace and a word that fits it -/
def set (r : List ℕ × List ℕ) : List Color × Word := (r.1.map color, word r.2)

instance : ToExpr Color where
  toTypeExpr := mkConst ``Fam.Color
  toExpr
    | .c0 => mkConst ``Fam.Color.c0
    | .c1 => mkConst ``Fam.Color.c1
    | .c2 => mkConst ``Fam.Color.c2
    | .c3 => mkConst ``Fam.Color.c3

instance : ToExpr Sym where
  toTypeExpr := mkConst ``Sym
  toExpr
    | .opn => mkConst ``Sym.opn
    | .skip => mkConst ``Sym.skip
    | .same => mkConst ``Sym.same
    | .diff => mkConst ``Sym.diff

end

end Traces
