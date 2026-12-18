import FourColorGeometry.Franklin.FrSymData
/-!
# Franklin family: the extension automaton `FrK.V0` only accepts ring words that extend into hub and wheel

Lean frame order (`cpring` rotated by 2): `s0 t s1` then `x r x r … r x`.  Wheel: five `fb` (next to `s0, t`),
five `fa` (next to `t, s1`), then the sixes in reading order, the first next to `s1` and the next `x r`,
each next one sharing the corner `r`; the last six (color `z`) has corners the last `r` and `s0`
and is next to `fb`.  The hub `h` is next to every wheel face.
-/
namespace FourColor.Sym.FrLink
open FourColor Color FourColor.Sym

/-- the run of sixes after `s1`: current six color `c`; `z` = color of the last six -/
inductive SixRun (h z : Color) : Color → List Color → Prop
  | fin {c a r b : Color} : a ≠ c → r ≠ c → z ≠ c → r ≠ z → b ≠ z → SixRun h z c [a, r, b]
  | cons {c a r y : Color} {u : List Color} : a ≠ c → r ≠ c → y ≠ h → y ≠ c → r ≠ y →
      SixRun h z y u → SixRun h z c (a :: r :: u)

/-- ring word `w` (frame order) extends to a proper coloring of hub and wheel -/
def ExtFr (w : List Color) : Prop :=
  ∃ (h fb z fa c s0 t s1 : Color) (u : List Color), w = s0 :: t :: s1 :: u ∧
    h ≠ fb ∧ h ≠ z ∧ fb ≠ z ∧ s0 ≠ fb ∧ s0 ≠ z ∧ t ≠ fb ∧ fa ≠ h ∧ fa ≠ fb ∧ t ≠ fa ∧
    s1 ≠ fa ∧ c ≠ h ∧ c ≠ fa ∧ s1 ≠ c ∧ SixRun h z c u

inductive St
  | S | A (h fb z : Color) | B (h z fa : Color) | X (h z x : Color) | R (h z x : Color) | L (z : Color) | ACC
  deriving DecidableEq

/-- one transition, exactly as the Python step function (frsym.g0step) -/
def stepB : St → Color → St → Bool
  | .S, c, .A h fb z => decide (h ≠ fb ∧ h ≠ z ∧ fb ≠ z ∧ c ≠ fb ∧ c ≠ z)
  | .A h fb z, c, .B h' z' fa => decide (h' = h ∧ z' = z ∧ c ≠ fb ∧ fa ≠ h ∧ fa ≠ fb ∧ c ≠ fa)
  | .B h z fa, c, .X h' z' x => decide (h' = h ∧ z' = z ∧ c ≠ fa ∧ x ≠ h ∧ x ≠ fa ∧ c ≠ x)
  | .X h z x, c, .R h' z' x' => decide (h' = h ∧ z' = z ∧ x' = x ∧ c ≠ x)
  | .R h z x, c, .X h' z' y => decide (h' = h ∧ z' = z ∧ c ≠ x ∧ y ≠ h ∧ y ≠ x ∧ c ≠ y)
  | .R _ z x, c, .L z' => decide (z' = z ∧ c ≠ x ∧ z ≠ x ∧ c ≠ z)
  | .L z, c, .ACC => decide (c ≠ z)
  | _, _, _ => false

def RunS : St → List Color → St → Prop
  | p, [], q => p = q
  | p, c :: u, q => ∃ m, stepB p c m = true ∧ RunS m u q

def names : List St := [.S, (.A c0 c1 c2), (.A c0 c1 c3), (.A c0 c2 c1), (.A c0 c2 c3), (.A c0 c3 c1), (.A c0 c3 c2), (.A c1 c2 c3), (.A c1 c3 c2), (.A c2 c1 c3), (.A c2 c3 c1), (.A c3 c1 c2), (.A c3 c2 c1), (.A c1 c0 c2), (.A c1 c0 c3), (.A c1 c2 c0), (.A c1 c3 c0), (.A c2 c0 c3), (.A c2 c3 c0), (.A c3 c0 c2), (.A c3 c2 c0), (.A c2 c0 c1), (.A c2 c1 c0), (.A c3 c0 c1), (.A c3 c1 c0), (.B c0 c2 c2), (.B c0 c2 c3), (.B c0 c3 c2), (.B c0 c3 c3), (.B c0 c1 c1), (.B c0 c1 c3), (.B c0 c3 c1), (.B c0 c1 c2), (.B c0 c2 c1), (.B c1 c3 c3), (.B c1 c3 c0), (.B c1 c2 c2), (.B c1 c2 c0), (.B c2 c3 c3), (.B c2 c3 c0), (.B c2 c1 c1), (.B c2 c1 c0), (.B c3 c2 c2), (.B c3 c2 c0), (.B c3 c1 c1), (.B c3 c1 c0), (.B c1 c2 c3), (.B c1 c3 c2), (.B c1 c0 c3), (.B c1 c0 c0), (.B c1 c0 c2), (.B c2 c3 c1), (.B c2 c0 c1), (.B c2 c0 c0), (.B c3 c2 c1), (.B c3 c0 c1), (.B c3 c0 c0), (.B c2 c1 c3), (.B c2 c0 c3), (.B c3 c1 c2), (.B c3 c0 c2), (.X c0 c2 c1), (.X c0 c2 c3), (.X c0 c2 c2), (.X c0 c3 c1), (.X c0 c3 c3), (.X c0 c3 c2), (.X c0 c1 c2), (.X c0 c1 c3), (.X c0 c1 c1), (.X c1 c3 c2), (.X c1 c3 c0), (.X c1 c3 c3), (.X c1 c2 c3), (.X c1 c2 c0), (.X c1 c2 c2), (.X c2 c3 c1), (.X c2 c3 c0), (.X c2 c3 c3), (.X c2 c1 c3), (.X c2 c1 c0), (.X c2 c1 c1), (.X c3 c2 c1), (.X c3 c2 c0), (.X c3 c2 c2), (.X c3 c1 c2), (.X c3 c1 c0), (.X c3 c1 c1), (.X c1 c0 c2), (.X c1 c0 c0), (.X c1 c0 c3), (.X c2 c0 c3), (.X c2 c0 c0), (.X c2 c0 c1), (.X c3 c0 c2), (.X c3 c0 c0), (.X c3 c0 c1), (.R c0 c2 c1), (.R c0 c2 c3), (.R c0 c2 c2), (.R c0 c3 c1), (.R c0 c3 c3), (.R c0 c3 c2), (.R c0 c1 c2), (.R c0 c1 c3), (.R c0 c1 c1), (.R c1 c3 c2), (.R c1 c3 c0), (.R c1 c3 c3), (.R c1 c2 c3), (.R c1 c2 c0), (.R c1 c2 c2), (.R c2 c3 c1), (.R c2 c3 c0), (.R c2 c3 c3), (.R c2 c1 c3), (.R c2 c1 c0), (.R c2 c1 c1), (.R c3 c2 c1), (.R c3 c2 c0), (.R c3 c2 c2), (.R c3 c1 c2), (.R c3 c1 c0), (.R c3 c1 c1), (.R c1 c0 c2), (.R c1 c0 c0), (.R c1 c0 c3), (.R c2 c0 c3), (.R c2 c0 c0), (.R c2 c0 c1), (.R c3 c0 c2), (.R c3 c0 c0), (.R c3 c0 c1), (.L c2), (.L c3), (.L c1), (.L c0), .ACC]
def nm (i : ℕ) : St := names.getD i .ACC

theorem simB : FrK.V0.E.all (fun e => stepB (nm e.1) e.2.1 (nm e.2.2)) = true := by decide +kernel
theorem nm0 : nm 0 = .S := by decide +kernel
theorem nmACC : nm 137 = .ACC := by decide +kernel

theorem sim {a b : ℕ} {u : List Color} (h : Run FrK.V0.E a u b) : RunS (nm a) u (nm b) := by
  induction u generalizing a with
  | nil => exact congrArg nm h
  | cons c u ih =>
    obtain ⟨m, hm, hr⟩ := h
    exact ⟨nm m, (List.all_eq_true.1 simB _ hm), ih hr⟩

theorem acc_runS {w : List Color} (h : FrK.V0.Acc w) : RunS .S w .ACC := by
  obtain ⟨s, hs, f, hf, hr⟩ := h
  have h0 : s = 0 := by simpa [FrK.V0] using hs
  have h1 : f = 137 := by simpa [FrK.V0] using hf
  subst h0; subst h1
  rw [← nm0, ← nmACC]
  exact sim hr

theorem sS {c : Color} {m : St} (e : stepB .S c m = true) :
    ∃ h fb z, m = .A h fb z ∧ h ≠ fb ∧ h ≠ z ∧ fb ≠ z ∧ c ≠ fb ∧ c ≠ z := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sA {h fb z c : Color} {m : St} (e : stepB (.A h fb z) c m = true) :
    ∃ fa, m = .B h z fa ∧ c ≠ fb ∧ fa ≠ h ∧ fa ≠ fb ∧ c ≠ fa := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sB {h z fa c : Color} {m : St} (e : stepB (.B h z fa) c m = true) :
    ∃ x, m = .X h z x ∧ c ≠ fa ∧ x ≠ h ∧ x ≠ fa ∧ c ≠ x := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sX {h z x c : Color} {m : St} (e : stepB (.X h z x) c m = true) : m = .R h z x ∧ c ≠ x := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sR {h z x c : Color} {m : St} (e : stepB (.R h z x) c m = true) :
    (∃ y, m = .X h z y ∧ c ≠ x ∧ y ≠ h ∧ y ≠ x ∧ c ≠ y) ∨ (m = .L z ∧ c ≠ x ∧ z ≠ x ∧ c ≠ z) := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sL {z c : Color} {m : St} (e : stepB (.L z) c m = true) : m = .ACC ∧ c ≠ z := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sACC {c : Color} {m : St} : stepB .ACC c m = false := by cases m <;> rfl

theorem runS_acc_nil {u : List Color} (H : RunS .ACC u .ACC) : u = [] := by
  match u, H with
  | [], _ => rfl
  | _ :: _, ⟨_, e, _⟩ => simp [sACC] at e

theorem runS_L {z : Color} {u : List Color} (H : RunS (.L z) u .ACC) : ∃ b, u = [b] ∧ b ≠ z := by
  match u, H with
  | [], H => cases H
  | b :: u, ⟨m, e, H⟩ =>
    obtain ⟨rfl, hb⟩ := sL e
    obtain rfl := runS_acc_nil H
    exact ⟨b, rfl, hb⟩

/-- from `X h z c`: a run of sixes -/
theorem run_sound {h z : Color} : ∀ {c : Color} {u : List Color}, RunS (.X h z c) u .ACC → SixRun h z c u
  | c, [], H => by cases H
  | c, [_], ⟨m, e, H⟩ => by obtain ⟨rfl, -⟩ := sX e; cases H
  | c, a :: r :: u, ⟨m, e, m2, e2, H⟩ => by
    obtain ⟨rfl, ha⟩ := sX e
    rcases sR e2 with ⟨y, rfl, hr, hy1, hy2, hry⟩ | ⟨rfl, hr, hz, hrz⟩
    · exact .cons ha hr hy1 hy2 hry (run_sound H)
    · obtain ⟨b, rfl, hb⟩ := runS_L H
      exact .fin ha hr hz hrz hb

/-- **Link.** Every word accepted by `FrK.V0` extends into hub and wheel. -/
theorem g0_extFr {w : List Color} (hw : FrK.V0.Acc w) : ExtFr w := by
  match w, acc_runS hw with
  | s0 :: t :: s1 :: u, ⟨m1, e1, m2, e2, m3, e3, H⟩ =>
    obtain ⟨h, fb, z, rfl, a1, a2, a3, a4, a5⟩ := sS e1
    obtain ⟨fa, rfl, b1, b2, b3, b4⟩ := sA e2
    obtain ⟨c, rfl, d1, d2, d3, d4⟩ := sB e3
    exact ⟨h, fb, z, fa, c, s0, t, s1, u, rfl, a1, a2, a3, a4, a5, b1, b2, b3, b4, d1, d2, d3, d4,
      run_sound H⟩
  | [], H => cases H
  | [_], ⟨_, e1, H⟩ =>
    obtain ⟨_, _, _, rfl, -⟩ := sS e1; cases H
  | [_, _], ⟨_, e1, _, e2, H⟩ =>
    obtain ⟨_, _, _, rfl, -⟩ := sS e1; obtain ⟨_, rfl, -⟩ := sA e2; cases H

end FourColor.Sym.FrLink
