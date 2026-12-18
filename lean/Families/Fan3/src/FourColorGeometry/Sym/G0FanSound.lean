import FourColorGeometry.Sym.G0Fan
/-!
# n-3 fan link: the extension automaton `G0Fan.V0` only accepts ring words that extend into the fan

The n-3 fan with hub degree n, k = n - 2 stretch positions.  ROTATED frame order: ring letters are the stretch
positions `3 .. k-1`, then `h_a, h_b, h_c` (the hub's own ring neighbours), then stretch positions `0, 1, 2`.
Inner vertices: hub `h` (next to `h_a, h_b, h_c` and every five) and the fives `f_0 .. f_(k-2)`
(`f_i` next to `h`, `f_(i-1)`, `f_(i+1)` and stretch positions `i`, `i+1`; `f_0` also next to `h_c`,
`f_(k-2)` also next to `h_a`).  `ExtF w`: some coloring of the inner vertices is proper on every inner edge
and on every inner-ring edge, and agrees with `w`.
-/
namespace FourColor.Sym.FanLink
open FourColor Color FourColor.Sym

/-- the chain of fives: from five `f`, ring letters `u` each between the current and the next five -/
inductive FiveRun (h : Color) : Color → List Color → Color → Prop
  | nil (f : Color) : FiveRun h f [] f
  | cons {f f2 f' c : Color} {u : List Color} : c ≠ f → f2 ≠ h → f2 ≠ f → f2 ≠ c →
      FiveRun h f2 u f' → FiveRun h f (c :: u) f'

/-- ring word `w` (rotated frame) extends to a proper coloring of the inner vertices of the n-3 fan:
`u` = stretch positions `3 .. k-2` (fives `f_2 .. f_(k-2) = fk`), `y` = position `k-1`. -/
def ExtF (w : List Color) : Prop :=
  ∃ (h f0 f1 f2 fk y ha hb hc p0 p1 p2 : Color) (u : List Color),
    w = u ++ y :: [ha, hb, hc, p0, p1, p2] ∧ f2 ≠ h ∧ FiveRun h f2 u fk ∧ y ≠ fk ∧
    ha ≠ fk ∧ ha ≠ h ∧ hb ≠ h ∧ hc ≠ h ∧ f0 ≠ h ∧ f0 ≠ hc ∧ p0 ≠ f0 ∧ p1 ≠ f0 ∧
    f1 ≠ h ∧ f1 ≠ f0 ∧ f1 ≠ f2 ∧ f1 ≠ p1 ∧ p2 ≠ f1 ∧ p2 ≠ f2

inductive St
  | S | R (h f2 f : Color) | T0 (h f2 f : Color) | T1 (h f2 : Color) | T2 (h f2 : Color) | T3 (h f2 f0 : Color)
  | T4 (h f2 f0 : Color) | T5 (f2 f1 : Color) | ACC
  deriving DecidableEq

def allC : List Color := [c0, c1, c2, c3]

/-- one transition of the extension automaton -/
def stepB : St → Color → St → Bool
  | .S, c, .R h f2 f3 => decide (f2 ≠ h ∧ f3 ≠ h ∧ f3 ≠ f2 ∧ c ≠ f2 ∧ c ≠ f3)
  | .R h f2 f, c, .R h' f2' g => decide (h' = h ∧ f2' = f2 ∧ c ≠ f ∧ g ≠ h ∧ g ≠ f ∧ c ≠ g)
  | .R h f2 f, c, .T0 h' f2' f' => decide (h' = h ∧ f2' = f2 ∧ f' = f ∧ c ≠ f)
  | .T0 h f2 f, c, .T1 h' f2' => decide (h' = h ∧ f2' = f2 ∧ c ≠ f ∧ c ≠ h)
  | .T1 h f2, c, .T2 h' f2' => decide (h' = h ∧ f2' = f2 ∧ c ≠ h)
  | .T2 h f2, c, .T3 h' f2' f0 => decide (h' = h ∧ f2' = f2 ∧ c ≠ h ∧ f0 ≠ h ∧ f0 ≠ c)
  | .T3 h f2 f0, c, .T4 h' f2' f0' => decide (h' = h ∧ f2' = f2 ∧ f0' = f0 ∧ c ≠ f0)
  | .T4 h f2 f0, c, .T5 f2' f1 => decide (f2' = f2 ∧ c ≠ f0 ∧ f1 ≠ h ∧ f1 ≠ f0 ∧ f1 ≠ f2 ∧ f1 ≠ c)
  | .T5 f2 f1, c, .ACC => decide (c ≠ f1 ∧ c ≠ f2)
  | _, _, _ => false

def RunS : St → List Color → St → Prop
  | p, [], q => p = q
  | p, c :: u, q => ∃ m, stepB p c m = true ∧ RunS m u q

def names : List St := [.S, (.R c0 c1 c2), (.R c0 c1 c3), (.R c0 c2 c1), (.R c0 c2 c3), (.R c0 c3 c1), (.R c0 c3 c2), (.R c1 c2 c3), (.R c1 c3 c2), (.R c2 c1 c3), (.R c2 c3 c1), (.R c3 c1 c2), (.R c3 c2 c1), (.R c1 c0 c2), (.R c1 c0 c3), (.R c1 c2 c0), (.R c1 c3 c0), (.R c2 c0 c3), (.R c2 c3 c0), (.R c3 c0 c2), (.R c3 c2 c0), (.R c2 c0 c1), (.R c2 c1 c0), (.R c3 c0 c1), (.R c3 c1 c0), (.R c0 c1 c1), (.T0 c0 c1 c2), (.T0 c0 c1 c3), (.R c0 c2 c2), (.T0 c0 c2 c1), (.T0 c0 c2 c3), (.R c0 c3 c3), (.T0 c0 c3 c1), (.T0 c0 c3 c2), (.R c1 c2 c2), (.T0 c1 c2 c3), (.R c1 c3 c3), (.T0 c1 c3 c2), (.R c2 c1 c1), (.T0 c2 c1 c3), (.R c2 c3 c3), (.T0 c2 c3 c1), (.R c3 c1 c1), (.T0 c3 c1 c2), (.R c3 c2 c2), (.T0 c3 c2 c1), (.T0 c1 c0 c2), (.R c1 c0 c0), (.T0 c1 c0 c3), (.T0 c1 c2 c0), (.T0 c1 c3 c0), (.T0 c2 c0 c3), (.R c2 c0 c0), (.T0 c2 c3 c0), (.T0 c3 c0 c2), (.R c3 c0 c0), (.T0 c3 c2 c0), (.T0 c2 c0 c1), (.T0 c2 c1 c0), (.T0 c3 c0 c1), (.T0 c3 c1 c0), (.T0 c0 c1 c1), (.T1 c0 c1), (.T0 c0 c2 c2), (.T1 c0 c2), (.T0 c0 c3 c3), (.T1 c0 c3), (.T0 c1 c2 c2), (.T1 c1 c2), (.T0 c1 c3 c3), (.T1 c1 c3), (.T0 c2 c1 c1), (.T1 c2 c1), (.T0 c2 c3 c3), (.T1 c2 c3), (.T0 c3 c1 c1), (.T1 c3 c1), (.T0 c3 c2 c2), (.T1 c3 c2), (.T1 c1 c0), (.T0 c1 c0 c0), (.T1 c2 c0), (.T0 c2 c0 c0), (.T1 c3 c0), (.T0 c3 c0 c0), (.T2 c0 c1), (.T2 c0 c2), (.T2 c0 c3), (.T2 c1 c2), (.T2 c1 c3), (.T2 c2 c1), (.T2 c2 c3), (.T2 c3 c1), (.T2 c3 c2), (.T2 c1 c0), (.T2 c2 c0), (.T2 c3 c0), (.T3 c0 c1 c2), (.T3 c0 c1 c3), (.T3 c0 c1 c1), (.T3 c0 c2 c2), (.T3 c0 c2 c3), (.T3 c0 c2 c1), (.T3 c0 c3 c2), (.T3 c0 c3 c3), (.T3 c0 c3 c1), (.T3 c1 c2 c2), (.T3 c1 c2 c3), (.T3 c1 c2 c0), (.T3 c1 c3 c2), (.T3 c1 c3 c3), (.T3 c1 c3 c0), (.T3 c2 c1 c1), (.T3 c2 c1 c3), (.T3 c2 c1 c0), (.T3 c2 c3 c1), (.T3 c2 c3 c3), (.T3 c2 c3 c0), (.T3 c3 c1 c1), (.T3 c3 c1 c2), (.T3 c3 c1 c0), (.T3 c3 c2 c1), (.T3 c3 c2 c2), (.T3 c3 c2 c0), (.T3 c1 c0 c2), (.T3 c1 c0 c3), (.T3 c1 c0 c0), (.T3 c2 c0 c1), (.T3 c2 c0 c3), (.T3 c2 c0 c0), (.T3 c3 c0 c1), (.T3 c3 c0 c2), (.T3 c3 c0 c0), (.T4 c0 c1 c2), (.T4 c0 c1 c3), (.T4 c0 c1 c1), (.T4 c0 c2 c2), (.T4 c0 c2 c3), (.T4 c0 c2 c1), (.T4 c0 c3 c2), (.T4 c0 c3 c3), (.T4 c0 c3 c1), (.T4 c1 c2 c2), (.T4 c1 c2 c3), (.T4 c1 c2 c0), (.T4 c1 c3 c2), (.T4 c1 c3 c3), (.T4 c1 c3 c0), (.T4 c2 c1 c1), (.T4 c2 c1 c3), (.T4 c2 c1 c0), (.T4 c2 c3 c1), (.T4 c2 c3 c3), (.T4 c2 c3 c0), (.T4 c3 c1 c1), (.T4 c3 c1 c2), (.T4 c3 c1 c0), (.T4 c3 c2 c1), (.T4 c3 c2 c2), (.T4 c3 c2 c0), (.T4 c1 c0 c2), (.T4 c1 c0 c3), (.T4 c1 c0 c0), (.T4 c2 c0 c1), (.T4 c2 c0 c3), (.T4 c2 c0 c0), (.T4 c3 c0 c1), (.T4 c3 c0 c2), (.T4 c3 c0 c0), (.T5 c1 c3), (.T5 c1 c2), (.T5 c2 c1), (.T5 c2 c3), (.T5 c3 c1), (.T5 c3 c2), (.T5 c2 c0), (.T5 c3 c0), (.T5 c1 c0), (.T5 c0 c3), (.T5 c0 c2), (.T5 c0 c1), .ACC]
def nm (i : ℕ) : St := names.getD i .ACC

/-- every edge of the exported automaton is a transition of the named one -/
theorem simB : G0Fan.V0.E.all (fun e => stepB (nm e.1) e.2.1 (nm e.2.2)) = true := by decide +kernel

theorem nm0 : nm 0 = .S := by decide +kernel
theorem nmACC : nm 181 = .ACC := by decide +kernel

theorem sim {a b : ℕ} {u : List Color} (h : Run G0Fan.V0.E a u b) : RunS (nm a) u (nm b) := by
  induction u generalizing a with
  | nil => exact congrArg nm h
  | cons c u ih =>
    obtain ⟨m, hm, hr⟩ := h
    exact ⟨nm m, (List.all_eq_true.1 simB _ hm), ih hr⟩

theorem acc_runS {w : List Color} (h : G0Fan.V0.Acc w) : RunS .S w .ACC := by
  obtain ⟨s, hs, f, hf, hr⟩ := h
  have h0 : s = 0 := by simpa [G0Fan.V0] using hs
  have h1 : f = 181 := by simpa [G0Fan.V0] using hf
  subst h0; subst h1
  rw [← nm0, ← nmACC]
  exact sim hr

theorem sS {c : Color} {m : St} (e : stepB .S c m = true) :
    ∃ h f2 f3, m = .R h f2 f3 ∧ f2 ≠ h ∧ f3 ≠ h ∧ f3 ≠ f2 ∧ c ≠ f2 ∧ c ≠ f3 := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sR {h f2 f c : Color} {m : St} (e : stepB (.R h f2 f) c m = true) :
    (∃ g, m = .R h f2 g ∧ c ≠ f ∧ g ≠ h ∧ g ≠ f ∧ c ≠ g) ∨ (m = .T0 h f2 f ∧ c ≠ f) := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT0 {h f2 f c : Color} {m : St} (e : stepB (.T0 h f2 f) c m = true) :
    m = .T1 h f2 ∧ c ≠ f ∧ c ≠ h := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT1 {h f2 c : Color} {m : St} (e : stepB (.T1 h f2) c m = true) : m = .T2 h f2 ∧ c ≠ h := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT2 {h f2 c : Color} {m : St} (e : stepB (.T2 h f2) c m = true) :
    ∃ f0, m = .T3 h f2 f0 ∧ c ≠ h ∧ f0 ≠ h ∧ f0 ≠ c := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT3 {h f2 f0 c : Color} {m : St} (e : stepB (.T3 h f2 f0) c m = true) : m = .T4 h f2 f0 ∧ c ≠ f0 := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT4 {h f2 f0 c : Color} {m : St} (e : stepB (.T4 h f2 f0) c m = true) :
    ∃ f1, m = .T5 f2 f1 ∧ c ≠ f0 ∧ f1 ≠ h ∧ f1 ≠ f0 ∧ f1 ≠ f2 ∧ f1 ≠ c := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sT5 {f2 f1 c : Color} {m : St} (e : stepB (.T5 f2 f1) c m = true) : m = .ACC ∧ c ≠ f1 ∧ c ≠ f2 := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sACC {c : Color} {m : St} : stepB .ACC c m = false := by cases m <;> rfl

theorem runS_acc_nil {u : List Color} (H : RunS .ACC u .ACC) : u = [] := by
  match u, H with
  | [], _ => rfl
  | _ :: _, ⟨_, e, _⟩ => simp [sACC] at e

/-- the tail: from `T0 h f2 f` exactly six letters (`h_a, h_b, h_c`, positions 0, 1, 2) to acceptance -/
theorem tail_sound {h f2 f : Color} {u : List Color} (H : RunS (.T0 h f2 f) u .ACC) :
    ∃ (ha hb hc p0 p1 p2 f0 f1 : Color), u = [ha, hb, hc, p0, p1, p2] ∧
      ha ≠ f ∧ ha ≠ h ∧ hb ≠ h ∧ hc ≠ h ∧ f0 ≠ h ∧ f0 ≠ hc ∧ p0 ≠ f0 ∧ p1 ≠ f0 ∧
      f1 ≠ h ∧ f1 ≠ f0 ∧ f1 ≠ f2 ∧ f1 ≠ p1 ∧ p2 ≠ f1 ∧ p2 ≠ f2 := by
  match u, H with
  | ha :: hb :: hc :: p0 :: p1 :: p2 :: u6, ⟨m1, e1, m2, e2, m3, e3, m4, e4, m5, e5, m6, e6, H6⟩ =>
    obtain ⟨rfl, a1, a2⟩ := sT0 e1
    obtain ⟨rfl, b1⟩ := sT1 e2
    obtain ⟨f0, rfl, c1, c2, c3⟩ := sT2 e3
    obtain ⟨rfl, d1⟩ := sT3 e4
    obtain ⟨f1, rfl, g1, g2, g3, g4, g5⟩ := sT4 e5
    obtain ⟨rfl, k1, k2⟩ := sT5 e6
    obtain rfl := runS_acc_nil H6
    exact ⟨ha, hb, hc, p0, p1, p2, f0, f1, rfl, a1, a2, b1, c1, c2, c3, d1, g1, g2, g3, g4, g5, k1, k2⟩
  | [], H => cases H
  | [_], ⟨_, e1, H1⟩ => obtain ⟨rfl, -⟩ := sT0 e1; cases H1
  | [_, _], ⟨_, e1, _, e2, H2⟩ => obtain ⟨rfl, -⟩ := sT0 e1; obtain ⟨rfl, -⟩ := sT1 e2; cases H2
  | [_, _, _], ⟨_, e1, _, e2, _, e3, H3⟩ =>
    obtain ⟨rfl, -⟩ := sT0 e1; obtain ⟨rfl, -⟩ := sT1 e2; obtain ⟨_, rfl, -⟩ := sT2 e3; cases H3
  | [_, _, _, _], ⟨_, e1, _, e2, _, e3, _, e4, H4⟩ =>
    obtain ⟨rfl, -⟩ := sT0 e1; obtain ⟨rfl, -⟩ := sT1 e2; obtain ⟨_, rfl, -⟩ := sT2 e3
    obtain ⟨rfl, -⟩ := sT3 e4; cases H4
  | [_, _, _, _, _], ⟨_, e1, _, e2, _, e3, _, e4, _, e5, H5⟩ =>
    obtain ⟨rfl, -⟩ := sT0 e1; obtain ⟨rfl, -⟩ := sT1 e2; obtain ⟨_, rfl, -⟩ := sT2 e3
    obtain ⟨rfl, -⟩ := sT3 e4; obtain ⟨_, rfl, -⟩ := sT4 e5; cases H5

/-- the run of fives: from `R h f2 f` to acceptance -/
theorem run_sound {h f2 : Color} : ∀ {f : Color} {u : List Color}, RunS (.R h f2 f) u .ACC →
    ∃ (u' : List Color) (y fk ha hb hc p0 p1 p2 f0 f1 : Color),
      u = u' ++ y :: [ha, hb, hc, p0, p1, p2] ∧ FiveRun h f u' fk ∧ y ≠ fk ∧
      ha ≠ fk ∧ ha ≠ h ∧ hb ≠ h ∧ hc ≠ h ∧ f0 ≠ h ∧ f0 ≠ hc ∧ p0 ≠ f0 ∧ p1 ≠ f0 ∧
      f1 ≠ h ∧ f1 ≠ f0 ∧ f1 ≠ f2 ∧ f1 ≠ p1 ∧ p2 ≠ f1 ∧ p2 ≠ f2
  | f, [], H => by cases H
  | f, c :: u, ⟨m, e, H⟩ => by
    rcases sR e with ⟨g, rfl, hc', a1, a2, a3⟩ | ⟨rfl, hc'⟩
    · obtain ⟨u', y, fk, ha, hb, hc, p0, p1, p2, f0, f1, rfl, hr, rest⟩ := run_sound H
      exact ⟨c :: u', y, fk, ha, hb, hc, p0, p1, p2, f0, f1, rfl, .cons hc' a1 a2 a3.symm hr, rest⟩
    · obtain ⟨ha, hb, hc, p0, p1, p2, f0, f1, rfl, r⟩ := tail_sound H
      exact ⟨[], c, f, ha, hb, hc, p0, p1, p2, f0, f1, rfl, .nil f, hc', r⟩

/-- **Link.** Every word accepted by `G0Fan.V0` extends into the inner vertices of the n-3 fan. -/
theorem g0_extF {w : List Color} (hw : G0Fan.V0.Acc w) : ExtF w := by
  match w, acc_runS hw with
  | q0 :: w1, ⟨m1, e1, H1⟩ =>
    obtain ⟨h, f2, f3, rfl, a1, a2, a3, a4, a5⟩ := sS e1
    obtain ⟨u, y, fk, ha, hb, hc, p0, p1, p2, f0, f1, rfl, hr, r⟩ := run_sound H1
    exact ⟨h, f0, f1, f2, fk, y, ha, hb, hc, p0, p1, p2, q0 :: u, rfl, a1,
      .cons a4 a2 a3 a5.symm hr, r⟩
  | [], H => cases H

end FourColor.Sym.FanLink

