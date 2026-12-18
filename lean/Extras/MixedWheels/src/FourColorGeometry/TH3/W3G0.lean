import FourColorGeometry.Sym.G0W
/-!
# Wheel `6 5 6 5^(2k)`: the extension automaton `G0W.V0` only accepts ring words that extend into hub and wheel

Frame (the ring's name order, starting at the foot `c_{2k+1}`): `s0 pa s1` then `r … r`, then `c0' pc e`:
`s0 = c_{2k+1}`, `pa` = private of the hexagon `A`, `s1 = c_{2k}`, then the corners `c_{2k-1} … c_1`, then `c_0`,
the private `p_C` of the hexagon `C`, and `c_{2k+2}`.  Hub `h`, pentagon `P` (color `p`, next to `s0` and the last
letter), hexagon `A` (color `a`, next to `s0 pa s1`), pentagons in reading order (each next to two consecutive
corners), hexagon `C` (color `g`, next to `c_0 p_C c_{2k+2}`).
-/
namespace FourColor.Sym.W3
open FourColor Color FourColor.Sym

/-- the pentagon run: current pentagon color `x`, next letter a corner it touches -/
inductive PRun (h p : Color) : Color → List Color → Prop
  | fin {x c g a b : Color} : c ≠ x → g ≠ h → g ≠ x → g ≠ c → g ≠ p → a ≠ g → b ≠ g → b ≠ p →
      PRun h p x [c, a, b]
  | cons {x c y : Color} {u : List Color} : c ≠ x → y ≠ h → y ≠ x → y ≠ c → PRun h p y u →
      PRun h p x (c :: u)

/-- ring word `w` (frame order) extends to a proper coloring of hub and wheel -/
def ExtW (w : List Color) : Prop :=
  ∃ (h p a x pa s1 : Color) (u : List Color), w = c0 :: pa :: s1 :: u ∧
    p ≠ h ∧ p ≠ c0 ∧ a ≠ h ∧ a ≠ p ∧ a ≠ c0 ∧ a ≠ pa ∧ s1 ≠ a ∧ x ≠ h ∧ x ≠ a ∧ x ≠ s1 ∧ PRun h p x u

inductive St
  | S0 | S1 (h p : Color) | S2 (h p a : Color) | S4 (h p x : Color) | S5 (h p g : Color) | S6 (h p g : Color)
  | ACC | Dead
  deriving DecidableEq

/-- one transition, exactly as the generator's step function (`GenW.g0step`) -/
def stepB : St → Color → St → Bool
  | .S0, c, .S1 h p => decide (c = c0 ∧ p ≠ h ∧ p ≠ c)
  | .S1 h p, c, .S2 h' p' a => decide (h' = h ∧ p' = p ∧ a ≠ h ∧ a ≠ p ∧ a ≠ c0 ∧ a ≠ c)
  | .S2 h p a, c, .S4 h' p' x => decide (h' = h ∧ p' = p ∧ c ≠ a ∧ x ≠ h ∧ x ≠ a ∧ x ≠ c)
  | .S4 h p x, c, .S4 h' p' y => decide (h' = h ∧ p' = p ∧ c ≠ x ∧ y ≠ h ∧ y ≠ x ∧ y ≠ c)
  | .S4 h p x, c, .S5 h' p' g => decide (h' = h ∧ p' = p ∧ c ≠ x ∧ g ≠ h ∧ g ≠ x ∧ g ≠ c ∧ g ≠ p)
  | .S5 h p g, c, .S6 h' p' g' => decide (h' = h ∧ p' = p ∧ g' = g ∧ c ≠ g)
  | .S6 _ p g, c, .ACC => decide (c ≠ g ∧ c ≠ p)
  | _, _, _ => false

def colN (n : ℕ) : Color := if n = 0 then c0 else if n = 1 then c1 else if n = 2 then c2 else c3

/-- decode a generator state name -/
def dec : List ℕ → St
  | [0] => .S0
  | [1, h, p] => .S1 (colN h) (colN p)
  | [2, h, p, a] => .S2 (colN h) (colN p) (colN a)
  | [4, h, p, x] => .S4 (colN h) (colN p) (colN x)
  | [5, h, p, g] => .S5 (colN h) (colN p) (colN g)
  | [6, h, p, g] => .S6 (colN h) (colN p) (colN g)
  | [8] => .ACC
  | _ => .Dead

def nm (i : ℕ) : St := dec (G0W.names.getD i [])

theorem simB : G0W.V0.E.all (fun e => stepB (nm e.1) e.2.1 (nm e.2.2)) = true := by decide +kernel
theorem nm0 : nm 0 = .S0 := by decide +kernel
theorem nmACC : nm 85 = .ACC := by decide +kernel
theorem v0st : G0W.V0.st = [0] := by decide +kernel
theorem v0acc : G0W.V0.acc = [85] := by decide +kernel

def RunS : St → List Color → St → Prop
  | a, [], b => a = b
  | a, c :: u, b => ∃ m, stepB a c m = true ∧ RunS m u b

theorem sim {a b : ℕ} {u : List Color} (h : Run G0W.V0.E a u b) : RunS (nm a) u (nm b) := by
  induction u generalizing a with
  | nil => exact congrArg nm h
  | cons c u ih =>
    obtain ⟨m, hm, hr⟩ := h
    exact ⟨nm m, (List.all_eq_true.1 simB _ hm), ih hr⟩

theorem acc_runS {w : List Color} (h : G0W.V0.Acc w) : RunS .S0 w .ACC := by
  obtain ⟨s, hs, f, hf, hr⟩ := h
  rw [v0st] at hs; rw [v0acc] at hf
  have h0 : s = 0 := by simpa using hs
  have h1 : f = 85 := by simpa using hf
  subst h0; subst h1
  rw [← nm0, ← nmACC]
  exact sim hr

theorem sS0 {c : Color} {m : St} (e : stepB .S0 c m = true) :
    ∃ h p, m = .S1 h p ∧ c = c0 ∧ p ≠ h ∧ p ≠ c := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sS1 {h p c : Color} {m : St} (e : stepB (.S1 h p) c m = true) :
    ∃ a, m = .S2 h p a ∧ a ≠ h ∧ a ≠ p ∧ a ≠ c0 ∧ a ≠ c := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sS2 {h p a c : Color} {m : St} (e : stepB (.S2 h p a) c m = true) :
    ∃ x, m = .S4 h p x ∧ c ≠ a ∧ x ≠ h ∧ x ≠ a ∧ x ≠ c := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sS4 {h p x c : Color} {m : St} (e : stepB (.S4 h p x) c m = true) :
    (∃ y, m = .S4 h p y ∧ c ≠ x ∧ y ≠ h ∧ y ≠ x ∧ y ≠ c) ∨
    (∃ g, m = .S5 h p g ∧ c ≠ x ∧ g ≠ h ∧ g ≠ x ∧ g ≠ c ∧ g ≠ p) := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sS5 {h p g c : Color} {m : St} (e : stepB (.S5 h p g) c m = true) : m = .S6 h p g ∧ c ≠ g := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sS6 {h p g c : Color} {m : St} (e : stepB (.S6 h p g) c m = true) : m = .ACC ∧ c ≠ g ∧ c ≠ p := by
  cases m <;> simp [stepB] at e ⊢; all_goals grind
theorem sACC {c : Color} {m : St} : stepB .ACC c m = false := by cases m <;> rfl

theorem runS_acc_nil {u : List Color} (H : RunS .ACC u .ACC) : u = [] := by
  match u, H with
  | [], _ => rfl
  | _ :: _, ⟨_, e, _⟩ => simp [sACC] at e

theorem run_sound {h p : Color} : ∀ {x : Color} {u : List Color}, RunS (.S4 h p x) u .ACC → PRun h p x u
  | x, [], H => by cases H
  | x, c :: u, ⟨m, e, H⟩ => by
    rcases sS4 e with ⟨y, rfl, h1, h2, h3, h4⟩ | ⟨g, rfl, h1, h2, h3, h4, h5⟩
    · exact .cons h1 h2 h3 h4 (run_sound H)
    · match u, H with
      | [], H => cases H
      | [a], ⟨m2, e2, H2⟩ => obtain ⟨rfl, -⟩ := sS5 e2; cases H2
      | [a, b], ⟨m2, e2, m3, e3, H3⟩ =>
        obtain ⟨rfl, ha⟩ := sS5 e2
        obtain ⟨rfl, hb1, hb2⟩ := sS6 e3
        exact .fin h1 h2 h3 h4 h5 ha hb1 hb2
      | a :: b :: d :: u, ⟨m2, e2, m3, e3, m4, e4, H4⟩ =>
        obtain ⟨rfl, -⟩ := sS5 e2
        obtain ⟨rfl, -⟩ := sS6 e3
        simp [sACC] at e4

/-- **Link.** Every word accepted by `G0W.V0` extends into hub and wheel. -/
theorem g0_extW {w : List Color} (hw : G0W.V0.Acc w) : ExtW w := by
  match w, acc_runS hw with
  | s0 :: pa :: s1 :: u, ⟨m1, e1, m2, e2, m3, e3, H⟩ =>
    obtain ⟨h, p, rfl, rfl, a1, a2⟩ := sS0 e1
    obtain ⟨a, rfl, b1, b2, b3, b4⟩ := sS1 e2
    obtain ⟨x, rfl, d1, d2, d3, d4⟩ := sS2 e3
    exact ⟨h, p, a, x, pa, s1, u, rfl, a1, a2, b1, b2, b3, b4, d1, d2, d3, d4, run_sound H⟩
  | [], H => cases H
  | [_], ⟨_, e1, H⟩ =>
    obtain ⟨_, _, rfl, -⟩ := sS0 e1; cases H
  | [_, _], ⟨_, e1, _, e2, H⟩ =>
    obtain ⟨_, _, rfl, -⟩ := sS0 e1; obtain ⟨_, rfl, -⟩ := sS1 e2; cases H

end FourColor.Sym.W3

#print axioms FourColor.Sym.W3.g0_extW
