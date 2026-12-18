import FourColorGeometry.Sym.G0F7
/-!
# F7 link 2: the extension automaton G0 only accepts ring words that extend into F7(n)

The configuration F7(n), n = k + 5 with k >= 1 run fives. Inner vertices: hub h (degree n), run fives f_1..f_k,
the five g next to the heptagon, the heptagon s, and two more fives v1, v4. Ring p_0..p_{k+7} (n + 3 vertices),
read in the order G0 reads it. Edges (besides the ring cycle):
  h - f_i (all i), h - g, h - s, f_i - f_{i+1}, f_k - g, g - v1, g - s, v1 - s, v1 - v4, s - v4;
  p_0 - h, p_0 - f_1, p_1 - f_1, p_{i+1} - f_i and p_{i+1} - f_{i+1} (1 <= i < k), p_{k+1} - f_k, g, v1;
  t_0 = p_{k+2} - v1, v4;  t_1 - v4;  t_2 - s, v4;  t_3 - s;  t_4 - h, s;  t_5 = p_{k+7} - h.
(At n = 8 this is RSST configuration 405, checked edge by edge against its 43 edges.)
`Ext w` says: some coloring of the inner vertices is proper on every inner edge and agrees with ring word `w`.
-/
namespace FourColor.Sym.F7Link
open FourColor Color FourColor.Sym

/-- the chain of run fives: from current five `f`, ring letters `u` (each next to the current five and the next
one), ending with five `f'`; every five is next to the hub `h` and to the previous five -/
inductive FiveRun (h : Color) : Color → List Color → Color → Prop
  | nil (f : Color) : FiveRun h f [] f
  | cons {f f2 f' c : Color} {u : List Color} : c ≠ f → f2 ≠ h → f2 ≠ f → f2 ≠ c →
      FiveRun h f2 u f' → FiveRun h f (c :: u) f'

/-- ring word `w` extends to a proper coloring of the inner vertices of F7(k + 5), k = |u| + 1 -/
def Ext (w : List Color) : Prop :=
  ∃ (p0 p1 q t0 t1 t2 t3 t4 t5 h f1 fk g v1 s v4 : Color) (u : List Color),
    w = p0 :: p1 :: u ++ q :: [t0, t1, t2, t3, t4, t5] ∧
    h ≠ p0 ∧ f1 ≠ p0 ∧ f1 ≠ h ∧ p1 ≠ f1 ∧ FiveRun h f1 u fk ∧
    q ≠ fk ∧ g ≠ h ∧ g ≠ fk ∧ g ≠ q ∧ v1 ≠ g ∧ v1 ≠ q ∧ s ≠ h ∧ s ≠ g ∧ s ≠ v1 ∧
    t0 ≠ v1 ∧ v4 ≠ v1 ∧ v4 ≠ s ∧ v4 ≠ t0 ∧ t1 ≠ v4 ∧ t2 ≠ s ∧ t2 ≠ v4 ∧ t3 ≠ s ∧ t4 ≠ h ∧ t4 ≠ s ∧ t5 ≠ h

/-- the states of G0 -/
inductive St
  | S | A1 (h f : Color) | A2 (h f : Color) | R (h f : Color) | T1 (h v1 s : Color) | T2 (h s v4 : Color)
  | T3 (h s v4 : Color) | T4 (h s : Color) | T5 (h s : Color) | T6 (h : Color) | ACC
  deriving DecidableEq

def allC : List Color := [c0, c1, c2, c3]

/-- one transition of G0 -/
def stepB : St → Color → St → Bool
  | .S, c, .A1 h f => decide (h ≠ c ∧ f ≠ c ∧ f ≠ h)
  | .A1 h f, c, .A2 h' f' => decide (h' = h ∧ f' = f ∧ c ≠ f)
  | .A2 h f, c, .R h' f2 => decide (c ≠ f ∧ h' = h ∧ f2 ≠ h ∧ f2 ≠ f ∧ f2 ≠ c)
  | .R h f, c, .R h' f2 => decide (c ≠ f ∧ h' = h ∧ f2 ≠ h ∧ f2 ≠ f ∧ f2 ≠ c)
  | .A2 h f, c, .T1 h' v1 s => decide (c ≠ f ∧ h' = h) &&
      allC.any fun g => decide (g ≠ h ∧ g ≠ f ∧ g ≠ c ∧ v1 ≠ g ∧ v1 ≠ c ∧ s ≠ h ∧ s ≠ g ∧ s ≠ v1)
  | .R h f, c, .T1 h' v1 s => decide (c ≠ f ∧ h' = h) &&
      allC.any fun g => decide (g ≠ h ∧ g ≠ f ∧ g ≠ c ∧ v1 ≠ g ∧ v1 ≠ c ∧ s ≠ h ∧ s ≠ g ∧ s ≠ v1)
  | .T1 h v1 s, c, .T2 h' s' v4 => decide (h' = h ∧ s' = s ∧ c ≠ v1 ∧ v4 ≠ v1 ∧ v4 ≠ s ∧ v4 ≠ c)
  | .T2 h s v4, c, .T3 h' s' v4' => decide (h' = h ∧ s' = s ∧ v4' = v4 ∧ c ≠ v4)
  | .T3 h s v4, c, .T4 h' s' => decide (h' = h ∧ s' = s ∧ c ≠ s ∧ c ≠ v4)
  | .T4 h s, c, .T5 h' s' => decide (h' = h ∧ s' = s ∧ c ≠ s)
  | .T5 h s, c, .T6 h' => decide (h' = h ∧ c ≠ h ∧ c ≠ s)
  | .T6 h, c, .ACC => decide (c ≠ h)
  | _, _, _ => false

def RunS : St → List Color → St → Prop
  | p, [], q => p = q
  | p, c :: u, q => ∃ m, stepB p c m = true ∧ RunS m u q

def names : List St := [.S, (.A1 c1 c2), (.A1 c1 c3), (.A1 c2 c1), (.A1 c2 c3), (.A1 c3 c1), (.A1 c3 c2), (.A1 c0 c2), (.A1 c0 c3), (.A1 c2 c0), (.A1 c3 c0), (.A1 c0 c1), (.A1 c1 c0), (.A2 c1 c2), (.A2 c1 c3), (.A2 c2 c1), (.A2 c2 c3), (.A2 c3 c1), (.A2 c3 c2), (.A2 c0 c2), (.A2 c0 c3), (.A2 c2 c0), (.A2 c3 c0), (.A2 c0 c1), (.A2 c1 c0), (.R c1 c3), (.T1 c1 c1 c0), (.T1 c1 c1 c2), (.T1 c1 c2 c0), (.R c1 c0), (.T1 c1 c2 c3), (.T1 c1 c3 c2), (.T1 c1 c0 c2), (.T1 c1 c1 c3), (.R c1 c2), (.T1 c1 c3 c0), (.T1 c1 c0 c3), (.R c2 c3), (.T1 c2 c1 c0), (.T1 c2 c2 c0), (.T1 c2 c2 c1), (.R c2 c0), (.T1 c2 c1 c3), (.T1 c2 c3 c1), (.T1 c2 c0 c1), (.T1 c2 c2 c3), (.R c2 c1), (.T1 c2 c3 c0), (.T1 c2 c0 c3), (.R c3 c2), (.T1 c3 c1 c0), (.T1 c3 c3 c0), (.T1 c3 c3 c1), (.R c3 c0), (.T1 c3 c1 c2), (.T1 c3 c3 c2), (.T1 c3 c2 c1), (.T1 c3 c0 c1), (.R c3 c1), (.T1 c3 c2 c0), (.T1 c3 c0 c2), (.R c0 c1), (.R c0 c3), (.T1 c0 c2 c3), (.T1 c0 c3 c2), (.T1 c0 c1 c2), (.T1 c0 c2 c1), (.T1 c0 c0 c1), (.T1 c0 c0 c2), (.T1 c0 c0 c3), (.R c0 c2), (.T1 c0 c1 c3), (.T1 c0 c3 c1), (.T2 c1 c0 c2), (.T2 c1 c0 c3), (.T2 c1 c2 c3), (.T2 c1 c2 c0), (.T2 c1 c0 c1), (.T2 c1 c3 c1), (.T2 c1 c3 c0), (.T2 c1 c2 c1), (.T2 c1 c3 c2), (.T2 c2 c0 c2), (.T2 c2 c0 c3), (.T2 c2 c0 c1), (.T2 c2 c1 c3), (.T2 c2 c1 c0), (.T2 c2 c3 c2), (.T2 c2 c3 c0), (.T2 c2 c1 c2), (.T2 c2 c3 c1), (.T2 c3 c0 c2), (.T2 c3 c0 c3), (.T2 c3 c0 c1), (.T2 c3 c1 c2), (.T2 c3 c1 c0), (.T2 c3 c2 c3), (.T2 c3 c2 c0), (.T2 c3 c2 c1), (.T2 c3 c1 c3), (.T2 c0 c3 c1), (.T2 c0 c3 c0), (.T2 c0 c2 c1), (.T2 c0 c2 c0), (.T2 c0 c2 c3), (.T2 c0 c1 c3), (.T2 c0 c1 c0), (.T2 c0 c1 c2), (.T2 c0 c3 c2), (.T3 c1 c0 c2), (.T3 c1 c0 c3), (.T3 c1 c2 c3), (.T3 c1 c2 c0), (.T3 c1 c0 c1), (.T3 c1 c3 c1), (.T3 c1 c3 c0), (.T3 c1 c2 c1), (.T3 c1 c3 c2), (.T3 c2 c0 c2), (.T3 c2 c0 c3), (.T3 c2 c0 c1), (.T3 c2 c1 c3), (.T3 c2 c1 c0), (.T3 c2 c3 c2), (.T3 c2 c3 c0), (.T3 c2 c1 c2), (.T3 c2 c3 c1), (.T3 c3 c0 c2), (.T3 c3 c0 c3), (.T3 c3 c0 c1), (.T3 c3 c1 c2), (.T3 c3 c1 c0), (.T3 c3 c2 c3), (.T3 c3 c2 c0), (.T3 c3 c2 c1), (.T3 c3 c1 c3), (.T3 c0 c3 c1), (.T3 c0 c3 c0), (.T3 c0 c2 c1), (.T3 c0 c2 c0), (.T3 c0 c2 c3), (.T3 c0 c1 c3), (.T3 c0 c1 c0), (.T3 c0 c1 c2), (.T3 c0 c3 c2), (.T4 c1 c0), (.T4 c1 c2), (.T4 c1 c3), (.T4 c2 c0), (.T4 c2 c1), (.T4 c2 c3), (.T4 c3 c0), (.T4 c3 c1), (.T4 c3 c2), (.T4 c0 c3), (.T4 c0 c2), (.T4 c0 c1), (.T5 c1 c0), (.T5 c1 c2), (.T5 c1 c3), (.T5 c2 c0), (.T5 c2 c1), (.T5 c2 c3), (.T5 c3 c0), (.T5 c3 c1), (.T5 c3 c2), (.T5 c0 c3), (.T5 c0 c2), (.T5 c0 c1), (.T6 c1), (.T6 c2), (.T6 c3), (.T6 c0), .ACC]
def nm (i : ℕ) : St := names.getD i .ACC

/-- every edge of the exported G0 is a transition of the named automaton -/
theorem simB : G0F7.V0.E.all (fun e => stepB (nm e.1) e.2.1 (nm e.2.2)) = true := by decide +kernel

theorem sim {a b : ℕ} {u : List Color} (h : Run G0F7.V0.E a u b) : RunS (nm a) u (nm b) := by
  induction u generalizing a with
  | nil => exact congrArg nm h
  | cons c u ih =>
    obtain ⟨m, hm, hr⟩ := h
    exact ⟨nm m, (List.all_eq_true.1 simB _ hm), ih hr⟩

theorem acc_runS {w : List Color} (h : G0F7.V0.Acc w) : RunS .S w .ACC := by
  obtain ⟨s, hs, f, hf, hr⟩ := h
  have h0 : s = 0 := by simpa [G0F7.V0] using hs
  have h1 : f = 173 := by simpa [G0F7.V0] using hf
  subst h0; subst h1
  exact sim hr

theorem sS {c : Color} {m : St} (e : stepB .S c m = true) : ∃ h f, m = .A1 h f ∧ h ≠ c ∧ f ≠ c ∧ f ≠ h := by
  cases m <;> simp [stepB] at e ⊢ <;> grind
theorem sA1 {h f c : Color} {m : St} (e : stepB (.A1 h f) c m = true) : m = .A2 h f ∧ c ≠ f := by
  cases m <;> simp [stepB] at e ⊢ <;> grind
theorem sR {h f c : Color} {p m : St} (hp : p = .A2 h f ∨ p = .R h f) (e : stepB p c m = true) :
    (∃ f2, m = .R h f2 ∧ c ≠ f ∧ f2 ≠ h ∧ f2 ≠ f ∧ f2 ≠ c) ∨
    (∃ v1 s g, m = .T1 h v1 s ∧ c ≠ f ∧ g ≠ h ∧ g ≠ f ∧ g ≠ c ∧ v1 ≠ g ∧ v1 ≠ c ∧ s ≠ h ∧ s ≠ g ∧ s ≠ v1) := by
  rcases hp with rfl | rfl <;> cases m <;> simp [stepB] at e
  all_goals first
    | (obtain ⟨hc, rfl, a1, a2, a3⟩ := e; exact Or.inl ⟨_, rfl, hc, a1, a2, a3⟩)
    | (obtain ⟨⟨hc, rfl⟩, g, -, g1, g2, g3, g4, g5, g6, g7, g8⟩ := e
       exact Or.inr ⟨_, _, g, rfl, hc, g1, g2, g3, g4, g5, g6, g7, g8⟩)
theorem sT1 {h v1 s c : Color} {m : St} (e : stepB (.T1 h v1 s) c m = true) :
    ∃ v4, m = .T2 h s v4 ∧ c ≠ v1 ∧ v4 ≠ v1 ∧ v4 ≠ s ∧ v4 ≠ c := by
  cases m <;> simp [stepB] at e ⊢ <;> grind
theorem sT2 {h s v4 c : Color} {m : St} (e : stepB (.T2 h s v4) c m = true) : m = .T3 h s v4 ∧ c ≠ v4 := by
  cases m <;> simp [stepB] at e ⊢ <;> grind
theorem sT3 {h s v4 c : Color} {m : St} (e : stepB (.T3 h s v4) c m = true) : m = .T4 h s ∧ c ≠ s ∧ c ≠ v4 := by
  cases m <;> simp [stepB] at e ⊢ <;> grind
theorem sT4 {h s c : Color} {m : St} (e : stepB (.T4 h s) c m = true) : m = .T5 h s ∧ c ≠ s := by
  cases m <;> simp [stepB] at e ⊢ <;> grind
theorem sT5 {h s c : Color} {m : St} (e : stepB (.T5 h s) c m = true) : m = .T6 h ∧ c ≠ h ∧ c ≠ s := by
  cases m <;> simp [stepB] at e ⊢ <;> grind
theorem sT6 {h c : Color} {m : St} (e : stepB (.T6 h) c m = true) : m = .ACC ∧ c ≠ h := by
  cases m <;> simp [stepB] at e ⊢ <;> grind
theorem sACC {c : Color} {m : St} : stepB .ACC c m = false := by cases m <;> rfl

theorem runS_acc_nil {u : List Color} (H : RunS .ACC u .ACC) : u = [] := by
  match u, H with
  | [], _ => rfl
  | _ :: _, ⟨_, e, _⟩ => simp [sACC] at e

/-- the tail: from `T1 h v1 s` exactly six letters to acceptance, with the tail's edges proper -/
theorem tail_sound {h v1 s : Color} {u : List Color} (H : RunS (.T1 h v1 s) u .ACC) :
    ∃ t0 t1 t2 t3 t4 t5 v4, u = [t0, t1, t2, t3, t4, t5] ∧
      t0 ≠ v1 ∧ v4 ≠ v1 ∧ v4 ≠ s ∧ v4 ≠ t0 ∧ t1 ≠ v4 ∧ t2 ≠ s ∧ t2 ≠ v4 ∧ t3 ≠ s ∧ t4 ≠ h ∧ t4 ≠ s ∧ t5 ≠ h := by
  match u, H with
  | t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: u6, ⟨m1, e1, m2, e2, m3, e3, m4, e4, m5, e5, m6, e6, H6⟩ =>
    obtain ⟨v4, rfl, a1, a2, a3, a4⟩ := sT1 e1
    obtain ⟨rfl, b1⟩ := sT2 e2
    obtain ⟨rfl, c1, c2⟩ := sT3 e3
    obtain ⟨rfl, d1⟩ := sT4 e4
    obtain ⟨rfl, f1, f2⟩ := sT5 e5
    obtain ⟨rfl, g1⟩ := sT6 e6
    obtain rfl := runS_acc_nil H6
    exact ⟨t0, t1, t2, t3, t4, t5, v4, rfl, a1, a2, a3, a4, b1, c1, c2, d1, f1, f2, g1⟩
  | [], H => cases H
  | [_], ⟨m1, e1, H1⟩ =>
    obtain ⟨v4, rfl, -⟩ := sT1 e1; cases H1
  | [_, _], ⟨m1, e1, m2, e2, H2⟩ =>
    obtain ⟨v4, rfl, -⟩ := sT1 e1; obtain ⟨rfl, -⟩ := sT2 e2; cases H2
  | [_, _, _], ⟨m1, e1, m2, e2, m3, e3, H3⟩ =>
    obtain ⟨v4, rfl, -⟩ := sT1 e1; obtain ⟨rfl, -⟩ := sT2 e2; obtain ⟨rfl, -⟩ := sT3 e3; cases H3
  | [_, _, _, _], ⟨m1, e1, m2, e2, m3, e3, m4, e4, H4⟩ =>
    obtain ⟨v4, rfl, -⟩ := sT1 e1; obtain ⟨rfl, -⟩ := sT2 e2; obtain ⟨rfl, -⟩ := sT3 e3
    obtain ⟨rfl, -⟩ := sT4 e4; cases H4
  | [_, _, _, _, _], ⟨m1, e1, m2, e2, m3, e3, m4, e4, m5, e5, H5⟩ =>
    obtain ⟨v4, rfl, -⟩ := sT1 e1; obtain ⟨rfl, -⟩ := sT2 e2; obtain ⟨rfl, -⟩ := sT3 e3
    obtain ⟨rfl, -⟩ := sT4 e4; obtain ⟨rfl, -⟩ := sT5 e5; cases H5

/-- the run of fives: from `A2 h f` or `R h f` (same transitions) to acceptance -/
theorem run_sound {h : Color} : ∀ {f : Color} {u : List Color} {p : St}, (p = .A2 h f ∨ p = .R h f) →
    RunS p u .ACC →
    ∃ (u' : List Color) (q t0 t1 t2 t3 t4 t5 fk g v1 s v4 : Color), u = u' ++ q :: [t0, t1, t2, t3, t4, t5] ∧
      FiveRun h f u' fk ∧ q ≠ fk ∧ g ≠ h ∧ g ≠ fk ∧ g ≠ q ∧ v1 ≠ g ∧ v1 ≠ q ∧ s ≠ h ∧ s ≠ g ∧ s ≠ v1 ∧
      t0 ≠ v1 ∧ v4 ≠ v1 ∧ v4 ≠ s ∧ v4 ≠ t0 ∧ t1 ≠ v4 ∧ t2 ≠ s ∧ t2 ≠ v4 ∧ t3 ≠ s ∧ t4 ≠ h ∧ t4 ≠ s ∧ t5 ≠ h
  | f, [], p, hp, H => by
    rcases hp with rfl | rfl <;> cases H
  | f, c :: u, p, hp, ⟨m, e, H⟩ => by
    rcases sR hp e with ⟨f2, rfl, hc, a1, a2, a3⟩ | ⟨v1, s, g, rfl, hc, g1, g2, g3, g4, g5, g6, g7, g8⟩
    · obtain ⟨u', q, t0, t1, t2, t3, t4, t5, fk, g, v1, s, v4, rfl, hr, rest⟩ := run_sound (Or.inr rfl) H
      exact ⟨c :: u', q, t0, t1, t2, t3, t4, t5, fk, g, v1, s, v4, rfl, .cons hc a1 a2 a3 hr, rest⟩
    · obtain ⟨t0, t1, t2, t3, t4, t5, v4, rfl, r⟩ := tail_sound H
      exact ⟨[], c, t0, t1, t2, t3, t4, t5, f, g, v1, s, v4, rfl, .nil f, hc, g1, g2, g3, g4, g5, g6, g7, g8, r⟩

/-- **Link 2.** Every word accepted by G0 extends into the inner vertices of F7(n), n = |w| - 3. -/
theorem g0_ext {w : List Color} (hw : G0F7.V0.Acc w) : Ext w := by
  match w, acc_runS hw with
  | p0 :: p1 :: w2, ⟨m1, e1, m2, e2, H2⟩ =>
    obtain ⟨h, f1, rfl, a1, a2, a3⟩ := sS e1
    obtain ⟨rfl, b1⟩ := sA1 e2
    obtain ⟨u, q, t0, t1, t2, t3, t4, t5, fk, g, v1, s, v4, rfl, hr, r⟩ := run_sound (Or.inl rfl) H2
    exact ⟨p0, p1, q, t0, t1, t2, t3, t4, t5, h, f1, fk, g, v1, s, v4, u, rfl, a1, a2, a3, b1, hr, r⟩
  | [], H => cases H
  | [_], ⟨m1, e1, H1⟩ => obtain ⟨h, f1, rfl, -⟩ := sS e1; cases H1

end FourColor.Sym.F7Link

