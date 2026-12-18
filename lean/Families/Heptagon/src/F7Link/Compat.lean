import FourColorGeometry.Sym.F7Cover.Data
/-!
# F7 link 3: every reducer-compatible ring coloring is (after renaming colors) a word of `Vall`

Reducer C for F7(n), n = k + 5 odd (k = 2j even, j >= 1), ring p_0..p_{k+7} in G0's reading order:
identify p_1, p_3, ..., p_{k+1} (color `b`), identify p_{k+2}, p_{k+4}, p_{k+6} (color `x`), and add the chord
p_{k+7} - (the identified b vertex). A coloring of the reduced map gives the ring a proper coloring with those
identifications and that chord: `Compat w`.
-/
namespace FourColor.Sym.F7Link
open FourColor Color FourColor.Sym

/-- ring words of reduced-map colorings: `a b (y b)^j x t1 x t3 x t5`, j >= 1, proper around the ring, chord t5 - b -/
def Compat (w : List Color) : Prop :=
  ∃ (a b x t1 t3 t5 : Color) (ys : List Color), ys ≠ [] ∧
    w = a :: b :: (ys.flatMap fun y => [y, b]) ++ [x, t1, x, t3, x, t5] ∧
    a ≠ b ∧ (∀ y ∈ ys, y ≠ b) ∧ x ≠ b ∧ t1 ≠ x ∧ t3 ≠ x ∧ t5 ≠ x ∧ t5 ≠ a ∧ t5 ≠ b

theorem compat_map {f : Color → Color} (hf : Function.Injective f) {w : List Color} (h : Compat w) :
    Compat (w.map f) := by
  obtain ⟨a, b, x, t1, t3, t5, ys, hys, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨f a, f b, f x, f t1, f t3, f t5, ys.map f, by simpa using hys, ?_, hf.ne h1, ?_, hf.ne h3, hf.ne h4,
    hf.ne h5, hf.ne h6, hf.ne h7, hf.ne h8⟩
  · simp [List.map_flatMap, List.flatMap_map]
  · intro y hy; obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy; exact hf.ne (h2 y' hy')

/-! ## The structured automaton of canonical compatible words (c2 appears before c3) -/

inductive CSt
  | P0 | P1 | Y1 (s : Bool) | Y (s : Bool) | B (s : Bool) | T1 (x : Color) (s : Bool) | T2 (x : Color) (s : Bool)
  | T3 (x : Color) (s : Bool) | T4 (x : Color) (s : Bool) | T5 (x : Color) (s : Bool) | ACC
  deriving DecidableEq

def okc (s : Bool) (c : Color) : Bool := s || decide (c ≠ c3)
def upd (s : Bool) (c : Color) : Bool := s || decide (c = c2)

def cnext : CSt → Color → List CSt
  | .P0, c => if c = c0 then [.P1] else []
  | .P1, c => if c = c1 then [.Y1 false] else []
  | .Y1 s, c => if c ≠ c1 ∧ okc s c then [.B (upd s c)] else []
  | .Y s, c => if c ≠ c1 ∧ okc s c then [.B (upd s c), .T1 c (upd s c)] else []
  | .B s, c => if c = c1 then [.Y (upd s c)] else []
  | .T1 x s, c => if c ≠ x ∧ okc s c then [.T2 x (upd s c)] else []
  | .T2 x s, c => if c = x then [.T3 x (upd s c)] else []
  | .T3 x s, c => if c ≠ x ∧ okc s c then [.T4 x (upd s c)] else []
  | .T4 x s, c => if c = x then [.T5 x (upd s c)] else []
  | .T5 x s, c => if c ≠ x ∧ c ≠ c0 ∧ c ≠ c1 ∧ okc s c then [.ACC] else []
  | .ACC, _ => []

@[simp] theorem upd_c0 (s : Bool) : upd s c0 = s := by cases s <;> rfl
@[simp] theorem upd_c1 (s : Bool) : upd s c1 = s := by cases s <;> rfl

def RunCS : CSt → List Color → CSt → Prop
  | p, [], q => p = q
  | p, c :: u, q => ∃ m ∈ cnext p c, RunCS m u q

def cols4 : List Color := [c0, c1, c2, c3]

/-- forward simulation of the structured automaton by `Vall` (pairs: structured state, Vall state) -/
def tab : List (CSt × ℕ) := [(.ACC, 87), (.ACC, 88), (.ACC, 98), (.ACC, 99), (.ACC, 100), (.ACC, 101), (.ACC, 108), (.ACC, 126), (.ACC, 127), (.ACC, 128), (.ACC, 135), (.ACC, 136), (.ACC, 137), (.ACC, 141), (.ACC, 151), (.ACC, 152), (.ACC, 156), (.ACC, 157), (.ACC, 158), (.ACC, 159), (.ACC, 163), (.ACC, 164), (.ACC, 165), ((.B false), 3), ((.B true), 4), ((.B true), 8), ((.B true), 12), ((.B true), 29), ((.B true), 39), ((.B true), 71), (.P0, 0), (.P1, 1), ((.T1 c0 false), 7), ((.T1 c0 true), 10), ((.T1 c0 true), 27), ((.T1 c0 true), 37), ((.T1 c0 true), 69), ((.T1 c0 true), 82), ((.T1 c0 true), 115), ((.T1 c2 true), 9), ((.T1 c2 true), 11), ((.T1 c2 true), 28), ((.T1 c2 true), 38), ((.T1 c2 true), 70), ((.T1 c2 true), 83), ((.T1 c2 true), 116), ((.T1 c3 true), 13), ((.T1 c3 true), 30), ((.T1 c3 true), 40), ((.T1 c3 true), 72), ((.T1 c3 true), 84), ((.T1 c3 true), 117), ((.T2 c0 false), 14), ((.T2 c0 true), 15), ((.T2 c0 true), 19), ((.T2 c0 true), 20), ((.T2 c0 true), 45), ((.T2 c0 true), 46), ((.T2 c0 true), 57), ((.T2 c0 true), 93), ((.T2 c0 true), 104), ((.T2 c0 true), 131), ((.T2 c2 true), 17), ((.T2 c2 true), 18), ((.T2 c2 true), 21), ((.T2 c2 true), 22), ((.T2 c2 true), 47), ((.T2 c2 true), 48), ((.T2 c2 true), 58), ((.T2 c2 true), 94), ((.T2 c2 true), 105), ((.T2 c2 true), 132), ((.T2 c3 true), 24), ((.T2 c3 true), 50), ((.T2 c3 true), 60), ((.T2 c3 true), 96), ((.T2 c3 true), 106), ((.T2 c3 true), 133), ((.T3 c0 false), 25), ((.T3 c0 true), 26), ((.T3 c0 true), 33), ((.T3 c0 true), 34), ((.T3 c0 true), 65), ((.T3 c0 true), 66), ((.T3 c0 true), 80), ((.T3 c0 true), 113), ((.T3 c0 true), 122), ((.T3 c0 true), 144), ((.T3 c2 true), 31), ((.T3 c2 true), 32), ((.T3 c2 true), 35), ((.T3 c2 true), 36), ((.T3 c2 true), 67), ((.T3 c2 true), 68), ((.T3 c2 true), 81), ((.T3 c2 true), 114), ((.T3 c2 true), 123), ((.T3 c2 true), 145), ((.T3 c3 true), 41), ((.T3 c3 true), 73), ((.T3 c3 true), 85), ((.T3 c3 true), 118), ((.T3 c3 true), 124), ((.T3 c3 true), 146), ((.T4 c0 false), 42), ((.T4 c0 true), 43), ((.T4 c0 true), 44), ((.T4 c0 true), 53), ((.T4 c0 true), 54), ((.T4 c0 true), 89), ((.T4 c0 true), 90), ((.T4 c0 true), 102), ((.T4 c0 true), 129), ((.T4 c0 true), 138), ((.T4 c0 true), 153), ((.T4 c2 true), 51), ((.T4 c2 true), 52), ((.T4 c2 true), 55), ((.T4 c2 true), 56), ((.T4 c2 true), 91), ((.T4 c2 true), 92), ((.T4 c2 true), 103), ((.T4 c2 true), 130), ((.T4 c2 true), 139), ((.T4 c2 true), 154), ((.T4 c3 true), 61), ((.T4 c3 true), 97), ((.T4 c3 true), 107), ((.T4 c3 true), 134), ((.T4 c3 true), 140), ((.T4 c3 true), 155), ((.T5 c0 false), 62), ((.T5 c0 true), 63), ((.T5 c0 true), 64), ((.T5 c0 true), 76), ((.T5 c0 true), 77), ((.T5 c0 true), 109), ((.T5 c0 true), 110), ((.T5 c0 true), 120), ((.T5 c0 true), 142), ((.T5 c0 true), 148), ((.T5 c0 true), 160), ((.T5 c2 true), 74), ((.T5 c2 true), 75), ((.T5 c2 true), 78), ((.T5 c2 true), 79), ((.T5 c2 true), 111), ((.T5 c2 true), 112), ((.T5 c2 true), 121), ((.T5 c2 true), 143), ((.T5 c2 true), 149), ((.T5 c2 true), 161), ((.T5 c3 true), 86), ((.T5 c3 true), 119), ((.T5 c3 true), 125), ((.T5 c3 true), 147), ((.T5 c3 true), 150), ((.T5 c3 true), 162), ((.Y false), 5), ((.Y true), 6), ((.Y true), 16), ((.Y true), 23), ((.Y true), 49), ((.Y true), 59), ((.Y true), 95), ((.Y1 false), 2)]

def simOK : Bool :=
  tab.contains (.P0, 0) && tab.all fun p =>
    (decide (p.1 = .ACC) → decide (p.2 ∈ F7Cover.Vall.acc)) &&
    cols4.all fun c => (cnext p.1 c).all fun q2 =>
      F7Cover.Vall.E.any fun e => decide (e.1 = p.2) && decide (e.2.1 = c) && tab.contains (q2, e.2.2)

theorem simOK_true : simOK = true := by decide +kernel

theorem cs_vall : ∀ {u : List Color} {q : CSt} {v : ℕ}, (q, v) ∈ tab → RunCS q u .ACC →
    ∃ f ∈ F7Cover.Vall.acc, Run F7Cover.Vall.E v u f := by
  have hs := simOK_true
  simp only [simOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.any_eq_true,
    decide_eq_true_eq] at hs
  obtain ⟨-, hall⟩ := hs
  intro u
  induction u with
  | nil =>
    intro q v hq hr
    have : q = .ACC := hr
    subst this
    exact ⟨v, by simpa using (hall _ hq).1 rfl, rfl⟩
  | cons c u ih =>
    intro q v hq hr
    obtain ⟨m, hm, hr'⟩ := hr
    have hc : c ∈ cols4 := by cases c <;> simp [cols4]
    obtain ⟨e, he, ⟨⟨rfl⟩, rfl⟩, hmem⟩ := (hall _ hq).2 c hc m hm
    obtain ⟨f, hf, hrun⟩ := ih hmem hr'
    exact ⟨f, hf, e.2.2, by simpa using he, hrun⟩

theorem cs_acc {u : List Color} (h : RunCS .P0 u .ACC) : F7Cover.Vall.Acc u := by
  have h0 : (CSt.P0, 0) ∈ tab := by decide
  obtain ⟨f, hf, hr⟩ := cs_vall h0 h
  exact ⟨0, by simp [F7Cover.Vall], f, hf, hr⟩

/-! ## Canonical words: `c3` never before `c2` -/

def Canon : Bool → List Color → Prop
  | _, [] => True
  | s, c :: u => okc s c = true ∧ Canon (upd s c) u

theorem canon_true : ∀ u : List Color, Canon true u
  | [] => trivial
  | _ :: u => ⟨by simp [okc], by simpa [upd] using canon_true u⟩

theorem canon_or : ∀ u : List Color, Canon false u ∨ Canon false (u.map EdgePerm.e132)
  | [] => Or.inl trivial
  | c :: u => by
    rcases canon_or u with h | h <;> cases c
    all_goals first
      | exact Or.inl ⟨by decide, by simpa [upd] using h⟩
      | exact Or.inr ⟨by decide, by simpa [upd, EdgePerm.apply] using h⟩
      | exact Or.inl ⟨by decide, by simpa [upd] using canon_true u⟩
      | exact Or.inr ⟨by decide, by simpa [upd, EdgePerm.apply] using canon_true (u.map EdgePerm.e132)⟩

theorem run_tail {x t1 t3 t5 : Color} {sb : Bool} (hc : Canon sb [x, t1, x, t3, x, t5]) (h3 : x ≠ c1)
    (h4 : t1 ≠ x) (h5 : t3 ≠ x) (h6 : t5 ≠ x) (h7 : t5 ≠ c0) (h8 : t5 ≠ c1) :
    RunCS (.Y sb) [x, t1, x, t3, x, t5] .ACC := by
  obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := hc
  refine ⟨.T1 x (upd sb x), by simp [cnext, h3, k1], .T2 x (upd (upd sb x) t1), by simp [cnext, h4, k2],
    .T3 x (upd (upd (upd sb x) t1) x), by simp [cnext], .T4 x (upd (upd (upd (upd sb x) t1) x) t3),
    by simp [cnext, h5, k4], .T5 x (upd (upd (upd (upd (upd sb x) t1) x) t3) x), by simp [cnext], .ACC,
    by simp [cnext, h6, show t5 ≠ 0 from h7, h8, k6], rfl⟩

theorem run_ys (tl : List Color) (htl : ∀ s, Canon s tl → RunCS (.Y s) tl .ACC) :
    ∀ (ys : List Color) (s : Bool), (∀ y ∈ ys, y ≠ c1) → Canon s ((ys.flatMap fun y => [y, c1]) ++ tl) →
      RunCS (.Y s) ((ys.flatMap fun y => [y, c1]) ++ tl) .ACC
  | [], s, _, hc => htl s (by simpa using hc)
  | y :: ys, s, hy, hc => by
    obtain ⟨k1, k2, hc'⟩ := hc
    have hy0 : y ≠ c1 := hy y (by simp)
    refine ⟨.B (upd s y), by simp [cnext, hy0, k1], .Y (upd (upd s y) c1), by simp [cnext], ?_⟩
    exact run_ys tl htl ys _ (fun z hz => hy z (by simp [hz])) hc'

theorem compat_run {w : List Color} (hw : Compat w) (ha : w.head? = some c0) (hb : w.tail.head? = some c1)
    (hc : Canon false w) : RunCS .P0 w .ACC := by
  obtain ⟨a, b, x, t1, t3, t5, ys, hys, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hw
  simp only [List.head?_cons, Option.some.injEq, List.tail_cons, List.cons_append] at ha hb
  subst ha; subst hb
  obtain ⟨y0, ys', rfl⟩ := List.exists_cons_of_ne_nil hys
  obtain ⟨-, -, k1, -, hc'⟩ := hc
  simp only [upd_c0, upd_c1] at k1 hc'
  have hy0 : y0 ≠ c1 := h2 y0 (by simp)
  refine ⟨.P1, by simp [cnext], .Y1 false, by simp [cnext], .B (upd false y0),
    by simp [cnext, hy0, k1], .Y (upd false y0), by simp [cnext], ?_⟩
  refine run_ys _ (fun s hs => run_tail hs h3 h4 h5 h6 h7 h8) ys' _ (fun z hz => h2 z (by simp [hz])) ?_
  convert hc' using 2
  simp [List.flatMap]

end FourColor.Sym.F7Link
