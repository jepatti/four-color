import FourColorGeometry.Franklin.FrKempe

/-! # Contract words of Franklin's wheel are accepted by `FrK.Vall`

Frame order (ring rotated by 2): `B t (B y)* B x B xl` with the hub class `B` on every even ring. -/

namespace FourColor.Sym.FrLink
open FourColor Color FourColor.Sym

/-! ### Word tools (copies of the H6 / n − 3 fan ones, so this file needs no other family) -/

def stepRF (E : Edges) (S : List ℕ) (c : Color) : List ℕ :=
  E.filterMap fun e => if S.contains e.1 && decide (e.2.1 = c) then some e.2.2 else none

def runRF (E : Edges) : List ℕ → List Color → List ℕ
  | S, [] => S
  | S, c :: w => runRF E (stepRF E S c) w

theorem run_of_runRF {E : Edges} : ∀ (w : List Color) (S : List ℕ) (f : ℕ), f ∈ runRF E S w →
    ∃ s ∈ S, Run E s w f
  | [], S, f, h => ⟨f, h, rfl⟩
  | c :: w, S, f, h => by
    obtain ⟨m, hm, hr⟩ := run_of_runRF w _ f h
    simp only [stepRF, List.mem_filterMap] at hm
    obtain ⟨e, he, hif⟩ := hm
    split_ifs at hif with hc
    · simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
      simp only [Option.some.injEq] at hif
      subst hif
      exact ⟨e.1, hc.1, e.2.2, by rw [← hc.2]; exact he, hr⟩

theorem run_of_memF {E : Edges} {s f : ℕ} {w : List Color} (h : f ∈ runRF E [s] w) : Run E s w f := by
  obtain ⟨s', hs, hr⟩ := run_of_runRF w [s] f h
  simp only [List.mem_singleton] at hs; subst hs; exact hr

theorem chain_flatF {b : Color} {tl : List Color} (htl : Chain b tl) :
    ∀ ys : List Color, (∀ y ∈ ys, y ≠ b) → Chain b ((ys.flatMap fun y => [y, b]) ++ tl)
  | [], _ => by simpa using htl
  | y :: ys, hy => by
    have h0 : y ≠ b := hy y (by simp)
    exact (show b ≠ y ∧ y ≠ b ∧ Chain b _ from ⟨h0.symm, h0, chain_flatF htl ys (fun z hz => hy z (by simp [hz]))⟩)

theorem flat_shiftF (b : Color) (t : List Color) : ∀ ys : List Color,
    (ys.flatMap fun y => [b, y]) ++ (b :: t) = b :: ((ys.flatMap fun y => [y, b]) ++ t)
  | [] => rfl
  | y :: ys => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc]
    rw [flat_shiftF b t ys]

/-- the canonical renaming of a word with two distinct leading colors (to `c0 c1`) -/
theorem normaliseF1 {a b : Color} {l : List Color} (hab : a ≠ b) :
    ∃ (φ : Color → Color) (g : EdgePerm), Function.Injective φ ∧ ((a :: b :: l).map φ).head? = some c0 ∧
      ((a :: b :: l).map φ).tail.head? = some c1 ∧ trace ((a :: b :: l).map φ) = (trace (a :: b :: l)).map g := by
  have hab' : a + b ≠ 0 := by
    intro h; apply hab; have := congrArg (a + ·) h; exact (by simpa [← add_assoc] using this : b = a).symm
  refine ⟨fun c => EdgePerm.rotTo (a + b) (a + c), EdgePerm.rotTo (a + b), ?_, by simp, ?_, ?_⟩
  · intro c d h
    have := EdgePerm.apply_injective _ h
    simpa using congrArg (a + ·) this
  · simp only [List.map_cons, List.tail_cons, List.head?_cons]
    exact congrArg some (EdgePerm.rotTo_apply_self hab')
  · have : (a :: b :: l).map (fun c => EdgePerm.rotTo (a + b) (a + c)) =
        ((a :: b :: l).map (a + ·)).map (EdgePerm.rotTo (a + b)) := by rw [List.map_map]; rfl
    rw [this, trace_map, trace_map_add]

/-- Frame words of contract colorings. -/
def CompatFr (w : List Color) : Prop :=
  ∃ (B t x xl : Color) (ys : List Color), 1 ≤ ys.length ∧
    w = B :: t :: ((ys.flatMap fun y => [B, y]) ++ [B, x, B, xl]) ∧
    t ≠ B ∧ (∀ y ∈ ys, y ≠ B) ∧ x ≠ B ∧ xl ≠ B

theorem loopFr : ∀ zs : List Color, (∀ r ∈ zs, r ≠ c0) → Run FrK.VallE 7 (zs.flatMap fun r => [r, c0]) 7
  | [], _ => rfl
  | r :: zs, h => by
    rw [List.flatMap_cons, run_append]
    refine ⟨7, run_of_memF ?_, loopFr zs (fun x hx => h x (by simp [hx]))⟩
    have := h r (by simp)
    cases r <;> first | exact absurd rfl this | decide

theorem stepFr3 : ∀ a : Color, a ≠ c0 → 5 ∈ runRF FrK.VallE [3] [a, c0] := by decide
theorem stepFr5 : ∀ a : Color, a ≠ c0 → 7 ∈ runRF FrK.VallE [5] [a, c0] := by decide
theorem stepFrL : ∀ a : Color, a ≠ c0 → 9 ∈ runRF FrK.VallE [7] [a] := by decide

theorem compatFr_wordTr {w : List Color} (hw : CompatFr w) (ha : w.head? = some c0)
    (hb : w.tail.head? = some c2) : WordTr FrK.Vall (trace w) := by
  obtain ⟨B, t, x, xl, ys, hl, rfl, b1, hys, b2, b3⟩ := hw
  simp only [List.head?_cons, Option.some.injEq, List.tail_cons] at ha hb
  subst ha hb
  obtain ⟨y1, rest, rfl⟩ : ∃ y1 rest, ys = y1 :: rest := by
    match ys, hl with
    | y1 :: rest, _ => exact ⟨y1, rest, rfl⟩
  have h1 := hys y1 (by simp)
  have hr : ∀ r ∈ rest, r ≠ c0 := fun r hr => hys r (by simp [hr])
  have e : ((y1 :: rest).flatMap fun y => [c0, y]) ++ [c0, x, c0, xl] =
      c0 :: (([y1, c0] ++ ((rest ++ [x]).flatMap fun y => [y, c0])) ++ [xl]) := by
    rw [flat_shiftF c0 [x, c0, xl]]; simp
  obtain ⟨z2, rest', hz⟩ : ∃ z2 rest', rest ++ [x] = z2 :: rest' := by
    cases rest with
    | nil => exact ⟨x, [], rfl⟩
    | cons r rs => exact ⟨r, rs ++ [x], rfl⟩
  have hz2 : z2 ≠ c0 ∧ ∀ r ∈ rest', r ≠ c0 := by
    have hall : ∀ r ∈ rest ++ [x], r ≠ c0 := by
      intro r hr'; rcases List.mem_append.mp hr' with h | h
      · exact hr r h
      · simp at h; subst h; exact b2
    rw [hz] at hall
    exact ⟨hall z2 (by simp), fun r hr' => hall r (by simp [hr'])⟩
  rw [e, hz]
  refine ⟨_, ⟨0, by simp [FrK.Vall], 9, by simp [FrK.Vall], ?_⟩, ?_, ?_, rfl⟩
  · rw [show c0 :: c2 :: c0 :: (([y1, c0] ++ ((z2 :: rest').flatMap fun y => [y, c0])) ++ [xl]) =
        [c0, c2, c0] ++ ([y1, c0] ++ ([z2, c0] ++ (((rest'.flatMap fun y => [y, c0])) ++ [xl]))) by simp,
      run_append]
    refine ⟨3, run_of_memF (by decide), ?_⟩
    rw [run_append]; refine ⟨5, run_of_memF (stepFr3 y1 h1), ?_⟩
    rw [run_append]; refine ⟨7, run_of_memF (stepFr5 z2 hz2.1), ?_⟩
    rw [run_append]
    exact ⟨7, loopFr rest' hz2.2, run_of_memF (stepFrL xl b3)⟩
  · have htl : Chain c0 [xl] := ⟨Ne.symm b3, trivial⟩
    have hc := chain_flatF htl (y1 :: z2 :: rest') (by
      intro r hr'; simp at hr'; rcases hr' with rfl | rfl | hr'
      · exact h1
      · exact hz2.1
      · exact hz2.2 r hr')
    refine ⟨by decide, by decide, ?_⟩
    simpa using hc
  · rw [show c2 :: c0 :: (([y1, c0] ++ ((z2 :: rest').flatMap fun y => [y, c0])) ++ [xl]) =
      (c2 :: c0 :: ([y1, c0] ++ ((z2 :: rest').flatMap fun y => [y, c0]))) ++ [xl] by simp,
      List.getLastD_concat]
    exact b3

theorem compatFr_map {f : Color → Color} (hf : Function.Injective f) {w : List Color} (h : CompatFr w) :
    CompatFr (w.map f) := by
  obtain ⟨B, t, x, xl, ys, hl, rfl, a1, hys, a2, a3⟩ := h
  refine ⟨f B, f t, f x, f xl, ys.map f, by simpa using hl, ?_, hf.ne a1, ?_, hf.ne a2, hf.ne a3⟩
  · simp [List.map_flatMap, List.flatMap_map]
  · intro y hy; obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy; exact hf.ne (hys y' hy')

theorem compatFr_lead {w : List Color} (h : CompatFr w) : ∃ a b l, a ≠ b ∧ w = a :: b :: l := by
  obtain ⟨B, t, x, xl, ys, hl, rfl, a1, -⟩ := h
  exact ⟨B, t, _, Ne.symm a1, rfl⟩

/-- renaming two distinct leading colors to `c0 c2` -/
theorem normaliseFr {a b : Color} {l : List Color} (hab : a ≠ b) :
    ∃ (φ : Color → Color) (g : EdgePerm), Function.Injective φ ∧ ((a :: b :: l).map φ).head? = some c0 ∧
      ((a :: b :: l).map φ).tail.head? = some c2 ∧ trace ((a :: b :: l).map φ) = (trace (a :: b :: l)).map g := by
  obtain ⟨φ, g, hφ, h1, h2, h3⟩ := normaliseF1 (l := l) hab
  refine ⟨fun c => EdgePerm.e213 (φ c), EdgePerm.e213 * g, ?_, ?_, ?_, ?_⟩
  · intro c d h; exact hφ (EdgePerm.apply_injective _ h)
  · have : (a :: b :: l).map (fun c => EdgePerm.e213 (φ c)) = ((a :: b :: l).map φ).map EdgePerm.e213 := by
      rw [List.map_map]; rfl
    rw [this, List.head?_map, h1]; rfl
  · have : (a :: b :: l).map (fun c => EdgePerm.e213 (φ c)) = ((a :: b :: l).map φ).map EdgePerm.e213 := by
      rw [List.map_map]; rfl
    rw [this]
    simp only [List.map_cons, List.tail_cons, List.head?_cons, Option.some.injEq] at h2 ⊢
    rw [h2]; rfl
  · have : (a :: b :: l).map (fun c => EdgePerm.e213 (φ c)) = ((a :: b :: l).map φ).map EdgePerm.e213 := by
      rw [List.map_map]; rfl
    rw [this, trace_map, h3, List.map_map]
    congr 1
    funext c
    simp [EdgePerm.mul_apply]

end FourColor.Sym.FrLink
