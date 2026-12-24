module

public import Fam.Chains

@[expose] public section

/-!
# Words of brackets for the color sums round a ring

A trace is the list of color sums of the edges round a ring. For the color sum `c1`, Kempe chains pair the edges of sum `c2` and
`c3` like brackets. A `Word` spells the pairing out, one symbol for each edge, and `fits` reads a trace and a word together, with
the open brackets on a stack. `Closed` and `Leads` are the two notions behind D-reducibility.
-/

namespace Traces

export Fam (Color Ren)
export Fam.Color (c0 c1 c2 c3)

section Sums

/-! ### Sums of colors, for `simp` -/

@[simp] theorem sum12 : (c1 + c2 : Color) = c3 := rfl
@[simp] theorem sum13 : (c1 + c3 : Color) = c2 := rfl
@[simp] theorem sum21 : (c2 + c1 : Color) = c3 := rfl
@[simp] theorem sum23 : (c2 + c3 : Color) = c1 := rfl
@[simp] theorem sum31 : (c3 + c1 : Color) = c2 := rfl
@[simp] theorem sum32 : (c3 + c2 : Color) = c1 := rfl

end Sums

/-- the symbols of a word -/
inductive Sym
  /-- an edge of sum `c2` or `c3` that opens a pair -/
  | opn
  /-- an edge of sum `c1` -/
  | skip
  /-- the end of a pair of equal sums -/
  | same
  /-- the end of a pair of different sums -/
  | diff
  deriving DecidableEq, Repr, Inhabited

abbrev Word := List Sym

/-- one edge and one symbol. An entry of the stack says whether the bracket was opened by `c3`. -/
def step : Color → Sym → List Bool → Option (List Bool)
  | .c1, .skip, S => some S
  | .c2, .opn, S => some (false :: S)
  | .c3, .opn, S => some (true :: S)
  | .c2, .same, false :: S => some S
  | .c3, .same, true :: S => some S
  | .c2, .diff, true :: S => some S
  | .c3, .diff, false :: S => some S
  | _, _, _ => none

/-- the trace fits the word when the brackets in `S` are already open -/
def fits : List Bool → List Color → Word → Bool
  | S, [], [] => S.isEmpty
  | S, e :: t, s :: w => (step e s S).elim false fun S' => fits S' t w
  | _, _, _ => false

@[simp] theorem fits_nil_nil (S : List Bool) : fits S [] [] = S.isEmpty := rfl
@[simp] theorem fits_cons (S : List Bool) (e : Color) (t : List Color) (s : Sym) (w : Word) :
    fits S (e :: t) (s :: w) = (step e s S).elim false fun S' => fits S' t w := rfl
@[simp] theorem fits_cons_nil (S : List Bool) (e : Color) (t : List Color) : fits S (e :: t) [] = false := rfl
@[simp] theorem fits_nil_cons (S : List Bool) (s : Sym) (w : Word) : fits S [] (s :: w) = false := rfl

/-- a set of traces that is closed under renaming, and in which every trace fits a word all of whose traces are in the set -/
def Closed (P : List Color → Prop) : Prop :=
  ∀ t, P t → (∀ g : Ren, P (t.map g)) ∧ ∃ w, fits [] t w ∧ ∀ t', fits [] t' w → P t'

/-- every closed set that holds `t` meets `P` -/
def Leads (P : List Color → Prop) (t : List Color) : Prop := ∀ Q, Closed Q → Q t → ∃ t', P t' ∧ Q t'

/-- the traces of a ring of `n` edges: no sum is `0`, and all of them add up to `0` -/
def AllTr (n : ℕ) (t : List Color) : Prop := t.length = n ∧ (∀ c ∈ t, c ≠ 0) ∧ t.sum = 0

theorem fits_length : ∀ (t : List Color) (S : List Bool) (w : Word), fits S t w → w.length = t.length
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h
  | e :: t, S, s :: w, h => by
    rw [fits_cons] at h
    cases hs : step e s S with
    | none => simp [hs] at h
    | some S' => rw [hs] at h; simp [fits_length t S' w h]

theorem length_of_fits (w : Word) (S : List Bool) (t : List Color) (h : fits S t w = true) : t.length = w.length :=
  (fits_length t S w h).symm

theorem Leads.mono {P Q : List Color → Prop} (h : ∀ t, P t → Q t) {t : List Color} (ht : Leads P t) : Leads Q t := by
  intro R hR hr
  obtain ⟨t', h1, h2⟩ := ht R hR hr
  exact ⟨t', h _ h1, h2⟩

/-- **How to carry `Leads` along a map of traces.** `Dom` is the set on which the map is used: it is kept by every word, and every
word that fits an image comes from a word that fits the trace. -/
theorem leads_transfer {P Q Dom : List Color → Prop} (f : List Color → List Color) (hPQ : ∀ t, Dom t → P t → Q (f t))
    (hf : ∀ (g : Ren) t, f (t.map g) = (f t).map g) (hD : ∀ (g : Ren) t, Dom t → Dom (t.map g))
    (hw : ∀ t, Dom t → ∀ w', fits [] (f t) w' = true →
      ∃ w, fits [] t w = true ∧ ∀ u, fits [] u w = true → Dom u ∧ fits [] (f u) w' = true)
    {t : List Color} (ht : Dom t) (h : Leads P t) : Leads Q (f t) := by
  intro R hR hr
  obtain ⟨u, h1, h2, h3⟩ := h (fun x => Dom x ∧ R (f x)) (fun x ⟨hx, hx'⟩ => by
    obtain ⟨hp, w', hm, ha⟩ := hR _ hx'
    obtain ⟨w, hm', ha'⟩ := hw x hx w' hm
    exact ⟨fun g => ⟨hD g x hx, by rw [hf]; exact hp g⟩, w, hm', fun y hy => ⟨(ha' y hy).1, ha _ (ha' y hy).2⟩⟩) ⟨ht, hr⟩
  exact ⟨f u, hPQ _ h2 h1, h3⟩

/-- the stack after a part of the trace has been read -/
def run : List Bool → List Color → Word → Option (List Bool)
  | S, [], [] => some S
  | S, e :: es, s :: u => (step e s S).bind fun S' => run S' es u
  | _, _, _ => none

theorem fits_append : ∀ (S : List Bool) (e t : List Color) (u v : Word),
    e.length = u.length →
    fits S (e ++ t) (u ++ v) = (run S e u).elim false (fun S' => fits S' t v)
  | S, [], t, [], v, _ => by simp [run]
  | S, [], t, _ :: _, v, h => by simp at h
  | S, _ :: _, t, [], v, h => by simp at h
  | S, e :: es, t, s :: u, v, h => by
    simp only [List.cons_append, fits_cons, run]
    cases hs : step e s S with
    | none => simp
    | some S' =>
      simp only [Option.elim, Option.bind_some]
      exact fits_append S' es t u v (by simpa using h)

/-! ### Taking two equal neighboring sums out of a trace -/

theorem fits_take_drop {S : List Bool} {a b : List Color} {w : Word} (h : fits S (a ++ b) w = true) : ∃ u v S', w = u ++ v ∧ u.length = a.length ∧
    run S a u = some S' ∧ fits S' b v = true := by
  have hl := fits_length _ _ _ h
  have h1 : (w.take a.length).length = a.length := by simp at hl ⊢; omega
  rw [← List.take_append_drop a.length w, fits_append _ _ _ _ _ h1.symm] at h
  cases hr : run S a (w.take a.length) with
  | none => simp [hr] at h
  | some S' => exact ⟨_, _, S', (List.take_append_drop a.length w).symm, h1, hr, by simpa [hr] using h⟩

/-- the traces that have two equal sums, not `0`, at the places `i` and `i + 1` -/
def Twin (i : ℕ) (t : List Color) : Prop := ∃ a e b, t = a ++ e :: e :: b ∧ a.length = i ∧ e ≠ 0
/-- the trace without these two places -/
def cut2 (i : ℕ) (t : List Color) : List Color := t.take i ++ t.drop (i + 2)

theorem cut2_twin (a : List Color) (e : Color) (b : List Color) : cut2 a.length (a ++ e :: e :: b) = a ++ b := by
  simp [cut2, List.drop_append]

/-- **Two equal neighboring sums do no harm.** What a trace with a twin leads to, the trace without it leads to as well, once the target
allows to take the twin out. -/
theorem leads_cut {P Q : List Color → Prop} {i : ℕ} (hPQ : ∀ t, Twin i t → P t → Q (cut2 i t)) {a b : List Color} {e : Color} (he : e ≠ 0)
    (ha : a.length = i) (h : Leads P (a ++ e :: e :: b)) : Leads Q (a ++ b) := by
  subst ha
  rw [← cut2_twin a e b]
  refine leads_transfer (Dom := Twin a.length) (cut2 a.length) hPQ (fun g t => by simp [cut2, List.map_take, List.map_drop]) ?_ ?_ ⟨a, e, b, rfl, rfl, he⟩ h
  · rintro g t ⟨a', e', b', rfl, h1, h2⟩
    exact ⟨a'.map g, g e', b'.map g, by simp, by simpa using h1, fun h => h2 (by simpa using h)⟩
  · rintro t ⟨a', e', b', rfl, h1, h2⟩ w' hw
    rw [← h1, cut2_twin] at hw
    obtain ⟨u, v, S, rfl, hu, hr, hv⟩ := fits_take_drop hw
    obtain ⟨s1, s2, hs, hs'⟩ : ∃ s1 s2 : Sym, (step e' s1 S).bind (step e' s2) = some S ∧
        ∀ x y S1 S2, (step x s1 S1).bind (step y s2) = some S2 → y = x ∧ x ≠ 0 ∧ S2 = S1 := by
      have h2' : e' ≠ .c0 := h2
      by_cases h : e' = .c1
      · exact ⟨.skip, .skip, by subst h; rfl, by intro x y S1 S2 h; cases x <;> cases y <;> simp_all [step]⟩
      · exact ⟨.opn, .same, by cases e' <;> simp_all [step],
          by intro x y S1 S2 h; cases x <;> cases y <;> simp_all [step]⟩
    refine ⟨u ++ s1 :: s2 :: v, ?_, fun x hx => ?_⟩
    · rw [fits_append _ _ _ _ _ hu.symm, hr]
      cases h3 : step e' s1 S with
      | none => simp [h3] at hs
      | some S' => rw [h3] at hs; simp only [Option.bind_some] at hs; simpa [h3, hs] using hv
    · have hl := fits_length _ _ _ hx
      obtain ⟨xa, xr, rfl, hxa⟩ : ∃ xa xr, x = xa ++ xr ∧ xa.length = u.length :=
        ⟨_, _, (List.take_append_drop u.length x).symm, by simp at hl ⊢; omega⟩
      obtain _ | ⟨x1, _ | ⟨x2, xb⟩⟩ := xr
      · simp at hl; omega
      · simp at hl; omega
      rw [fits_append _ _ _ _ _ hxa] at hx
      cases hr' : run [] xa u with
      | none => simp [hr'] at hx
      | some T =>
        simp only [hr', Option.elim, fits_cons] at hx
        cases h3 : step x1 s1 T with
        | none => simp [h3] at hx
        | some T' =>
          simp only [h3] at hx
          cases h4 : step x2 s2 T' with
          | none => simp [h4] at hx
          | some T'' =>
            simp only [h4] at hx
            obtain ⟨rfl, h5, rfl⟩ := hs' x1 x2 T T'' (by simp [h3, h4])
            refine ⟨⟨xa, x2, xb, rfl, by omega, h5⟩, ?_⟩
            rw [← h1, ← hu, ← hxa, cut2_twin, fits_append _ _ _ _ _ hxa, hr']; exact hx

end Traces
