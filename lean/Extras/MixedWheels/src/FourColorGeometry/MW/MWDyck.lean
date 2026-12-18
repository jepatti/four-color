import FourColorGeometry.Stromquist2Ext

/-! # One Kempe change for the constant trace (mixed wheels, odd hub)

The ring trace of the bad contract coloring of an odd mixed wheel is constant; after a color
permutation it is `replicate (2k) c2`.  Every chromogram it matches is a Dyck word of `push`/`pop0`.
`kc_rep`: for every such chromogram one of two families of traces also matches it:

* (A) a flipped interval `c2^a c3^(l+2) c2^…` with `a`, `l` even and not the whole ring
  (the Kempe chain swap of one block of odd ring faces);
* (B) `c3 c2^(2k-2) c3` (the swap of the lone ring face 0).

So if all of these traces lie in `P`, the constant trace is in the Kempe co-closure of `P`. -/

namespace FourColor
namespace MW

open _root_.List Color Stromquist

/-- depth run of a chromogram read against an all-`c2`/all-`c3` trace -/
def dep : ℕ → Chromogram → Option ℕ
  | d, [] => some d
  | d, .push :: w => dep (d + 1) w
  | d + 1, .pop0 :: w => dep d w
  | _, _ => none

theorem dep_append : ∀ (x y : Chromogram) (d : ℕ), dep d (x ++ y) = (dep d x).bind fun d' => dep d' y
  | [], y, d => by simp [dep]
  | .push :: x, y, d => by simp only [cons_append, dep]; exact dep_append x y (d + 1)
  | .pop0 :: x, y, 0 => by simp [dep]
  | .pop0 :: x, y, d + 1 => by simp only [cons_append, dep]; exact dep_append x y d
  | .skip :: x, y, d => by simp [dep]
  | .pop1 :: x, y, d => by simp [dep]

theorem dep_shift : ∀ (x : Chromogram) (d d' e : ℕ), dep d x = some d' → dep (d + e) x = some (d' + e)
  | [], d, d', e, h => by simp [dep] at h ⊢; omega
  | .push :: x, d, d', e, h => by
    simp only [dep] at h ⊢; rw [show d + e + 1 = d + 1 + e by omega]; exact dep_shift x _ _ e h
  | .pop0 :: x, 0, d', e, h => by simp [dep] at h
  | .pop0 :: x, d + 1, d', e, h => by
    simp only [dep] at h; rw [show d + 1 + e = (d + e) + 1 by omega]; simp only [dep]
    exact dep_shift x _ _ e h
  | .skip :: x, d, d', e, h => by simp [dep] at h
  | .pop1 :: x, d, d', e, h => by simp [dep] at h

/-- the all-`c2` run follows the depth run, on stacks of `false` -/
theorem run_c2 : ∀ (x : Chromogram) (d d' : ℕ) (S : List Bool), dep d x = some d' →
    run (replicate d false ++ S) (replicate x.length .c2) x = some (replicate d' false ++ S)
  | [], d, d', S, h => by simp [dep] at h; subst h; simp [run]
  | .push :: x, d, d', S, h => by
    simp only [dep] at h
    rw [length_cons, replicate_succ]
    simp only [run, matchStep, Option.bind_some]
    have := run_c2 x (d + 1) d' S h
    rw [replicate_succ, cons_append] at this; exact this
  | .pop0 :: x, 0, d', S, h => by simp [dep] at h
  | .pop0 :: x, d + 1, d', S, h => by
    simp only [dep] at h
    rw [length_cons, replicate_succ]
    simp only [run, replicate_succ, cons_append, matchStep, Option.bind_some]
    exact run_c2 x d d' S h
  | .skip :: x, d, d', S, h => by simp [dep] at h
  | .pop1 :: x, d, d', S, h => by cases d <;> simp [dep] at h

theorem run_c3 : ∀ (x : Chromogram) (d d' : ℕ) (S : List Bool), dep d x = some d' →
    run (replicate d true ++ S) (replicate x.length .c3) x = some (replicate d' true ++ S)
  | [], d, d', S, h => by simp [dep] at h; subst h; simp [run]
  | .push :: x, d, d', S, h => by
    simp only [dep] at h
    rw [length_cons, replicate_succ]
    simp only [run, matchStep, Option.bind_some]
    have := run_c3 x (d + 1) d' S h
    rw [replicate_succ, cons_append] at this; exact this
  | .pop0 :: x, 0, d', S, h => by simp [dep] at h
  | .pop0 :: x, d + 1, d', S, h => by
    simp only [dep] at h
    rw [length_cons, replicate_succ]
    simp only [run, replicate_succ, cons_append, matchStep, Option.bind_some]
    exact run_c3 x d d' S h
  | .skip :: x, d, d', S, h => by simp [dep] at h
  | .pop1 :: x, d, d', S, h => by cases d <;> simp [dep] at h

/-- conversely an all-`c2` run from a stack of `false` is a depth run -/
theorem dep_of_run_c2 : ∀ (x : Chromogram) (d : ℕ) (S : List Bool),
    run (replicate d false) (replicate x.length .c2) x = some S → ∃ d', dep d x = some d' ∧ S = replicate d' false
  | [], d, S, h => by simp [run] at h; exact ⟨d, rfl, h.symm⟩
  | .push :: x, d, S, h => by
    rw [length_cons, replicate_succ] at h
    simp only [run, matchStep, Option.bind_some] at h
    rw [← replicate_succ] at h
    simpa only [dep] using dep_of_run_c2 x (d + 1) S h
  | .pop0 :: x, 0, S, h => by rw [length_cons, replicate_succ] at h; simp [run, matchStep] at h
  | .pop0 :: x, d + 1, S, h => by
    rw [length_cons, replicate_succ, replicate_succ] at h
    simp only [run, matchStep, Option.bind_some] at h
    simpa only [dep] using dep_of_run_c2 x d S h
  | .skip :: x, d, S, h => by rw [length_cons, replicate_succ] at h; simp [run, matchStep] at h
  | .pop1 :: x, 0, S, h => by rw [length_cons, replicate_succ] at h; simp [run, matchStep] at h
  | .pop1 :: x, d + 1, S, h => by
    rw [length_cons, replicate_succ, replicate_succ] at h; simp [run, matchStep] at h

theorem matchg_eq_run (S : List Bool) (e : List Color) (u : Chromogram) (h : e.length = u.length) :
    matchg S e u = (run S e u).elim false fun S' => S'.isEmpty := by
  have := matchg_append S e [] u [] h
  simp only [append_nil] at this
  rw [this]
  cases run S e u <;> simp

theorem dep_of_matchg_c2 (w : Chromogram) (h : matchg [] (replicate w.length .c2) w = true) :
    dep 0 w = some 0 := by
  rw [matchg_eq_run _ _ _ (by simp)] at h
  cases hr : run [] (replicate w.length .c2) w with
  | none => rw [hr] at h; simp at h
  | some S =>
    rw [hr] at h
    obtain ⟨d', hd, rfl⟩ := dep_of_run_c2 w 0 S (by simpa using hr)
    cases d' with
    | zero => exact hd
    | succ d' => simp at h

/-- a balanced word has even length -/
theorem dep_len : ∀ (x : Chromogram) (d d' : ℕ), dep d x = some d' → (x.length + d + d') % 2 = 0
  | [], d, d', h => by simp only [dep, Option.some.injEq] at h; subst h; rw [length_nil]; omega
  | .push :: x, d, d', h => by simp only [dep] at h; have := dep_len x _ _ h; rw [length_cons]; omega
  | .pop0 :: x, 0, d', h => by simp [dep] at h
  | .pop0 :: x, d + 1, d', h => by simp only [dep] at h; have := dep_len x _ _ h; rw [length_cons]; omega
  | .skip :: x, d, d', h => by simp [dep] at h
  | .pop1 :: x, d, d', h => by simp [dep] at h

/-- **Partner of a push**: the rest after a push at depth `d` closes it at a `pop0`. -/
theorem partner (d : ℕ) : ∀ (r x0 : Chromogram) (j : ℕ), dep 0 x0 = some j → dep (d + 1 + j) r = some 0 →
    ∃ x v, x0 ++ r = x ++ .pop0 :: v ∧ dep 0 x = some 0 ∧ dep d v = some 0
  | [], x0, j, _, h => by simp [dep] at h
  | .push :: r, x0, j, h0, h => by
    simp only [dep] at h
    obtain ⟨x, v, he, hx, hv⟩ := partner d r (x0 ++ [.push]) (j + 1)
      (by rw [dep_append, h0]; rfl) (by rw [← h]; congr 1)
    exact ⟨x, v, by simpa using he, hx, hv⟩
  | .pop0 :: r, x0, 0, h0, h => by
    simp only [dep, add_zero] at h
    exact ⟨x0, r, rfl, h0, h⟩
  | .pop0 :: r, x0, j + 1, h0, h => by
    rw [show d + 1 + (j + 1) = (d + 1 + j) + 1 by omega] at h
    simp only [dep] at h
    obtain ⟨x, v, he, hx, hv⟩ := partner d r (x0 ++ [.pop0]) j
      (by rw [dep_append, h0]; rfl) h
    exact ⟨x, v, by simpa using he, hx, hv⟩
  | .skip :: r, x0, j, _, h => by simp [dep] at h
  | .pop1 :: r, x0, j, _, h => by
    rw [show d + 1 + j = (d + j) + 1 by omega] at h; simp [dep] at h

/-- The flipped-interval trace matches when the flipped part is a push, a balanced word, a pop0. -/
theorem match_flip (u x v : Chromogram) (hw : dep 0 (u ++ .push :: x ++ .pop0 :: v) = some 0)
    (hx : dep 0 x = some 0) :
    matchg [] (replicate u.length .c2 ++ .c3 :: replicate x.length .c3 ++ .c3 :: replicate v.length .c2)
      (u ++ .push :: x ++ .pop0 :: v) = true := by
  rw [append_assoc, dep_append] at hw
  cases hu : dep 0 u with
  | none => rw [hu] at hw; simp at hw
  | some d =>
    rw [hu] at hw
    simp only [Option.bind_some, cons_append, dep] at hw
    have hs := dep_shift x 0 0 (d + 1) hx
    simp only [zero_add] at hs
    rw [dep_append, hs] at hw
    simp only [zero_add, Option.bind_some, dep] at hw
    rw [append_assoc, append_assoc, matchg_append _ _ _ _ _ (by simp)]
    have h1 := run_c2 u 0 d [] hu
    simp only [replicate_zero, append_nil] at h1
    rw [h1]
    simp only [Option.elim, cons_append, matchg_cons, matchStep]
    rw [matchg_append _ _ _ _ _ (by simp)]
    have h2 := run_c3 x 1 1 (replicate d false) (by simpa using dep_shift x 0 0 1 hx)
    simp only [replicate_one, singleton_append] at h2
    rw [h2]
    simp only [Option.elim, matchg_cons, matchStep]
    rw [matchg_eq_run _ _ _ (by simp)]
    have h3 := run_c2 v d 0 [] hw
    simp only [append_nil, replicate_zero] at h3
    rw [h3]
    simp

/-- the case (B) chromogram -/
def gB (j : ℕ) : Chromogram := .push :: ((replicate j [GramSymbol.push, .pop0]).flatten ++ [.pop0])

theorem run_B : ∀ j, run [true] (replicate (2 * j) .c2) (replicate j [GramSymbol.push, .pop0]).flatten =
    some [true]
  | 0 => rfl
  | j + 1 => by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, replicate_succ, replicate_succ, replicate_succ,
      flatten_cons]
    simp only [cons_append, nil_append, run, matchStep, Option.bind_some]
    exact run_B j

theorem match_B (j : ℕ) : matchg [] (.c3 :: replicate (2 * j) .c2 ++ [.c3]) (gB j) = true := by
  simp only [gB, cons_append, matchg_cons, matchStep, Option.elim]
  rw [matchg_append _ _ _ _ _ (by simp [Nat.mul_comm]), run_B]
  rfl

theorem gB_len (j : ℕ) : (gB j).length = 2 * j + 2 := by
  simp only [gB, length_cons, length_append, length_flatten, length_singleton]
  simp [Nat.mul_comm]

/-! ### The dichotomy -/

theorem dep_cons_pop_zero (x : Chromogram) : dep 0 (.pop0 :: x) = none := rfl

/-- no `push` at an odd position -/
def NoOddPush (x : Chromogram) : Prop := ∀ u r, x = u ++ .push :: r → u.length % 2 = 0

theorem noOddPush_tail {a b : GramSymbol} {x : Chromogram} (h : NoOddPush (a :: b :: x)) : NoOddPush x := by
  intro u r hu
  have := h (a :: b :: u) r (by simp [hu])
  simp at this; omega

/-- a balanced word with pushes only at even positions is `(push pop0)^j` -/
theorem pairs_of_noOdd : ∀ (x : Chromogram), dep 0 x = some 0 → NoOddPush x →
    x = (replicate (x.length / 2) [GramSymbol.push, .pop0]).flatten
  | [], _, _ => rfl
  | [s], h, _ => by cases s <;> simp [dep] at h
  | s :: t :: x, h, hn => by
    cases s with
    | push =>
      cases t with
      | push => exact absurd (hn [.push] x rfl) (by simp)
      | pop0 =>
        simp only [dep] at h
        have := pairs_of_noOdd x h (noOddPush_tail hn)
        rw [length_cons, length_cons, show (x.length + 1 + 1) / 2 = x.length / 2 + 1 by omega,
          replicate_succ, flatten_cons, ← this]
        rfl
      | skip => simp [dep] at h
      | pop1 => simp [dep] at h
    | pop0 => simp [dep] at h
    | skip => simp [dep] at h
    | pop1 => simp [dep] at h

/-- the two kinds of witness -/
def FlipOK (w : Chromogram) : Prop :=
  ∃ u x v : Chromogram, w = u ++ .push :: x ++ .pop0 :: v ∧ dep 0 x = some 0 ∧ u.length % 2 = 0 ∧
    (u ≠ [] ∨ v ≠ [])

/-- **Dichotomy for balanced chromograms.** -/
theorem dyck_cases (w : Chromogram) (hw : dep 0 w = some 0) (hne : w ≠ []) :
    FlipOK w ∨ ∃ j, w = gB j := by
  obtain ⟨s, w', rfl⟩ := exists_cons_of_ne_nil hne
  cases s with
  | pop0 => simp [dep] at hw
  | skip => simp [dep] at hw
  | pop1 => simp [dep] at hw
  | push =>
    simp only [dep] at hw
    obtain ⟨x, v, he, hx, hv⟩ := partner 0 w' [] 0 rfl (by simpa using hw)
    simp only [nil_append] at he
    subst he
    by_cases hv0 : v = []
    · subst hv0
      by_cases hno : NoOddPush x
      · right
        refine ⟨x.length / 2, ?_⟩
        simp only [gB]
        rw [← pairs_of_noOdd x hx hno]
      · left
        simp only [NoOddPush, not_forall] at hno
        obtain ⟨u, r, hur, hodd⟩ := hno
        -- the push after `u` closes inside `x`
        have hx' := hx
        rw [hur, dep_append] at hx'
        cases hu : dep 0 u with
        | none => rw [hu] at hx'; simp at hx'
        | some d =>
          rw [hu] at hx'
          simp only [Option.bind_some, dep] at hx'
          obtain ⟨y, z, hyz, hy, hz⟩ := partner d r [] 0 rfl (by simpa using hx')
          simp only [nil_append] at hyz
          refine ⟨.push :: u, y, z ++ [.pop0], ?_, hy, by simp; omega, Or.inl (by simp)⟩
          rw [hur, hyz]; simp
    · left
      exact ⟨[], x, v, by simp, hx, rfl, Or.inr hv0⟩

/-- **One Kempe change suffices for the constant trace.**  If every interval flip (case A) and the
single-face flip (case B) of `replicate (2k) c2` lies in `P`, the constant trace is in the Kempe
co-closure of `P`. -/
theorem kc_rep (P : List Color → Prop) (k : ℕ) (hk : 1 ≤ k)
    (hA : ∀ a l : ℕ, a % 2 = 0 → l % 2 = 0 → a + l + 2 ≤ 2 * k → (a ≠ 0 ∨ a + l + 2 ≠ 2 * k) →
      P (replicate a .c2 ++ .c3 :: replicate l .c3 ++ .c3 :: replicate (2 * k - a - l - 2) .c2))
    (hB : P (.c3 :: replicate (2 * k - 2) .c2 ++ [.c3])) :
    KempeCoclosure P (replicate (2 * k) .c2) := by
  intro P' hP' hP'et
  obtain ⟨-, w, hm, hall⟩ := hP' _ hP'et
  have hl : w.length = 2 * k := by
    have := matchg_length _ _ _ hm; simp at this; omega
  have hd : dep 0 w = some 0 := dep_of_matchg_c2 w (by rw [hl]; exact hm)
  rcases dyck_cases w hd (by intro h; subst h; simp at hl; omega) with
    ⟨u, x, v, rfl, hx, hu, huv⟩ | ⟨j, rfl⟩
  · have hxl := dep_len x 0 0 hx
    simp only [length_append, length_cons] at hl
    refine ⟨_, ?_, hall _ (match_flip u x v hd hx)⟩
    have := hA u.length x.length hu (by omega) (by omega) (by
      rcases huv with h | h
      · left; intro h0; exact h (eq_nil_of_length_eq_zero h0)
      · right; intro h0; exact h (eq_nil_of_length_eq_zero (by omega)))
    rwa [show 2 * k - u.length - x.length - 2 = v.length by omega] at this
  · rw [gB_len] at hl
    refine ⟨_, ?_, hall _ (match_B j)⟩
    rwa [show 2 * k - 2 = 2 * j by omega] at hB

end MW
end FourColor
