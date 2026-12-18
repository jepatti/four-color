import FourColorGeometry.Stromquist2Ext

/-!
# Stromquist's Theorem 5: a 2-extension keeps 1-irreducibility (trace layer)

Stromquist (1975 thesis, Ch. III) calls a configuration *1-reducible* when it has a
reducer that is a simple AB-diagram (no interior vertices), and shows that this holds
iff no Kempe-closed set of non-extending ring colorings is *1-complete*: for every
nonempty independent set `Q` of ring vertices, some coloring in the set has `Q` as
exactly one of its color classes.  Theorem 5: if `B` is a 2-extension of `A` and `A`
is 1-irreducible, so is `B`.

Here ring colorings are the port's edge traces (vertex colors are prefix sums, the
first ring vertex has color `0`); `P` is the set of traces that extend into `A`,
`ext2 P` those that extend into `B` (as in `Stromquist2Ext`).

The one non-finite step is Stromquist's chain argument (his case 4, figure 66).  At the
trace level it is the *depth flip* `dflip`: swap the two chord colors on every chord
except the outermost ones.  It keeps the chromogram, swaps `0 ↔ c1` on the ring vertices
at even chord depth `≥ 2`, and fixes every other vertex color.
-/

namespace FourColor
namespace Stromquist

open Color ValencyLowering

/-! ### The depth flip -/

/-- Flip flags of the open chords at depth `d` (top first): every chord except the
bottom one is flipped. -/
def pat : ℕ → List Bool
  | 0 => []
  | 1 => [false]
  | d + 2 => true :: pat (d + 1)

theorem pat_length : ∀ d, (pat d).length = d
  | 0 => rfl
  | 1 => rfl
  | d + 2 => by simp [pat, pat_length (d + 1)]

theorem pat_succ : ∀ d, pat (d + 1) = decide (d ≠ 0) :: pat d
  | 0 => rfl
  | d + 1 => by simp [pat]

/-- Swap the chord colors `c2 ↔ c3` on every chord that is not outermost
(`d` = number of open chords). -/
def dflip : ℕ → List Color → Chromogram → List Color
  | _, [], _ => []
  | _, e :: t, [] => e :: t
  | d, e :: t, .push :: w => (if d ≠ 0 then e + c1 else e) :: dflip (d + 1) t w
  | d, e :: t, .skip :: w => e :: dflip d t w
  | d, e :: t, .pop0 :: w => (if 2 ≤ d then e + c1 else e) :: dflip (d - 1) t w
  | d, e :: t, .pop1 :: w => (if 2 ≤ d then e + c1 else e) :: dflip (d - 1) t w

theorem dflip_length : ∀ (d : ℕ) (t : List Color) (w : Chromogram),
    (dflip d t w).length = t.length
  | _, [], _ => by simp [dflip]
  | _, e :: t, [] => by simp [dflip]
  | d, e :: t, .push :: w => by simp [dflip, dflip_length (d + 1) t w]
  | d, e :: t, .skip :: w => by simp [dflip, dflip_length d t w]
  | d, e :: t, .pop0 :: w => by simp [dflip, dflip_length (d - 1) t w]
  | d, e :: t, .pop1 :: w => by simp [dflip, dflip_length (d - 1) t w]

/-- The depth flip keeps the chromogram. -/
theorem matchg_dflip : ∀ (w : Chromogram) (S : List Bool) (t : List Color),
    matchg S t w = true → matchg (xorS (pat S.length) S) (dflip S.length t w) w = true := by
  intro w
  induction w with
  | nil =>
    intro S t h
    cases t with
    | nil =>
      cases S with
      | nil => simp [dflip, pat, xorS]
      | cons _ _ => simp at h
    | cons e t => simp at h
  | cons s w ih =>
    intro S t h
    cases t with
    | nil => simp at h
    | cons e t =>
      cases s with
      | push =>
        cases e <;> simp only [matchg_cons, matchStep] at h <;> try simp at h
        · have := ih (false :: S) t h
          simp only [List.length_cons, pat_succ, xorS] at this
          by_cases hS : S.length = 0
          · simp_all [dflip, matchStep]
          · simp_all [dflip, matchStep]
        · have := ih (true :: S) t h
          simp only [List.length_cons, pat_succ, xorS] at this
          by_cases hS : S.length = 0
          · simp_all [dflip, matchStep]
          · simp_all [dflip, matchStep]
      | skip =>
        cases e <;> simp only [matchg_cons, matchStep] at h <;> try simp at h
        have := ih S t h
        simpa [dflip, matchStep] using this
      | pop0 =>
        cases S with
        | nil => cases e <;> simp [matchStep] at h
        | cons b S =>
          have hp : pat (b :: S).length = decide (S.length ≠ 0) :: pat S.length := by
            simp [pat_succ]
          have h2 : (2 ≤ (b :: S).length) = (S.length ≠ 0) := by
            simp only [List.length_cons, eq_iff_iff]; omega
          cases e <;> cases b <;> simp only [matchg_cons, matchStep] at h <;> try simp at h
          all_goals
            have := ih S t h
            by_cases hS : S.length = 0 <;> simp_all [dflip, matchStep, xorS]
      | pop1 =>
        cases S with
        | nil => cases e <;> simp [matchStep] at h
        | cons b S =>
          have hp : pat (b :: S).length = decide (S.length ≠ 0) :: pat S.length := by
            simp [pat_succ]
          have h2 : (2 ≤ (b :: S).length) = (S.length ≠ 0) := by
            simp only [List.length_cons, eq_iff_iff]; omega
          cases e <;> cases b <;> simp only [matchg_cons, matchStep] at h <;> try simp at h
          all_goals
            have := ih S t h
            by_cases hS : S.length = 0 <;> simp_all [dflip, matchStep, xorS]

/-! ### What the depth flip does to vertex colors -/

/-- Parity class of a color modulo `{0, c1}`. -/
def pi : Color → ℕ
  | c0 => 0
  | c1 => 0
  | c2 => 1
  | c3 => 1

theorem pi_add : ∀ x e : Color, pi (x + e) = (pi x + pi e) % 2 := by decide

/-- Color offset at depth `d`: `c1` at even depth `≥ 2`. -/
def off (d : ℕ) : Color := if d % 2 = 0 ∧ 2 ≤ d then c1 else 0

theorem off_push (d : ℕ) : off d + (if d ≠ 0 then c1 else 0) = off (d + 1) := by
  unfold off
  split_ifs <;> first | rfl | (exfalso; omega)

theorem off_pop (d : ℕ) (hd : 1 ≤ d) :
    off d + (if 2 ≤ d then c1 else 0) = off (d - 1) := by
  unfold off
  split_ifs <;> first | rfl | (exfalso; omega)

/-- A vertex color either stays, or swaps `0 ↔ c1`. -/
def good (x y : Color) : Prop := y = x ∨ ((x = 0 ∨ x = c1) ∧ y = x + c1)

theorem good_of (x y : Color) (d : ℕ) (hx : pi x = d % 2) (hy : y = x + off d) :
    good x y := by
  unfold off at hy
  split_ifs at hy with h
  · right
    refine ⟨?_, hy⟩
    have : pi x = 0 := by omega
    revert this; cases x <;> simp [pi]
  · left; simpa using hy

/-- `good` at every ring vertex (prefix sums from `x`, `y`). -/
def allGood : Color → Color → List Color → List Color → Prop
  | x, y, e :: t, e' :: t' => good x y ∧ allGood (x + e) (y + e') t t'
  | x, y, _, _ => good x y

theorem push_y (d : ℕ) (x e y : Color) (hy : y = x + off d) :
    y + (if d ≠ 0 then e + c1 else e) = x + e + off (d + 1) := by
  rw [hy, ← off_push]; generalize off d = o; clear hy
  split_ifs <;> (revert x e o; decide)

theorem pop_y (n : ℕ) (x e y : Color) (hy : y = x + off (n + 1)) :
    y + (if 2 ≤ n + 1 then e + c1 else e) = x + e + off n := by
  have h := off_pop (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  rw [hy, ← h]; generalize off (n + 1) = o; clear hy h
  split_ifs <;> (revert x e o; decide)

theorem allGood_dflip : ∀ (w : Chromogram) (S : List Bool) (t : List Color) (x y : Color),
    matchg S t w = true → pi x = S.length % 2 → y = x + off S.length →
    allGood x y t (dflip S.length t w) := by
  intro w
  induction w with
  | nil =>
    intro S t x y h hx hy
    cases t with
    | nil => simp only [dflip, allGood]; exact good_of x y _ hx hy
    | cons e t => simp at h
  | cons s w ih =>
    intro S t x y h hx hy
    cases t with
    | nil => simp at h
    | cons e t =>
      have hg := good_of x y _ hx hy
      cases s with
      | push =>
        cases e <;> simp only [matchg_cons, matchStep] at h <;> try simp at h
        · simp only [dflip, allGood]
          exact ⟨hg, ih (false :: S) t _ _ h (by rw [pi_add, hx]; show (S.length % 2 + 1) % 2 = (S.length + 1) % 2; omega)
            (by rw [List.length_cons]; exact push_y _ _ _ _ hy)⟩
        · simp only [dflip, allGood]
          exact ⟨hg, ih (true :: S) t _ _ h (by rw [pi_add, hx]; show (S.length % 2 + 1) % 2 = (S.length + 1) % 2; omega)
            (by rw [List.length_cons]; exact push_y _ _ _ _ hy)⟩
      | skip =>
        cases e <;> simp only [matchg_cons, matchStep] at h <;> try simp at h
        simp only [dflip, allGood]
        exact ⟨hg, ih S t _ _ h (by rw [pi_add, hx]; show (S.length % 2 + 0) % 2 = _; omega)
          (by rw [hy]; generalize off S.length = o; clear hy hx hg h; revert x o; decide)⟩
      | pop0 =>
        cases S with
        | nil => cases e <;> simp [matchStep] at h
        | cons b S =>
          simp only [List.length_cons] at hx hy ⊢
          cases e <;> cases b <;> simp only [matchg_cons, matchStep] at h <;> try simp at h
          all_goals
            simp only [dflip, allGood, Nat.add_sub_cancel]
            exact ⟨hg, ih S t _ _ h (by rw [pi_add, hx]; show ((S.length + 1) % 2 + 1) % 2 = S.length % 2; omega)
              (pop_y _ _ _ _ hy)⟩
      | pop1 =>
        cases S with
        | nil => cases e <;> simp [matchStep] at h
        | cons b S =>
          simp only [List.length_cons] at hx hy ⊢
          cases e <;> cases b <;> simp only [matchg_cons, matchStep] at h <;> try simp at h
          all_goals
            simp only [dflip, allGood, Nat.add_sub_cancel]
            exact ⟨hg, ih S t _ _ h (by rw [pi_add, hx]; show ((S.length + 1) % 2 + 1) % 2 = S.length % 2; omega)
              (pop_y _ _ _ _ hy)⟩

/-! ### Color classes of a ring coloring -/

/-- Vertex colors along a trace, starting from color `x` (one per edge: the vertex
before it). -/
def vcs : Color → List Color → List Color
  | _, [] => []
  | x, e :: t => x :: vcs (x + e) t

/-- `Q` is exactly the color class of `X` in the ring coloring `α`. -/
def isClass (α : List Color) (Q : List Bool) (X : Color) : Prop :=
  List.Forall₂ (fun c q => (c = X ↔ q = true)) (vcs 0 α) Q

theorem good_iff : ∀ x y X : Color, good x y → X ≠ 0 → X ≠ c1 → (y = X ↔ x = X) := by
  unfold good; decide

theorem allGood_class : ∀ (t t' : List Color) (x y X : Color) (Q : List Bool),
    allGood x y t t' → t.length = t'.length → X ≠ 0 → X ≠ c1 →
    List.Forall₂ (fun c q => (c = X ↔ q = true)) (vcs x t) Q →
    List.Forall₂ (fun c q => (c = X ↔ q = true)) (vcs y t') Q
  | [], [], _, _, _, _, _, _, _, _, h => by simpa [vcs] using h
  | [], _ :: _, _, _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, hl, _, _, _ => by simp at hl
  | e :: t, e' :: t', x, y, X, Q, hg, hl, h0, h1, h => by
    simp only [vcs] at h ⊢
    cases h with
    | cons hq hr =>
      simp only [allGood] at hg
      exact List.Forall₂.cons (by rw [good_iff x y X hg.1 h0 h1]; exact hq)
        (allGood_class t t' _ _ X _ hg.2 (by simpa using hl) h0 h1 hr)

theorem perm_inj : ∀ (g : EdgePerm) (x y : Color), g x = g y → x = y := by decide

theorem vcs_map (g : EdgePerm) : ∀ (x : Color) (t : List Color),
    vcs (g x) (t.map g) = (vcs x t).map g
  | _, [] => rfl
  | x, e :: t => by
    show g x :: vcs (g x + g e) (t.map g) = g x :: (vcs (x + e) t).map g
    rw [← perm_add, vcs_map g (x + e) t]

theorem isClass_map (g : EdgePerm) {α : List Color} {Q : List Bool} {X : Color}
    (h : isClass α Q X) : isClass (α.map g) Q (g X) := by
  unfold isClass at h ⊢
  rw [← perm_zero g, vcs_map, List.forall₂_map_left_iff]
  refine h.imp ?_
  intro c q hcq
  exact ⟨fun e => hcq.mp (perm_inj g _ _ e), fun e => by rw [hcq.mpr e]⟩

theorem add_self' : ∀ x : Color, x + x = 0 := by decide

/-! ### Stromquist's chain argument (case 4, figure 66) -/

theorem hard_core {U : List Color → Prop} (hU : KempeClosed U) (a : Color) (t : List Color)
    (T : List Bool) (ha : a ≠ 0) (hac : a ≠ c1) (hα : U (a :: a :: t))
    (hcl : isClass (a :: a :: t) (false :: true :: T) a) :
    ∃ a' b' t' o X', U (a' :: b' :: t') ∧ t'.length = t.length ∧
      isClass (a' :: b' :: t') (false :: o :: T) X' ∧ ¬(o = true ∧ a' + b' = 0) := by
  obtain ⟨-, w, hm, hall⟩ := hU _ hα
  have hl := length_of_matchg' w [] _ hm
  rcases w with _ | ⟨s0, _ | ⟨s1, w'⟩⟩
  · simp at hl
  · simp at hl
  -- the push case: the depth flip
  have hpush : s0 = .push → s1 = .push →
      ∃ a' b' t' o X', U (a' :: b' :: t') ∧ t'.length = t.length ∧
        isClass (a' :: b' :: t') (false :: o :: T) X' ∧ ¬(o = true ∧ a' + b' = 0) := by
    rintro rfl rfl
    have hm2 := matchg_dflip _ [] _ hm
    have hg := allGood_dflip _ [] _ 0 0 hm rfl (by simp [off])
    simp only [List.length_nil] at hm2 hg
    have hform : dflip 0 (a :: a :: t) (.push :: .push :: w') =
        a :: (a + c1) :: dflip 2 t w' := by simp [dflip]
    rw [hform] at hm2 hg
    refine ⟨a, a + c1, dflip 2 t w', true, a, hall _ (by simpa [pat, xorS] using hm2),
      dflip_length _ _ _, ?_, ?_⟩
    · exact allGood_class _ _ 0 0 a _ hg (by simp [dflip_length]) ha hac hcl
    · rintro ⟨-, h⟩
      rw [← add_assoc, add_self', zero_add] at h
      exact absurd h (by decide)
  -- the pop case: flip the chord `v1 v0 v4`
  have hpop : s0 = .push → (s1 = .pop0 ∨ s1 = .pop1) →
      ∃ a' b' t' o X', U (a' :: b' :: t') ∧ t'.length = t.length ∧
        isClass (a' :: b' :: t') (false :: o :: T) X' ∧ ¬(o = true ∧ a' + b' = 0) := by
    rintro rfl hs1
    refine ⟨a + c1, a + c1, t, false, a, hall _ ?_, rfl, ?_, by simp⟩
    · cases a <;> simp at ha hac <;> rcases hs1 with rfl | rfl <;>
        simp_all [matchStep]
    · unfold isClass at hcl ⊢
      simp only [vcs, zero_add, List.forall₂_cons] at hcl ⊢
      rw [add_self'] at hcl ⊢
      refine ⟨hcl.1, ?_, hcl.2.2⟩
      cases a <;> simp at ha hac ⊢ <;> decide
  cases a <;> simp at ha hac <;> cases s0 <;> simp [matchStep] at hm
  all_goals
    cases s1 <;> simp [matchStep] at hm
  all_goals first
    | exact hpush rfl rfl
    | exact hpop rfl (Or.inl rfl)
    | exact hpop rfl (Or.inr rfl)

theorem hard_case {U : List Color → Prop} (hU : KempeClosed U) (a : Color) (t : List Color)
    (T : List Bool) (ha : a ≠ 0) (hα : U (a :: a :: t))
    (hcl : isClass (a :: a :: t) (false :: true :: T) a) :
    ∃ a' b' t' o X', U (a' :: b' :: t') ∧ t'.length = t.length ∧
      isClass (a' :: b' :: t') (false :: o :: T) X' ∧ ¬(o = true ∧ a' + b' = 0) := by
  by_cases hac : a = c1
  · subst hac
    have h1 := (hU _ hα).1 EdgePerm.e213
    have h2 := isClass_map EdgePerm.e213 hcl
    simp only [List.map_cons] at h1 h2
    obtain ⟨a', b', t', o, X', h3, h4, h5, h6⟩ :=
      hard_core hU (EdgePerm.e213 c1) (t.map EdgePerm.e213) T (by decide) (by decide) h1 h2
    exact ⟨a', b', t', o, X', h3, by simpa using h4, h5, h6⟩
  · exact hard_core hU a t T ha hac hα hcl

/-! ### 1-completeness and Theorem 5 -/

/-- No two cyclically consecutive entries are both `true` (`Q ++ Q.take 1`). -/
def noAdj : List Bool → Bool
  | x :: y :: r => !(x && y) && noAdj (y :: r)
  | _ => true

/-- `Q` is an independent set of ring vertices. -/
def Indep (Q : List Bool) : Prop := noAdj (Q ++ Q.take 1) = true

/-- Stromquist's 1-completeness of a set `U` of ring colorings of a ring of size `n`:
every nonempty independent set of ring vertices is a color class of some coloring
in `U`. -/
def OneComplete (U : List Color → Prop) (n : ℕ) : Prop :=
  ∀ Q : List Bool, Q.length = n → Indep Q → true ∈ Q → ∃ α X, U α ∧ isClass α Q X

/-- 1-irreducibility (Stromquist): some Kempe-closed set of ring colorings that do not
extend (`P` = the extending ones) is 1-complete. -/
def OneIrred (P : List Color → Prop) (n : ℕ) : Prop :=
  ∃ U, KempeClosed U ∧ (∀ α, U α → AllTr n α ∧ ¬ P α) ∧ OneComplete U n

/-- The finite part of the splice: the colors of `v2, v3` can be chosen. -/
theorem complete5 : ∀ (a b X : Color) (q2 q3 : Bool), a ≠ 0 → b ≠ 0 →
    ¬(X = 0 ∧ q2 = true) → ¬(q2 = true ∧ q3 = true) → ¬(q3 = true ∧ a + b = X) →
    (q2 = true ∨ q3 = true ∨ X = 0 ∨ X = a ∨ X = a + b) →
    ¬((q2 = true ∨ q3 = true) ∧ a = X ∧ a + b = 0) →
    ∃ p q r, p5 a b p q r = true ∧ (p = X ↔ q2 = true) ∧ (p + q = X ↔ q3 = true) := by
  intro a b X q2 q3
  revert a b X
  cases q2 <;> cases q3 <;> decide +kernel

theorem eq_of_add_eq_zero' : ∀ a b : Color, a + b = 0 → b = a := by decide

theorem class_cons3 (a b X : Color) (t : List Color) (q1 o : Bool) (T : List Bool) :
    isClass (a :: b :: t) (q1 :: o :: T) X ↔
      ((0 = X ↔ q1 = true) ∧ (a = X ↔ o = true) ∧
        List.Forall₂ (fun c q => (c = X ↔ q = true)) (vcs (a + b) t) T) := by
  simp [isClass, vcs]

/-- **Stromquist's Theorem 5** (thesis 1975, Ch. III), trace layer: if `B` is a
2-extension of `A` (`ext2`) and `A` is 1-irreducible, then so is `B`.  `P` is any set of
ring traces (the ones that extend into `A`). -/
theorem one_irred_ext2 (P : List Color → Prop) (n : ℕ) (h : OneIrred P (n + 3)) :
    OneIrred (ext2 P) (n + 4) := by
  obtain ⟨U, hU, hUP, hUc⟩ := h
  refine ⟨fun β => ∃ α, Trel 2 3 rel1 β α ∧ U α, ?_, ?_, ?_⟩
  · -- the splice of a Kempe-closed set is Kempe-closed
    intro x ⟨y, hxy, hy⟩
    obtain ⟨hpy, w, hm, hall⟩ := hU y hy
    refine ⟨fun g => ⟨y.map g, Trel1_perm g x y hxy, hpy g⟩, ?_⟩
    obtain ⟨w', hw', hall'⟩ := Trel_lift fc1 rel1_nz x y hxy w hm
    exact ⟨w', hw', fun κ hκ => by
      obtain ⟨b', hT', hm'⟩ := hall' κ hκ
      exact ⟨b', hT', hall b' hm'⟩⟩
  · -- ring colorings of `B`, none of which extends
    intro β ⟨α, hT, hα⟩
    obtain ⟨⟨hlen, hnz, hsum⟩, hnP⟩ := hUP α hα
    obtain ⟨eS, eB, t, rfl, rfl, -, -, hr⟩ := hT
    obtain ⟨a, b, p, q, r, rfl, rfl, hp⟩ := rel1_shape _ _ hr
    have hp' := p5_nz a b p q r hp
    have hpsum : a + b = p + q + r := by
      simp only [p5, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.2.2.2.2.2
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp at hlen ⊢; omega
    · intro c hc
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc
      · exact hp'.2.2.1
      · exact hp'.2.2.2.1
      · exact hp'.2.2.2.2
      · exact hnz c (by simp [hc])
    · simp only [List.cons_append, List.nil_append, List.sum_cons] at hsum ⊢
      rw [← add_assoc, ← add_assoc, ← hpsum, add_assoc]; exact hsum
    · rintro ⟨a', b', p', q', r', t', he, hr0, hP⟩
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨h1, h2, h3, h4⟩ := he
      subst h1 h2 h3 h4
      obtain ⟨rfl, rfl⟩ := r0_p5_unique a b a' b' _ _ _ hr0 hp
      exact hnP (by simpa using hP)
  · -- 1-completeness: Stromquist's four cases
    intro Q hQl hQi hQne
    obtain ⟨q1, q2, q3, q4, T, rfl⟩ : ∃ q1 q2 q3 q4 T, Q = q1 :: q2 :: q3 :: q4 :: T := by
      rcases Q with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, T⟩⟩⟩⟩ <;> simp at hQl
      exact ⟨_, _, _, _, _, rfl⟩
    simp only [Indep, List.take, List.cons_append, noAdj, Bool.and_eq_true] at hQi
    obtain ⟨i12, i23, i34, iT⟩ := hQi
    set qa0 := (!q1 && !q4 && ((!q2 && !q3) || !decide (true ∈ T))) with hqa0
    have hA : Indep (q1 :: qa0 :: q4 :: T) := by
      simp only [Indep, List.take, List.cons_append, noAdj, Bool.and_eq_true]
      refine ⟨?_, ?_, iT⟩ <;> cases q1 <;> cases q4 <;> simp [qa0]
    have hAne : true ∈ q1 :: qa0 :: q4 :: T := by
      by_cases hT : true ∈ T
      · simp [hT]
      · cases q1 <;> cases q2 <;> cases q3 <;> cases q4 <;> simp_all [qa0]
    obtain ⟨α, X, hα, hcl⟩ := hUc _ (by simp at hQl ⊢; omega) hA hAne
    obtain ⟨⟨hlen, -, -⟩, -⟩ := hUP α hα
    obtain ⟨a, b, t, rfl⟩ : ∃ a b t, α = a :: b :: t := by
      rcases α with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hlen
      exact ⟨a, b, t, rfl⟩
    have key : ∃ a b t X o, U (a :: b :: t) ∧ t.length = n + 1 ∧
        (0 = X ↔ q1 = true) ∧ (a = X ↔ o = true) ∧
        List.Forall₂ (fun c q => (c = X ↔ q = true)) (vcs (a + b) t) (q4 :: T) ∧
        (q2 = true ∨ q3 = true ∨ q1 = true ∨ o = true ∨ q4 = true) ∧
        ¬((q2 = true ∨ q3 = true) ∧ a = X ∧ a + b = 0) := by
      have htl : t.length = n + 1 := by simp at hlen; omega
      obtain ⟨c1', c0', ct⟩ := (class_cons3 a b X t q1 qa0 (q4 :: T)).mp hcl
      by_cases hbad : (q2 = true ∨ q3 = true) ∧ a = X ∧ a + b = 0
      · -- Stromquist's chain argument
        obtain ⟨hq23, haX, hab⟩ := hbad
        have ho : qa0 = true := c0'.mp haX
        have hq1 : q1 = false := by cases q1 <;> simp_all [qa0]
        have hq4 : q4 = false := by cases q4 <;> simp_all [qa0]
        have hb := eq_of_add_eq_zero' a b hab
        have ha : a ≠ 0 := (hUP _ hα).1.2.1 a (by simp)
        have hcl2 : isClass (a :: a :: t) (false :: true :: q4 :: T) a := by
          have := hcl; rw [hb, ← haX, hq1, ho] at this; exact this
        have hα2 : U (a :: a :: t) := hb ▸ hα
        obtain ⟨a', b', t', o, X', h3, h4, h5, h6⟩ := hard_case hU a t (q4 :: T) ha hα2 hcl2
        obtain ⟨d1, d0, dt⟩ := (class_cons3 a' b' X' t' false o (q4 :: T)).mp h5
        refine ⟨a', b', t', X', o, h3, by omega, by rw [hq1]; exact d1, d0, dt,
          by tauto, ?_⟩
        rintro ⟨-, h7, h8⟩
        exact h6 ⟨d0.mp h7, h8⟩
      · refine ⟨a, b, t, X, qa0, hα, htl, c1', c0', ct, ?_, hbad⟩
        cases q1 <;> cases q2 <;> cases q3 <;> cases q4 <;> simp_all [qa0]
    obtain ⟨a, b, t, X, o, hU1, htl, h1, h0, htail, hC, hbad⟩ := key
    obtain ⟨⟨-, hnz, -⟩, -⟩ := hUP _ hU1
    have ha : a ≠ 0 := hnz a (by simp)
    have hb : b ≠ 0 := hnz b (by simp)
    have h4 : (a + b = X ↔ q4 = true) := by
      rcases t with _ | ⟨e, t⟩
      · simp at htl
      · simp only [vcs] at htail
        cases htail with
        | cons h _ => exact h
    obtain ⟨p, q, r, hp, hpX, hqX⟩ := complete5 a b X q2 q3 ha hb
      (by rintro ⟨hX, hq2⟩; subst hX; have := h1.mp rfl; simp_all)
      (by rintro ⟨hq2, hq3⟩; simp_all)
      (by rintro ⟨hq3, hX⟩; have := h4.mp hX; simp_all)
      (by
        rcases hC with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (h1.mpr h).symm))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (h0.mpr h).symm)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (h4.mpr h).symm))))
      hbad
    have hpsum : a + b = p + q + r := by
      simp only [p5, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.2.2.2.2.2
    refine ⟨p :: q :: r :: t, X,
      ⟨a :: b :: t, ⟨[p, q, r], [a, b], t, rfl, rfl, rfl, rfl, by simp [rel1, hp]⟩, hU1⟩, ?_⟩
    simp only [isClass, vcs, zero_add, List.forall₂_cons]
    exact ⟨h1, hpX, hqX, by rw [← hpsum]; exact htail⟩

end Stromquist
end FourColor
