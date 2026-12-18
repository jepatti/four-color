import FourColorGeometry.StromquistC

/-!
# Stromquist's Theorem 4, completeness half: scripts that keep ring vertex 0, and a game certificate

Reduction scripts with explicit positions (`stepI k i` acts on edges `i, i+1`, so ring vertex `0`
is never removed).  The completeness statement for `W = W1 ∪ W2` is proved from a finite game
certificate (`StromquistGameCert2`): a B-trace is `wB ++ f`, an A-trace `wA ++ f` with the
same far part `f`; steps inside `wB` move the game, steps in `f` are mirrored on the A side.
-/

namespace FourColor
namespace Stromquist

open Color ValencyLowering

/-! ### Indexed scripts -/

/-- One indexed step on an edge trace: `true` = chord (two edges replaced by their nonzero sum),
`false` = merge (two equal edges deleted). -/
def stepI : Bool → ℕ → List Color → Option (List Color)
  | true, 0, e0 :: e1 :: t => if e0 + e1 = 0 then none else some ((e0 + e1) :: t)
  | false, 0, e0 :: e1 :: t => if e0 = e1 then some t else none
  | k, i + 1, e :: t => (stepI k i t).map (e :: ·)
  | _, _, _ => none

def runI : List (Bool × ℕ) → List Color → Bool
  | [], κ => decide (κ.length ≤ 3)
  | (k, i) :: sc, κ =>
    match stepI k i κ with
    | some κ' => runI sc κ'
    | none => false

def applyR : List (Bool × ℕ) → List Color → Option (List Color)
  | [], x => some x
  | (k, i) :: R, x => (stepI k i x).bind (applyR R)

/-- Length after a step. -/
def dl (k : Bool) : ℕ := if k then 1 else 2

def validR : List (Bool × ℕ) → ℕ → Bool
  | [], _ => true
  | (k, i) :: R, L => decide (i + 1 < L) && validR R (L - dl k)

def rlen : List (Bool × ℕ) → ℕ → ℕ
  | [], L => L
  | (k, _) :: R, L => rlen R (L - dl k)

theorem stepI_some_lt : ∀ (k : Bool) (i : ℕ) (x y : List Color), stepI k i x = some y →
    i + 1 < x.length ∧ y.length + dl k = x.length
  | true, 0, e0 :: e1 :: t, y, h => by
    simp only [stepI] at h; split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; simp [dl]
  | false, 0, e0 :: e1 :: t, y, h => by
    simp only [stepI] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; simp [dl]
    · simp at h
  | true, i + 1, e :: t, y, h => by
    simp only [stepI, Option.map_eq_some_iff] at h
    obtain ⟨z, hz, rfl⟩ := h
    have := stepI_some_lt true i t z hz; simp; omega
  | false, i + 1, e :: t, y, h => by
    simp only [stepI, Option.map_eq_some_iff] at h
    obtain ⟨z, hz, rfl⟩ := h
    have := stepI_some_lt false i t z hz; simp; omega
  | true, 0, [], y, h => by simp [stepI] at h
  | true, 0, [_], y, h => by simp [stepI] at h
  | false, 0, [], y, h => by simp [stepI] at h
  | false, 0, [_], y, h => by simp [stepI] at h
  | true, _ + 1, [], y, h => by simp [stepI] at h
  | false, _ + 1, [], y, h => by simp [stepI] at h

theorem stepI_prefix : ∀ (k : Bool) (i : ℕ) (w f : List Color), i + 1 < w.length →
    stepI k i (w ++ f) = (stepI k i w).map (· ++ f)
  | true, 0, e0 :: e1 :: t, f, _ => by simp only [stepI, List.cons_append]; split <;> simp
  | false, 0, e0 :: e1 :: t, f, _ => by simp only [stepI, List.cons_append]; split <;> simp
  | k, i + 1, e :: t, f, h => by
    simp only [List.cons_append, stepI]
    rw [stepI_prefix k i t f (by simp at h; omega)]
    simp [Option.map_map, Function.comp_def]
  | _, 0, [], _, h => by simp at h
  | _, 0, [_], _, h => by simp at h
  | _, _ + 1, [], _, h => by simp at h

theorem stepI_suffix (k : Bool) (j : ℕ) : ∀ (w f : List Color),
    stepI k (w.length + j) (w ++ f) = (stepI k j f).map (w ++ ·)
  | [], f => by simp
  | e :: t, f => by
    have : (e :: t).length + j = (t.length + j) + 1 := by simp; omega
    rw [this, List.cons_append]
    cases k <;> simp only [stepI] <;> rw [stepI_suffix _ j t f] <;> simp [Option.map_map, Function.comp_def]

theorem color_add_self : ∀ c : Color, c + c = 0 := by decide

theorem stepI_sum : ∀ (k : Bool) (i : ℕ) (x y : List Color), stepI k i x = some y →
    x.sum = y.sum ∧ ((0 : Color) ∉ x → (0 : Color) ∉ y)
  | true, 0, e0 :: e1 :: t, y, h => by
    simp only [stepI] at h; split at h
    · simp at h
    · rename_i hne; simp only [Option.some.injEq] at h; subst h
      refine ⟨by simp [add_assoc], ?_⟩
      intro h0; simp only [List.mem_cons, not_or] at h0 ⊢
      exact ⟨fun h => hne h.symm, h0.2.2⟩
  | false, 0, e0 :: e1 :: t, y, h => by
    simp only [stepI] at h; split at h
    · rename_i he; simp only [Option.some.injEq] at h; subst h; subst he
      refine ⟨by simp [← add_assoc], ?_⟩
      intro h0; simp only [List.mem_cons, not_or] at h0; exact h0.2.2
    · simp at h
  | k, i + 1, e :: t, y, h => by
    cases k <;>
    · simp only [stepI, Option.map_eq_some_iff] at h
      obtain ⟨z, hz, rfl⟩ := h
      obtain ⟨h1, h2⟩ := stepI_sum _ i t z hz
      refine ⟨by simp [h1], ?_⟩
      intro h0; simp only [List.mem_cons, not_or] at h0 ⊢; exact ⟨h0.1, h2 h0.2⟩
  | true, 0, [], y, h => by simp [stepI] at h
  | true, 0, [_], y, h => by simp [stepI] at h
  | false, 0, [], y, h => by simp [stepI] at h
  | false, 0, [_], y, h => by simp [stepI] at h
  | _, _ + 1, [], y, h => by cases ‹Bool› <;> simp [stepI] at h

theorem stepI_tr {k : Bool} {i : ℕ} {x y : List Color} (h : stepI k i x = some y) (hx : Tr x) : Tr y := by
  obtain ⟨h1, h2⟩ := stepI_sum k i x y h
  exact ⟨h2 hx.1, h1 ▸ hx.2⟩

theorem stepI_tr_back {k : Bool} {i : ℕ} {x y : List Color} (h : stepI k i x = some y) (hy : Tr y)
    (h0 : (0 : Color) ∉ x) : Tr x := by
  obtain ⟨h1, _⟩ := stepI_sum k i x y h
  exact ⟨h0, h1 ▸ hy.2⟩

/-- Every target of a step has a preimage without zero edges. -/
theorem exists_other : ∀ d : Color, d ≠ 0 → ∃ e : Color, e ≠ 0 ∧ e ≠ d := by decide
theorem add_ne_zero_of_ne : ∀ e d : Color, e ≠ d → e + d ≠ 0 := by decide

theorem stepI_pre : ∀ (k : Bool) (j : ℕ) (y : List Color), j + 2 ≤ y.length + dl k →
    (0 : Color) ∉ y → ∃ x, stepI k j x = some y ∧ (0 : Color) ∉ x
  | true, 0, d :: t, _, h0 => by
    have hd : d ≠ 0 := fun h => h0 (by simp [h])
    obtain ⟨e, he0, hed⟩ := exists_other d hd
    refine ⟨e :: (e + d) :: t, ?_, ?_⟩
    · simp only [stepI]
      have : e + (e + d) = d := by rw [← add_assoc, color_add_self, zero_add]
      rw [this]; simp [hd]
    · simp only [List.mem_cons, not_or]
      exact ⟨fun h => he0 h.symm, fun h => add_ne_zero_of_ne e d hed h.symm, fun h => h0 (by simp [h])⟩
  | true, 0, [], h, _ => by simp [dl] at h
  | false, 0, y, _, h0 => by
    refine ⟨Color.c1 :: Color.c1 :: y, by simp [stepI], ?_⟩
    simp only [List.mem_cons, not_or]; exact ⟨by decide, by decide, h0⟩
  | k, j + 1, e :: t, h, h0 => by
    have h0' : (0 : Color) ∉ t := fun h => h0 (by simp [h])
    obtain ⟨x, hx, hx0⟩ := stepI_pre k j t (by simp at h; omega) h0'
    refine ⟨e :: x, ?_, ?_⟩
    · cases k <;> simp [stepI, hx]
    · simp only [List.mem_cons, not_or]; exact ⟨fun h => h0 (by simp [h]), hx0⟩
  | k, j + 1, [], h, _ => by cases k <;> simp [dl] at h


/-! ### Reply scripts -/

theorem applyR_some : ∀ (R : List (Bool × ℕ)) (x y : List Color), applyR R x = some y →
    validR R x.length = true ∧ y.length = rlen R x.length ∧ x.sum = y.sum ∧
      ((0 : Color) ∉ x → (0 : Color) ∉ y)
  | [], x, y, h => by simp [applyR] at h; subst h; simp [validR, rlen]
  | (k, i) :: R, x, y, h => by
    simp only [applyR, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, hR⟩ := h
    obtain ⟨hlt, hlen⟩ := stepI_some_lt k i x z hz
    obtain ⟨hs1, hs2⟩ := stepI_sum k i x z hz
    obtain ⟨h1, h2, h3, h4⟩ := applyR_some R z y hR
    refine ⟨?_, ?_, hs1.trans h3, fun h0 => h4 (hs2 h0)⟩
    · simp only [validR, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt, by rw [← hlen]; simpa using h1⟩
    · simp only [rlen]; rw [← hlen]; simpa using h2

theorem applyR_prefix : ∀ (R : List (Bool × ℕ)) (a f : List Color), validR R a.length = true →
    applyR R (a ++ f) = (applyR R a).map (· ++ f)
  | [], a, f, _ => by simp [applyR]
  | (k, i) :: R, a, f, h => by
    simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [applyR]
    rw [stepI_prefix k i a f h.1]
    cases hs : stepI k i a with
    | none => simp
    | some z =>
      obtain ⟨_, hlen⟩ := stepI_some_lt k i a z hs
      simp only [Option.map_some, Option.bind_some]
      exact applyR_prefix R z f (by rw [show z.length = a.length - dl k by omega]; exact h.2)

theorem applyR_pre : ∀ (R : List (Bool × ℕ)) (L : ℕ) (y : List Color), validR R L = true →
    y.length = rlen R L → (0 : Color) ∉ y →
    ∃ x, x.length = L ∧ applyR R x = some y ∧ (0 : Color) ∉ x
  | [], L, y, _, hl, h0 => ⟨y, by simpa [rlen] using hl, by simp [applyR], h0⟩
  | (k, i) :: R, L, y, hv, hl, h0 => by
    simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨x', hx'l, hx', hx'0⟩ := applyR_pre R (L - dl k) y hv.2 (by simpa [rlen] using hl) h0
    have hdl : dl k ≤ 2 := by cases k <;> simp [dl]
    obtain ⟨x, hx, hx0⟩ := stepI_pre k i x' (by omega) hx'0
    obtain ⟨_, hlen⟩ := stepI_some_lt k i x x' hx
    refine ⟨x, by omega, ?_, hx0⟩
    simp only [applyR, hx, Option.bind_some, hx']

theorem runI_append : ∀ (R sc : List (Bool × ℕ)) (x : List Color),
    runI (R ++ sc) x = match applyR R x with
      | some y => runI sc y
      | none => false
  | [], sc, x => by simp [applyR]
  | (k, i) :: R, sc, x => by
    simp only [List.cons_append, runI, applyR]
    cases stepI k i x with
    | none => simp
    | some z => simp only [Option.bind_some]; exact runI_append R sc z

theorem tr_append_of {w f : List Color} (hw : (0 : Color) ∉ w) (hf : (0 : Color) ∉ f) (hs : (w ++ f).sum = 0) :
    Tr (w ++ f) := ⟨by simp [hw, hf], hs⟩

theorem tr_left {w f : List Color} (h : Tr (w ++ f)) : (0 : Color) ∉ w := fun h0 => h.1 (by simp [h0])
theorem tr_right {w f : List Color} (h : Tr (w ++ f)) : (0 : Color) ∉ f := fun h0 => h.1 (by simp [h0])

/-! ### Game positions and their meaning -/

/-- What a game position promises for the rest `sc` of a B-script on far length `n`:
either a `W1` coloring (window pattern in `P`), or an A-script all of whose colorings `a ++ f`
meet every goal set of `G a` with a B-coloring on the same far part `f`. -/
def Good (kA kB : ℕ) (P : List Color → Prop) (G : List Color → List (List (List Color)))
    (sc : List (Bool × ℕ)) (n : ℕ) : Prop :=
  (∃ w f, P w ∧ w.length = kB ∧ f.length = n ∧ Tr (w ++ f) ∧ runI sc (w ++ f) = true) ∨
  (∃ scA, (∃ κ, κ.length = kA + n ∧ Tr κ ∧ runI scA κ = true) ∧
    ∀ a f, a.length = kA → f.length = n → Tr (a ++ f) → runI scA (a ++ f) = true →
      ∀ gl ∈ G a, ∃ w ∈ gl, w.length = kB ∧ Tr (w ++ f) ∧ runI sc (w ++ f) = true)

/-- A step in the far part: the same position, the A side mirrors the step. -/
theorem good_far {kA kB : ℕ} {P : List Color → Prop} {G : List Color → List (List (List Color))}
    {sc : List (Bool × ℕ)} (k : Bool) (j n' : ℕ) (hj : j + 2 ≤ n' + dl k)
    (h : Good kA kB P G sc n') : Good kA kB P G ((k, kB + j) :: sc) (n' + dl k) := by
  rcases h with ⟨w, f'', hP, hw, hf, htr, hrun⟩ | ⟨scA, ⟨κ', hκl, hκtr, hκrun⟩, hA⟩
  · obtain ⟨f, hstep, hf0⟩ := stepI_pre k j f'' (by omega) (tr_right htr)
    obtain ⟨_, hfl⟩ := stepI_some_lt k j f f'' hstep
    have hs : stepI k (kB + j) (w ++ f) = some (w ++ f'') := by
      rw [← hw, stepI_suffix, hstep]; rfl
    refine Or.inl ⟨w, f, hP, hw, by omega, stepI_tr_back hs htr (by simp [tr_left htr, hf0]), ?_⟩
    simp only [runI, hs, hrun]
  · refine Or.inr ⟨(k, kA + j) :: scA, ?_, ?_⟩
    · have hsplit := List.take_append_drop kA κ'
      set a' := κ'.take kA
      set f'' := κ'.drop kA
      have ha'l : a'.length = kA := by simp [a']; omega
      have hf''l : f''.length = n' := by simp [f'']; omega
      rw [← hsplit] at hκtr hκrun
      obtain ⟨f, hstep, hf0⟩ := stepI_pre k j f'' (by omega) (tr_right hκtr)
      obtain ⟨_, hfl⟩ := stepI_some_lt k j f f'' hstep
      have hs : stepI k (kA + j) (a' ++ f) = some (a' ++ f'') := by
        rw [← ha'l, stepI_suffix, hstep]; rfl
      refine ⟨a' ++ f, by simp; omega, stepI_tr_back hs hκtr (by simp [tr_left hκtr, hf0]), ?_⟩
      simp only [runI, hs, hκrun]
    · intro a f hal hfl htr hrun gl hgl
      have hs := stepI_suffix k j a f
      rw [hal] at hs
      simp only [runI, hs] at hrun
      cases hf : stepI k j f with
      | none => simp [hf] at hrun
      | some f'' =>
        simp only [hf, Option.map_some] at hrun
        obtain ⟨_, hf''l⟩ := stepI_some_lt k j f f'' hf
        have hs' : stepI k (kA + j) (a ++ f) = some (a ++ f'') := by rw [← hal, stepI_suffix, hf]; rfl
        obtain ⟨w, hw, hwl, hwtr, hwrun⟩ :=
          hA a f'' hal (by omega) (stepI_tr hs' htr) hrun gl hgl
        have hsw : stepI k (kB + j) (w ++ f) = some (w ++ f'') := by rw [← hwl, stepI_suffix, hf]; rfl
        exact ⟨w, hw, hwl, stepI_tr_back hsw hwtr (by simp [tr_left hwtr, tr_right htr]),
          by simp only [runI, hsw, hwrun]⟩


/-- A-side colorability is pulled back through a reply script. -/
theorem colorable_pull {R : List (Bool × ℕ)} {kA kA' n : ℕ} {scA : List (Bool × ℕ)}
    (hv : validR R kA = true) (hk : kA' = rlen R kA)
    (h : ∃ κ, κ.length = kA' + n ∧ Tr κ ∧ runI scA κ = true) :
    ∃ κ, κ.length = kA + n ∧ Tr κ ∧ runI (R ++ scA) κ = true := by
  obtain ⟨κ', hl, htr, hrun⟩ := h
  have hsplit := List.take_append_drop kA' κ'
  set a' := κ'.take kA'
  set f := κ'.drop kA'
  have ha'l : a'.length = kA' := by simp [a']; omega
  rw [← hsplit] at htr hrun
  obtain ⟨a, hal, hR, ha0⟩ := applyR_pre R kA a' hv (by rw [ha'l, hk]) (tr_left htr)
  have hp := applyR_prefix R a f (by rw [hal]; exact hv)
  rw [hR] at hp
  obtain ⟨_, _, hsum, _⟩ := applyR_some R (a ++ f) (a' ++ f) (by simpa using hp)
  refine ⟨a ++ f, by simp [f]; omega, ⟨by simp [ha0, tr_right htr], hsum ▸ htr.2⟩, ?_⟩
  rw [runI_append, hp]; simpa using hrun

/-- A step inside the B window (`i + 1 < kB`), answered by the reply `R` on the A window. -/
theorem good_priv {kA kB kA' kB' : ℕ} {P P' : List Color → Prop}
    {G G' : List Color → List (List (List Color))} {sc : List (Bool × ℕ)} {n : ℕ}
    (k : Bool) (i : ℕ) (R : List (Bool × ℕ)) (hi : i + 1 < kB)
    (hP0 : ∀ w, P w → (0 : Color) ∉ w ∧ w.length = kB)
    (hG0 : ∀ a, ∀ gl ∈ G a, ∀ w ∈ gl, (0 : Color) ∉ w ∧ w.length = kB)
    (hv : validR R kA = true) (hkA : kA' = rlen R kA)
    (hPrel : ∀ w', P' w' → ∃ w, P w ∧ stepI k i w = some w')
    (hGrel : ∀ a, a.length = kA → (0 : Color) ∉ a → ∀ gl ∈ G a, ∀ a', applyR R a = some a' →
      ∃ gl' ∈ G' a', ∀ w' ∈ gl', ∃ w ∈ gl, stepI k i w = some w')
    (h : Good kA' kB' P' G' sc n) : Good kA kB P G ((k, i) :: sc) n := by
  rcases h with ⟨w', f, hP, _, hf, htr, hrun⟩ | ⟨scA, hcol, hA⟩
  · obtain ⟨w, hw, hs⟩ := hPrel w' hP
    obtain ⟨hw0, hwl⟩ := hP0 w hw
    have hs' : stepI k i (w ++ f) = some (w' ++ f) := by
      rw [stepI_prefix k i w f (by omega), hs]; rfl
    exact Or.inl ⟨w, f, hw, hwl, hf, stepI_tr_back hs' htr (by simp [hw0, tr_right htr]),
      by simp only [runI, hs', hrun]⟩
  · refine Or.inr ⟨R ++ scA, colorable_pull hv hkA hcol, ?_⟩
    intro a f hal hfl htr hrun gl hgl
    have hp := applyR_prefix R a f (by rw [hal]; exact hv)
    rw [runI_append, hp] at hrun
    cases hR : applyR R a with
    | none => simp [hR] at hrun
    | some a' =>
      simp only [hR, Option.map_some] at hrun
      obtain ⟨_, ha'l, _, _⟩ := applyR_some R a a' hR
      have hpa : applyR R (a ++ f) = some (a' ++ f) := by rw [hp, hR]; rfl
      obtain ⟨_, _, hsum, h0⟩ := applyR_some R (a ++ f) (a' ++ f) hpa
      have htr' : Tr (a' ++ f) := ⟨h0 htr.1, hsum ▸ htr.2⟩
      obtain ⟨gl', hgl', hlift⟩ := hGrel a hal (tr_left htr) gl hgl a' hR
      obtain ⟨w', hw', _, hw'tr, hw'run⟩ :=
        hA a' f (by rw [ha'l, hal, hkA]) hfl htr' hrun gl' hgl'
      obtain ⟨w, hw, hs⟩ := hlift w' hw'
      obtain ⟨hw0, hwl⟩ := hG0 a gl hgl w hw
      have hs' : stepI k i (w ++ f) = some (w' ++ f) := by
        rw [stepI_prefix k i w f (by omega), hs]; rfl
      exact ⟨w, hw, hwl, stepI_tr_back hs' hw'tr (by simp [hw0, tr_right htr]),
        by simp only [runI, hs', hw'run]⟩

/-- A step at the last window vertex (`i + 1 = kB`): the first far edge `e` joins both windows. -/
theorem good_anchor {kA kB kA' kB' : ℕ} {P P' : List Color → Prop}
    {G G' : List Color → List (List (List Color))} {sc : List (Bool × ℕ)} {n' : ℕ}
    (k : Bool) (i : ℕ) (R : List (Bool × ℕ)) (hi : i + 1 = kB)
    (hP0 : ∀ w, P w → (0 : Color) ∉ w ∧ w.length = kB)
    (hG0 : ∀ a, ∀ gl ∈ G a, ∀ w ∈ gl, (0 : Color) ∉ w ∧ w.length = kB)
    (hv : validR R (kA + 1) = true) (hkA : kA' = rlen R (kA + 1))
    (hPrel : ∀ w', P' w' → ∃ w e, P w ∧ e ≠ 0 ∧ stepI k i (w ++ [e]) = some w')
    (hGrel : ∀ a, a.length = kA → (0 : Color) ∉ a → ∀ e : Color, e ≠ 0 → ∀ gl ∈ G a, ∀ a', applyR R (a ++ [e]) = some a' →
      ∃ gl' ∈ G' a', ∀ w' ∈ gl', ∃ w ∈ gl, stepI k i (w ++ [e]) = some w')
    (h : Good kA' kB' P' G' sc n') : Good kA kB P G ((k, i) :: sc) (n' + 1) := by
  rcases h with ⟨w', f', hP, _, hf, htr, hrun⟩ | ⟨scA, hcol, hA⟩
  · obtain ⟨w, e, hw, he, hs⟩ := hPrel w' hP
    obtain ⟨hw0, hwl⟩ := hP0 w hw
    have hs' : stepI k i (w ++ e :: f') = some (w' ++ f') := by
      rw [show w ++ e :: f' = (w ++ [e]) ++ f' by simp, stepI_prefix k i _ f' (by simp; omega), hs]; rfl
    exact Or.inl ⟨w, e :: f', hw, hwl, by simp [hf],
      stepI_tr_back hs' htr (by simp [hw0, tr_right htr]; exact fun h => he h.symm),
      by simp only [runI, hs', hrun]⟩
  · refine Or.inr ⟨R ++ scA, ?_, ?_⟩
    · obtain ⟨κ, hl, htr, hrun⟩ := colorable_pull (n := n') hv hkA hcol
      exact ⟨κ, by omega, htr, hrun⟩
    intro a f hal hfl htr hrun gl hgl
    obtain ⟨e, f', rfl⟩ : ∃ e f', f = e :: f' := by
      cases f with
      | nil => simp at hfl
      | cons e f' => exact ⟨e, f', rfl⟩
    have he : e ≠ 0 := fun h => htr.1 (by simp [h])
    have ha0 : (0 : Color) ∉ a := tr_left htr
    rw [show a ++ e :: f' = (a ++ [e]) ++ f' by simp] at htr hrun
    have hp := applyR_prefix R (a ++ [e]) f' (by simp [hal]; exact hv)
    rw [runI_append, hp] at hrun
    cases hR : applyR R (a ++ [e]) with
    | none => simp [hR] at hrun
    | some a' =>
      simp only [hR, Option.map_some] at hrun
      obtain ⟨_, ha'l, _, _⟩ := applyR_some R (a ++ [e]) a' hR
      have hpa : applyR R ((a ++ [e]) ++ f') = some (a' ++ f') := by rw [hp, hR]; rfl
      obtain ⟨_, _, hsum, h0⟩ := applyR_some R _ _ hpa
      have htr' : Tr (a' ++ f') := ⟨h0 htr.1, hsum ▸ htr.2⟩
      obtain ⟨gl', hgl', hlift⟩ := hGrel a hal ha0 e he gl hgl a' hR
      obtain ⟨w', hw', _, hw'tr, hw'run⟩ :=
        hA a' f' (by rw [ha'l, hkA]; simp [hal]) (by simpa using hfl) htr' hrun gl' hgl'
      obtain ⟨w, hw, hs⟩ := hlift w' hw'
      obtain ⟨hw0, hwl⟩ := hG0 a gl hgl w hw
      have hs' : stepI k i (w ++ e :: f') = some (w' ++ f') := by
        rw [show w ++ e :: f' = (w ++ [e]) ++ f' by simp, stepI_prefix k i _ f' (by simp; omega), hs]; rfl
      exact ⟨w, hw, hwl, stepI_tr_back hs' hw'tr (by simp [hw0, tr_right hw'tr]; exact fun h => he h.symm),
        by simp only [runI, hs', hw'run]⟩


/-- A position whose window set `P` holds every window word: `W1` is reached directly. -/
theorem good_full {kA kB : ℕ} {P : List Color → Prop} {G : List Color → List (List (List Color))}
    {sc : List (Bool × ℕ)} {n : ℕ} (hP : ∀ w, w.length = kB → (0 : Color) ∉ w → P w)
    (h : ∃ κ, κ.length = kB + n ∧ Tr κ ∧ runI sc κ = true) : Good kA kB P G sc n := by
  obtain ⟨κ, hl, htr, hrun⟩ := h
  have hsplit := List.take_append_drop kB κ
  refine Or.inl ⟨κ.take kB, κ.drop kB, hP _ (by simp; omega) (tr_left (hsplit ▸ htr)),
    by simp; omega, by simp; omega, by rw [hsplit]; exact htr, by rw [hsplit]; exact hrun⟩

/-! ### Certificates -/

def nzs : List Color := [.c1, .c2, .c3]

def wl : ℕ → List (List Color)
  | 0 => [[]]
  | k + 1 => nzs.flatMap fun c => (wl k).map (c :: ·)

theorem mem_wl : ∀ (k : ℕ) (w : List Color), w.length = k → (0 : Color) ∉ w → w ∈ wl k
  | 0, [], _, _ => by simp [wl]
  | k + 1, c :: t, hl, h0 => by
    simp only [wl, List.mem_flatMap, List.mem_map]
    refine ⟨c, ?_, t, mem_wl k t (by simpa using hl) (fun h => h0 (by simp [h])), rfl⟩
    have hc : c ≠ 0 := fun h => h0 (by simp [h])
    revert hc; cases c <;> simp [nzs]
  | 0, _ :: _, hl, _ => by simp at hl
  | _ + 1, [], hl, _ => by simp at hl

theorem wl_spec : ∀ (k : ℕ) (w : List Color), w ∈ wl k → w.length = k ∧ (0 : Color) ∉ w
  | 0, w, h => by simp [wl] at h; subst h; simp
  | k + 1, w, h => by
    simp only [wl, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, t, ht, rfl⟩ := h
    obtain ⟨h1, h2⟩ := wl_spec k t ht
    refine ⟨by simp [h1], ?_⟩
    simp only [List.mem_cons, not_or]
    exact ⟨by revert hc; cases c <;> simp [nzs], h2⟩

structure GSt where
  kA : ℕ
  kB : ℕ
  P : List (List Color)
  G : List (List Color × List (List (List Color)))
  term : List (ℕ × List (Bool × ℕ))
  edges : List ((Bool × ℕ) × (List (Bool × ℕ) × ℕ))

def Gf (s : GSt) (a : List Color) : List (List (List Color)) :=
  match s.G.find? (fun p => decide (p.1 = a)) with
  | some p => p.2
  | none => []

theorem Gf_mem {s : GSt} {a : List Color} {gl : List (List Color)} (h : gl ∈ Gf s a) :
    ∃ p ∈ s.G, gl ∈ p.2 := by
  unfold Gf at h
  split at h
  · rename_i p hp; exact ⟨p, List.mem_of_find?_eq_some hp, h⟩
  · simp at h

def okWord (k : ℕ) (w : List Color) : Bool := decide (w.length = k) && w.all (fun c => decide (c ≠ 0))

theorem okWord_spec {k : ℕ} {w : List Color} (h : okWord k w = true) : (0 : Color) ∉ w ∧ w.length = k := by
  simp only [okWord, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨fun h0 => h.2 0 h0 rfl, h.1⟩

def stShape (s : GSt) : Bool :=
  s.P.all (okWord s.kB) && s.G.all (fun p => p.2.all (fun gl => gl.all (okWord s.kB)))

def fullB (s : GSt) : Bool := (wl s.kB).all (fun w => decide (w ∈ s.P))

def lookupT (s : GSt) (n : ℕ) : Option (List (Bool × ℕ)) :=
  (s.term.find? (fun p => decide (p.1 = n))).map (·.2)

def termOK (s : GSt) (n : ℕ) : Bool :=
  decide (3 < s.kB + n) || decide (s.kB + n = 1) ||
  s.P.any (fun w => (wl n).any (fun f => decide ((w ++ f).sum = 0))) ||
  (match lookupT s n with
   | some scA =>
     (wl (s.kA + n)).any (fun κ => decide (κ.sum = 0) && runI scA κ) &&
     (wl s.kA).all (fun a => (wl n).all (fun f =>
       !(decide ((a ++ f).sum = 0) && runI scA (a ++ f)) ||
       (Gf s a).all (fun gl => gl.any (fun w => decide ((w ++ f).sum = 0)))))
   | none => false)

def lookupE (s : GSt) (k : Bool) (i : ℕ) : Option (List (Bool × ℕ) × ℕ) :=
  (s.edges.find? (fun p => decide (p.1 = (k, i)))).map (·.2)

def edgeOK (s t : GSt) (k : Bool) (i : ℕ) (R : List (Bool × ℕ)) : Bool :=
  if i + 1 < s.kB then
    validR R s.kA && decide (t.kA = rlen R s.kA) && decide (t.kB + dl k = s.kB) &&
    t.P.all (fun w' => s.P.any (fun w => decide (stepI k i w = some w'))) &&
    (wl s.kA).all (fun a => match applyR R a with
      | none => true
      | some a' => (Gf s a).all (fun gl => (Gf t a').any (fun gl' =>
          gl'.all (fun w' => gl.any (fun w => decide (stepI k i w = some w'))))))
  else
    decide (i + 1 = s.kB) && validR R (s.kA + 1) && decide (t.kA = rlen R (s.kA + 1)) &&
    decide (t.kB + dl k = s.kB + 1) &&
    t.P.all (fun w' => s.P.any (fun w => nzs.any (fun e => decide (stepI k i (w ++ [e]) = some w')))) &&
    (wl s.kA).all (fun a => nzs.all (fun e => match applyR R (a ++ [e]) with
      | none => true
      | some a' => (Gf s a).all (fun gl => (Gf t a').any (fun gl' =>
          gl'.all (fun w' => gl.any (fun w => decide (stepI k i (w ++ [e]) = some w')))))))

def movesOK (cert : List GSt) (s : GSt) : Bool :=
  (List.range s.kB).all (fun i => [true, false].all (fun k =>
    match lookupE s k i with
    | some (R, idx) =>
      match cert[idx]? with
      | some t => edgeOK s t k i R
      | none => false
    | none => false))

def stOK (cert : List GSt) (s : GSt) : Bool :=
  stShape s && (fullB s || ((List.range 4).all (termOK s) && movesOK cert s))

def certOK (cert : List GSt) : Bool := cert.all (stOK cert)


/-! ### Soundness of a checked certificate -/

theorem shape_P {s : GSt} (h : stShape s = true) : ∀ w, w ∈ s.P → (0 : Color) ∉ w ∧ w.length = s.kB := by
  intro w hw
  simp only [stShape, Bool.and_eq_true, List.all_eq_true] at h
  exact okWord_spec (h.1 w hw)

theorem shape_G {s : GSt} (h : stShape s = true) :
    ∀ a, ∀ gl ∈ Gf s a, ∀ w ∈ gl, (0 : Color) ∉ w ∧ w.length = s.kB := by
  intro a gl hgl w hw
  obtain ⟨p, hp, hgl'⟩ := Gf_mem hgl
  simp only [stShape, Bool.and_eq_true, List.all_eq_true] at h
  exact okWord_spec (h.2 p hp gl hgl' w hw)

theorem sum_zero_single : ∀ c : Color, [c].sum = 0 → c = 0 := by decide

theorem good_term {s : GSt} (hsh : stShape s = true) {n : ℕ} (hn : 3 < s.kB + n ∨ s.kB + n = 1 → False)
    (h : termOK s n = true) : Good s.kA s.kB (· ∈ s.P) (Gf s) [] n := by
  have hn3 : s.kB + n ≤ 3 := by by_contra h'; exact hn (Or.inl (by omega))
  simp only [termOK, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact absurd (Or.inl h) hn
  · exact absurd (Or.inr h) hn
  · simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, f, hf, hs⟩ := h
    obtain ⟨hw0, hwl⟩ := shape_P hsh w hw
    obtain ⟨hfl, hf0⟩ := wl_spec n f hf
    exact Or.inl ⟨w, f, hw, hwl, hfl, tr_append_of hw0 hf0 hs, by simp [runI]; omega⟩
  · split at h
    · rename_i scA _
      simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨κ, hκ, hκs, hκr⟩, hall⟩ := h
      obtain ⟨hκl, hκ0⟩ := wl_spec _ κ hκ
      refine Or.inr ⟨scA, ⟨κ, hκl, ⟨hκ0, hκs⟩, hκr⟩, ?_⟩
      intro a f hal hfl htr hrun gl hgl
      have := hall a (mem_wl _ a hal (tr_left htr)) f (mem_wl _ f hfl (tr_right htr))
      rcases this with h1 | h1
      · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1
        rcases h1 with h1 | h1
        · exact absurd htr.2 h1
        · simp [hrun] at h1
      · obtain ⟨w, hw, hs⟩ := h1 gl hgl
        obtain ⟨hw0, hwl⟩ := shape_G hsh a gl hgl w hw
        exact ⟨w, hw, hwl, tr_append_of hw0 (tr_right htr) hs, by simp [runI]; omega⟩
    · simp at h

theorem cert_sound (cert : List GSt) (hc : certOK cert = true) :
    ∀ (sc : List (Bool × ℕ)) (s : GSt), s ∈ cert → ∀ n,
      (∃ κ, κ.length = s.kB + n ∧ Tr κ ∧ runI sc κ = true) →
      Good s.kA s.kB (· ∈ s.P) (Gf s) sc n := by
  intro sc
  induction sc with
  | nil =>
    intro s hs n hcol
    have hst := List.all_eq_true.mp hc s hs
    simp only [stOK, Bool.and_eq_true, Bool.or_eq_true] at hst
    obtain ⟨hsh, hfull | ⟨hterm, _⟩⟩ := hst
    · refine good_full (fun w hl h0 => ?_) hcol
      simp only [fullB, List.all_eq_true, decide_eq_true_eq] at hfull
      exact hfull w (mem_wl _ w hl h0)
    · obtain ⟨κ, hl, htr, hrun⟩ := hcol
      have hle : κ.length ≤ 3 := by simpa [runI] using hrun
      refine good_term hsh ?_ (List.all_eq_true.mp hterm n (List.mem_range.mpr (by omega)))
      rintro (h | h)
      · omega
      · obtain ⟨c, rfl⟩ : ∃ c, κ = [c] := by
          match κ, hl with
          | [c], _ => exact ⟨c, rfl⟩
          | [], h' => simp at h'; omega
          | _ :: _ :: _, h' => simp at h'; omega
        exact htr.1 (by simp [sum_zero_single c htr.2])
  | cons st sc ih =>
    obtain ⟨k, i⟩ := st
    intro s hs n hcol
    have hst := List.all_eq_true.mp hc s hs
    simp only [stOK, Bool.and_eq_true, Bool.or_eq_true] at hst
    obtain ⟨hsh, hfull | ⟨_, hmoves⟩⟩ := hst
    · refine good_full (fun w hl h0 => ?_) hcol
      simp only [fullB, List.all_eq_true, decide_eq_true_eq] at hfull
      exact hfull w (mem_wl _ w hl h0)
    obtain ⟨κ, hl, htr, hrun⟩ := hcol
    simp only [runI] at hrun
    cases hstep : stepI k i κ with
    | none => simp [hstep] at hrun
    | some κ' =>
      simp only [hstep] at hrun
      obtain ⟨hlt, hlen⟩ := stepI_some_lt k i κ κ' hstep
      have htr' := stepI_tr hstep htr
      by_cases hik : i < s.kB
      · have hm := List.all_eq_true.mp hmoves i (List.mem_range.mpr hik)
        have hm' := List.all_eq_true.mp hm k (by cases k <;> simp)
        cases hE : lookupE s k i with
        | none => simp [hE] at hm'
        | some Ri =>
          obtain ⟨R, idx⟩ := Ri
          simp only [hE] at hm'
          cases hT : cert[idx]? with
          | none => simp [hT] at hm'
          | some t =>
            simp only [hT] at hm'
            have ht : t ∈ cert := List.mem_of_getElem? hT
            unfold edgeOK at hm'
            split at hm'
            · rename_i hpriv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hm'
              obtain ⟨⟨⟨⟨hv, hkA⟩, hkB⟩, hPr⟩, hGr⟩ := hm'
              have ih' := ih t ht n ⟨κ', by omega, htr', hrun⟩
              refine good_priv k i R hpriv (shape_P hsh) (shape_G hsh) hv hkA ?_ ?_ ih'
              · intro w' hw'; exact hPr w' hw'
              · intro a hal ha0 gl hgl a' hR
                have := hGr a (mem_wl _ a hal ha0)
                rw [hR] at this
                simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at this
                exact this gl hgl
            · rename_i hpriv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hm'
              obtain ⟨⟨⟨⟨⟨hi1, hv⟩, hkA⟩, hkB⟩, hPr⟩, hGr⟩ := hm'
              obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
              have ih' := ih t ht n' ⟨κ', by omega, htr', hrun⟩
              refine good_anchor k i R hi1 (shape_P hsh) (shape_G hsh) hv hkA ?_ ?_ ih'
              · intro w' hw'
                obtain ⟨w, hw, e, he, hs⟩ := hPr w' hw'
                refine ⟨w, e, hw, ?_, hs⟩
                simp only [nzs, List.mem_cons, List.not_mem_nil] at he
                rcases he with rfl | rfl | rfl | h <;> first | decide | exact h.elim
              · intro a hal ha0 e he gl hgl a' hR
                have hen : e ∈ nzs := by revert he; cases e <;> simp [nzs]
                have := hGr a (mem_wl _ a hal ha0) e hen
                rw [hR] at this
                simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at this
                exact this gl hgl
      · -- far step
        obtain ⟨j, rfl⟩ : ∃ j, i = s.kB + j := ⟨i - s.kB, by omega⟩
        have hdl : dl k ≤ 2 := by cases k <;> simp [dl]
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + dl k := ⟨n - dl k, by omega⟩
        have ih' := ih s hs n' ⟨κ', by omega, htr', hrun⟩
        exact good_far k j n' (by omega) ih'

end Stromquist
end FourColor
