import FourColorGeometry.StromquistGame

/-!
# Stromquist's Theorem 4 for rotation scripts: the two-sided game

`StromquistGame` treats scripts that keep ring vertex 0, with the window at the start of the
trace.  Here the protected vertex may sit anywhere: in the far part (`layA`: the window is in the
middle of the trace) or inside the window (`layB`: the window wraps around the trace).  The A side
uses scripts with rotations (`runA`), its trace is always `a ++ g`.
-/

namespace FourColor
namespace Stromquist

open Color ValencyLowering

/-- A-side scripts: indexed steps and rotations. -/
def runA : List ((Bool × ℕ) ⊕ ℕ) → List Color → Bool
  | [], κ => decide (κ.length ≤ 3)
  | .inl (k, i) :: sc, κ =>
    match stepI k i κ with
    | some κ' => runA sc κ'
    | none => false
  | .inr r :: sc, κ => runA sc (κ.rotate r)

theorem runA_steps : ∀ (R : List (Bool × ℕ)) (sc : List ((Bool × ℕ) ⊕ ℕ)) (x : List Color),
    runA (R.map .inl ++ sc) x = match applyR R x with
      | some y => runA sc y
      | none => false
  | [], sc, x => by simp [applyR]
  | (k, i) :: R, sc, x => by
    simp only [List.map_cons, List.cons_append, runA, applyR]
    cases stepI k i x with
    | none => simp
    | some z => simp only [Option.bind_some]; exact runA_steps R sc z

theorem tr_rotate {κ : List Color} (r : ℕ) (h : Tr κ) : Tr (κ.rotate r) :=
  ⟨fun h0 => h.1 (List.mem_rotate.mp h0), by rw [(List.rotate_perm κ r).sum_eq]; exact h.2⟩

theorem tr_perm {x y : List Color} (hp : x.Perm y) (h : Tr x) : Tr y :=
  ⟨fun h0 => h.1 (hp.symm.subset h0), by rw [← hp.sum_eq]; exact h.2⟩

/-- Meaning of a game position for a B-script `sc`, with the B-trace laid out as `lay w g`
(window word `w`, far word `g`) and the A-trace as `a ++ g`. -/
def GoodL (lay : List Color → List Color → List Color) (kA kB : ℕ) (P : List Color → Prop)
    (G : List Color → List (List (List Color))) (sc : List (Bool × ℕ)) (n : ℕ) : Prop :=
  (∃ w g, P w ∧ w.length = kB ∧ g.length = n ∧ Tr (w ++ g) ∧ runI sc (lay w g) = true) ∨
  (∃ scA, (∃ κ, κ.length = kA + n ∧ Tr κ ∧ runA scA κ = true) ∧
    ∀ a g, a.length = kA → g.length = n → Tr (a ++ g) → runA scA (a ++ g) = true →
      ∀ gl ∈ G a, ∃ w ∈ gl, w.length = kB ∧ Tr (w ++ g) ∧ runI sc (lay w g) = true)

/-- Colorability pulled back through a reply on the first `kA` edges. -/
theorem cpull {R : List (Bool × ℕ)} {kA kA' n : ℕ} {scA : List ((Bool × ℕ) ⊕ ℕ)}
    (hv : validR R kA = true) (hk : kA' = rlen R kA)
    (h : ∃ κ, κ.length = kA' + n ∧ Tr κ ∧ runA scA κ = true) :
    ∃ κ, κ.length = kA + n ∧ Tr κ ∧ runA (R.map .inl ++ scA) κ = true := by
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
  rw [runA_steps, hp]; simpa using hrun

/-- Colorability pulled back through a rotation that brings the last edge to the front. -/
theorem cpull_rot {L : ℕ} {scA : List ((Bool × ℕ) ⊕ ℕ)}
    (h : ∃ κ, κ.length = L + 1 ∧ Tr κ ∧ runA scA κ = true) :
    ∃ κ, κ.length = L + 1 ∧ Tr κ ∧ runA (.inr L :: scA) κ = true := by
  obtain ⟨κ, hl, htr, hrun⟩ := h
  refine ⟨κ.rotate 1, by simp [hl], tr_rotate 1 htr, ?_⟩
  simp only [runA, List.rotate_rotate]
  rw [show 1 + L = κ.length by omega, List.rotate_length]; exact hrun

/-- The A side follows a reply on its window; returns the new window. -/
theorem a_reply {R : List (Bool × ℕ)} {scA : List ((Bool × ℕ) ⊕ ℕ)} {b g : List Color} {kA kA' : ℕ}
    (hbl : b.length = kA) (hv : validR R kA = true) (hk : kA' = rlen R kA)
    (htr : Tr (b ++ g)) (hrun : runA (R.map .inl ++ scA) (b ++ g) = true) :
    ∃ a', applyR R b = some a' ∧ a'.length = kA' ∧ Tr (a' ++ g) ∧ runA scA (a' ++ g) = true := by
  subst hbl
  have hp := applyR_prefix R b g hv
  rw [runA_steps, hp] at hrun
  cases hR : applyR R b with
  | none => simp [hR] at hrun
  | some a' =>
    simp only [hR, Option.map_some] at hrun
    obtain ⟨_, ha'l, _, _⟩ := applyR_some R b a' hR
    have hpa : applyR R (b ++ g) = some (a' ++ g) := by rw [hp, hR]; rfl
    obtain ⟨_, _, hsum, h0⟩ := applyR_some R (b ++ g) (a' ++ g) hpa
    exact ⟨a', rfl, by rw [ha'l, hk], ⟨h0 htr.1, hsum ▸ htr.2⟩, hrun⟩

theorem sum_step {k : Bool} {j : ℕ} {x y : List Color} (h : stepI k j x = some y) : x.sum = y.sum :=
  (stepI_sum k j x y h).1

/-- Window step (possibly after a fixed rearrangement `φ` of the window word). -/
theorem goodL_priv {lay lay' : List Color → List Color → List Color} {kA kB kA' kB' : ℕ}
    {P P' : List Color → Prop} {G G' : List Color → List (List (List Color))}
    {sc : List (Bool × ℕ)} {n : ℕ} (φ : List Color → List Color)
    (hφ : ∀ w, (φ w).Perm w)
    (k : Bool) (i j : ℕ) (R : List (Bool × ℕ))
    (hB : ∀ w g, w.length = kB → g.length = n →
      stepI k i (lay w g) = (stepI k j (φ w)).map (fun w' => lay' w' g))
    (hP0 : ∀ w, P w → (0 : Color) ∉ w ∧ w.length = kB)
    (hG0 : ∀ a, ∀ gl ∈ G a, ∀ w ∈ gl, (0 : Color) ∉ w ∧ w.length = kB)
    (hv : validR R kA = true) (hkA : kA' = rlen R kA)
    (hPrel : ∀ w', P' w' → ∃ w, P w ∧ stepI k j (φ w) = some w')
    (hGrel : ∀ a g, a.length = kA → g.length = n → Tr (a ++ g) → ∀ gl ∈ G a, ∀ a',
      applyR R a = some a' → ∃ gl' ∈ G' a', ∀ w' ∈ gl', ∃ w ∈ gl, stepI k j (φ w) = some w')
    (h : GoodL lay' kA' kB' P' G' sc n) : GoodL lay kA kB P G ((k, i) :: sc) n := by
  have key : ∀ w w' g, (0 : Color) ∉ w → w.length = kB → g.length = n → stepI k j (φ w) = some w' →
      Tr (w' ++ g) → runI sc (lay' w' g) = true →
      Tr (w ++ g) ∧ runI ((k, i) :: sc) (lay w g) = true := by
    intro w w' g hw0 hwl hgl hs htr hrun
    refine ⟨⟨by simp [hw0, tr_right htr], ?_⟩, by simp only [runI, hB w g hwl hgl, hs, Option.map_some, hrun]⟩
    have := htr.2
    simp only [List.sum_append] at this ⊢
    rw [← (hφ w).sum_eq, sum_step hs]; exact this
  rcases h with ⟨w', g, hP, _, hg, htr, hrun⟩ | ⟨scA, hcol, hA⟩
  · obtain ⟨w, hw, hs⟩ := hPrel w' hP
    obtain ⟨hw0, hwl⟩ := hP0 w hw
    obtain ⟨h1, h2⟩ := key w w' g hw0 hwl hg hs htr hrun
    exact Or.inl ⟨w, g, hw, hwl, hg, h1, h2⟩
  · refine Or.inr ⟨R.map .inl ++ scA, cpull hv hkA hcol, ?_⟩
    intro a g hal hgl htr hrun gl hgl'
    obtain ⟨a', hR, ha'l, htr', hrun'⟩ := a_reply hal hv hkA htr hrun
    obtain ⟨gl', hgl'', hlift⟩ := hGrel a g hal hgl htr gl hgl' a' hR
    obtain ⟨w', hw', _, hw'tr, hw'run⟩ := hA a' g ha'l hgl htr' hrun' gl' hgl''
    obtain ⟨w, hw, hs⟩ := hlift w' hw'
    obtain ⟨hw0, hwl⟩ := hG0 a gl hgl' w hw
    obtain ⟨h1, h2⟩ := key w w' g hw0 hwl hgl hs hw'tr hw'run
    exact ⟨w, hw, hwl, h1, h2⟩


theorem color_sum_comm3 (a b c : Color) : a + b + c = c + a + b := by
  revert a b c; decide

/-- Right anchor: the first far edge `e` joins the window at its end. -/
theorem goodL_ranchor {lay lay' : List Color → List Color → List Color} {kA kB kA' kB' : ℕ}
    {P P' : List Color → Prop} {G G' : List Color → List (List (List Color))}
    {sc : List (Bool × ℕ)} {n' : ℕ} (k : Bool) (i j : ℕ) (R : List (Bool × ℕ))
    (hB : ∀ w e g', w.length = kB → g'.length = n' →
      stepI k i (lay w (e :: g')) = (stepI k j (w ++ [e])).map (fun w' => lay' w' g'))
    (hP0 : ∀ w, P w → (0 : Color) ∉ w ∧ w.length = kB)
    (hG0 : ∀ a, ∀ gl ∈ G a, ∀ w ∈ gl, (0 : Color) ∉ w ∧ w.length = kB)
    (hv : validR R (kA + 1) = true) (hkA : kA' = rlen R (kA + 1))
    (hPrel : ∀ w', P' w' → ∃ w e, P w ∧ e ≠ 0 ∧ stepI k j (w ++ [e]) = some w')
    (hGrel : ∀ a, a.length = kA → (0 : Color) ∉ a → ∀ e : Color, e ≠ 0 → ∀ gl ∈ G a, ∀ a',
      applyR R (a ++ [e]) = some a' →
      ∃ gl' ∈ G' a', ∀ w' ∈ gl', ∃ w ∈ gl, stepI k j (w ++ [e]) = some w')
    (h : GoodL lay' kA' kB' P' G' sc n') : GoodL lay kA kB P G ((k, i) :: sc) (n' + 1) := by
  have key : ∀ w w' e g', (0 : Color) ∉ w → e ≠ 0 → w.length = kB → g'.length = n' →
      stepI k j (w ++ [e]) = some w' → Tr (w' ++ g') → runI sc (lay' w' g') = true →
      Tr (w ++ e :: g') ∧ runI ((k, i) :: sc) (lay w (e :: g')) = true := by
    intro w w' e g' hw0 he hwl hgl hs htr hrun
    refine ⟨⟨?_, ?_⟩, by simp only [runI, hB w e g' hwl hgl, hs, Option.map_some, hrun]⟩
    · simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hw0, fun h => he h.symm, tr_right htr⟩
    · have h1 := htr.2
      have h2 := sum_step hs
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h1 h2 ⊢
      rw [← add_assoc, h2]; exact h1
  rcases h with ⟨w', g', hP, _, hg, htr, hrun⟩ | ⟨scA, hcol, hA⟩
  · obtain ⟨w, e, hw, he, hs⟩ := hPrel w' hP
    obtain ⟨hw0, hwl⟩ := hP0 w hw
    obtain ⟨h1, h2⟩ := key w w' e g' hw0 he hwl hg hs htr hrun
    exact Or.inl ⟨w, e :: g', hw, hwl, by simp [hg], h1, h2⟩
  · refine Or.inr ⟨R.map .inl ++ scA, ?_, ?_⟩
    · obtain ⟨κ, hl, htr, hrun⟩ := cpull (n := n') hv hkA hcol
      exact ⟨κ, by omega, htr, hrun⟩
    intro a g hal hgl htr hrun gl hgl'
    obtain ⟨e, g', rfl⟩ : ∃ e g', g = e :: g' := by
      cases g with
      | nil => simp at hgl
      | cons e g' => exact ⟨e, g', rfl⟩
    have he : e ≠ 0 := fun h => htr.1 (by simp [h])
    have ha0 : (0 : Color) ∉ a := tr_left htr
    rw [show a ++ e :: g' = (a ++ [e]) ++ g' by simp] at htr hrun
    obtain ⟨a', hR, ha'l, htr', hrun'⟩ :=
      a_reply (b := a ++ [e]) (by simp [hal]) hv hkA htr hrun
    obtain ⟨gl', hgl'', hlift⟩ := hGrel a hal ha0 e he gl hgl' a' hR
    obtain ⟨w', hw', _, hw'tr, hw'run⟩ := hA a' g' ha'l (by simpa using hgl) htr' hrun' gl' hgl''
    obtain ⟨w, hw, hs⟩ := hlift w' hw'
    obtain ⟨hw0, hwl⟩ := hG0 a gl hgl' w hw
    obtain ⟨h1, h2⟩ := key w w' e g' hw0 he hwl (by simpa using hgl) hs hw'tr hw'run
    exact ⟨w, hw, hwl, h1, h2⟩

theorem rot_last (x : List Color) (e : Color) : (x ++ [e]).rotate x.length = e :: x := by
  rw [List.rotate_append_length_eq]; rfl

/-- Left anchor: the last far edge `e` joins the window at its start; the A side rotates. -/
theorem goodL_lanchor {lay lay' : List Color → List Color → List Color} {kA kB kA' kB' : ℕ}
    {P P' : List Color → Prop} {G G' : List Color → List (List (List Color))}
    {sc : List (Bool × ℕ)} {n' : ℕ} (k : Bool) (i : ℕ) (R : List (Bool × ℕ))
    (hB : ∀ w e g', w.length = kB → g'.length = n' →
      stepI k i (lay w (g' ++ [e])) = (stepI k 0 (e :: w)).map (fun w' => lay' w' g'))
    (hP0 : ∀ w, P w → (0 : Color) ∉ w ∧ w.length = kB)
    (hG0 : ∀ a, ∀ gl ∈ G a, ∀ w ∈ gl, (0 : Color) ∉ w ∧ w.length = kB)
    (hv : validR R (kA + 1) = true) (hkA : kA' = rlen R (kA + 1))
    (hPrel : ∀ w', P' w' → ∃ w e, P w ∧ e ≠ 0 ∧ stepI k 0 (e :: w) = some w')
    (hGrel : ∀ a, a.length = kA → (0 : Color) ∉ a → ∀ e : Color, e ≠ 0 → ∀ gl ∈ G a, ∀ a',
      applyR R (e :: a) = some a' →
      ∃ gl' ∈ G' a', ∀ w' ∈ gl', ∃ w ∈ gl, stepI k 0 (e :: w) = some w')
    (h : GoodL lay' kA' kB' P' G' sc n') : GoodL lay kA kB P G ((k, i) :: sc) (n' + 1) := by
  have key : ∀ w w' e g', (0 : Color) ∉ w → e ≠ 0 → w.length = kB → g'.length = n' →
      stepI k 0 (e :: w) = some w' → Tr (w' ++ g') → runI sc (lay' w' g') = true →
      Tr (w ++ (g' ++ [e])) ∧ runI ((k, i) :: sc) (lay w (g' ++ [e])) = true := by
    intro w w' e g' hw0 he hwl hgl hs htr hrun
    refine ⟨⟨?_, ?_⟩, by simp only [runI, hB w e g' hwl hgl, hs, Option.map_some, hrun]⟩
    · simp only [List.mem_append, List.mem_cons, not_or, List.not_mem_nil, or_false]
      exact ⟨hw0, tr_right htr, fun h => he h.symm⟩
    · have h1 := htr.2
      have h2 := sum_step hs
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h1 h2 ⊢
      rw [← add_assoc, color_sum_comm3, h2]; exact h1
  rcases h with ⟨w', g', hP, _, hg, htr, hrun⟩ | ⟨scA, hcol, hA⟩
  · obtain ⟨w, e, hw, he, hs⟩ := hPrel w' hP
    obtain ⟨hw0, hwl⟩ := hP0 w hw
    obtain ⟨h1, h2⟩ := key w w' e g' hw0 he hwl hg hs htr hrun
    exact Or.inl ⟨w, g' ++ [e], hw, hwl, by simp [hg], h1, h2⟩
  · refine Or.inr ⟨.inr (kA + n') :: (R.map .inl ++ scA), ?_, ?_⟩
    · obtain ⟨κ, hl, htr, hrun⟩ := cpull (n := n') hv hkA hcol
      exact cpull_rot (L := kA + n') ⟨κ, by omega, htr, hrun⟩
    intro a g hal hgl htr hrun gl hgl'
    obtain ⟨g', e, rfl⟩ : ∃ g' e, g = g' ++ [e] := by
      rcases List.eq_nil_or_concat g with rfl | ⟨g', e, rfl⟩
      · simp at hgl
      · exact ⟨g', e, by simp⟩
    have hg'l : g'.length = n' := by simpa using hgl
    have he : e ≠ 0 := fun h => htr.1 (by simp [h])
    have ha0 : (0 : Color) ∉ a := tr_left htr
    have hrot : (a ++ (g' ++ [e])).rotate (kA + n') = (e :: a) ++ g' := by
      rw [← List.append_assoc, show kA + n' = (a ++ g').length by simp [hal, hg'l], rot_last]; rfl
    simp only [runA] at hrun
    rw [hrot] at hrun
    have htr2 : Tr ((e :: a) ++ g') := hrot ▸ tr_rotate (kA + n') htr
    obtain ⟨a', hR, ha'l, htr', hrun'⟩ := a_reply (b := e :: a) (by simp [hal]) hv hkA htr2 hrun
    obtain ⟨gl', hgl'', hlift⟩ := hGrel a hal ha0 e he gl hgl' a' hR
    obtain ⟨w', hw', _, hw'tr, hw'run⟩ := hA a' g' ha'l hg'l htr' hrun' gl' hgl''
    obtain ⟨w, hw, hs⟩ := hlift w' hw'
    obtain ⟨hw0, hwl⟩ := hG0 a gl hgl' w hw
    obtain ⟨h1, h2⟩ := key w w' e g' hw0 he hwl hg'l hs hw'tr hw'run
    exact ⟨w, hw, hwl, h1, h2⟩


theorem color_comm3' : ∀ a b c : Color, a + (b + c) = c + a + b := by decide

/-- Double anchor (empty window): the window vertex itself is removed. -/
theorem goodL_double {lay lay' : List Color → List Color → List Color} {kA kA' kB' : ℕ}
    {P P' : List Color → Prop} {G G' : List Color → List (List (List Color))}
    {sc : List (Bool × ℕ)} {n' : ℕ} (k : Bool) (i : ℕ) (R : List (Bool × ℕ))
    (hB : ∀ eL eR g', g'.length = n' →
      stepI k i (lay [] (eR :: (g' ++ [eL]))) = (stepI k 0 [eL, eR]).map (fun w' => lay' w' g'))
    (hv : validR R (kA + 2) = true) (hkA : kA' = rlen R (kA + 2))
    (hPrel : ∀ w', P' w' → P [] ∧ ∃ eL eR : Color, eL ≠ 0 ∧ eR ≠ 0 ∧ stepI k 0 [eL, eR] = some w')
    (hGrel : ∀ a, a.length = kA → (0 : Color) ∉ a → ∀ eL eR : Color, eL ≠ 0 → eR ≠ 0 → ∀ gl ∈ G a,
      ∀ a', applyR R (eL :: (a ++ [eR])) = some a' →
      ∃ gl' ∈ G' a', ∀ w' ∈ gl', [] ∈ gl ∧ stepI k 0 [eL, eR] = some w')
    (h : GoodL lay' kA' kB' P' G' sc n') : GoodL lay kA 0 P G ((k, i) :: sc) (n' + 2) := by
  have key : ∀ w' eL eR g', eL ≠ 0 → eR ≠ 0 → g'.length = n' →
      stepI k 0 [eL, eR] = some w' → Tr (w' ++ g') → runI sc (lay' w' g') = true →
      Tr ([] ++ (eR :: (g' ++ [eL]))) ∧ runI ((k, i) :: sc) (lay [] (eR :: (g' ++ [eL]))) = true := by
    intro w' eL eR g' hL hR hgl hs htr hrun
    refine ⟨⟨?_, ?_⟩, by simp only [runI, hB eL eR g' hgl, hs, Option.map_some, hrun]⟩
    · simp only [List.nil_append, List.mem_cons, List.mem_append, not_or, List.not_mem_nil, or_false]
      exact ⟨fun h => hR h.symm, tr_right htr, fun h => hL h.symm⟩
    · have h1 := htr.2
      have h2 := sum_step hs
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.nil_append] at h1 h2 ⊢
      rw [← h2] at h1; rw [← h1]; exact color_comm3' eR g'.sum eL
  rcases h with ⟨w', g', hP, _, hg, htr, hrun⟩ | ⟨scA, hcol, hA⟩
  · obtain ⟨hnil, eL, eR, hL, hR, hs⟩ := hPrel w' hP
    obtain ⟨h1, h2⟩ := key w' eL eR g' hL hR hg hs htr hrun
    exact Or.inl ⟨[], eR :: (g' ++ [eL]), hnil, rfl, by simp [hg], h1, h2⟩
  · refine Or.inr ⟨.inr (kA + n' + 1) :: (R.map .inl ++ scA), ?_, ?_⟩
    · obtain ⟨κ, hl, htr, hrun⟩ := cpull (n := n') hv hkA hcol
      obtain ⟨κ2, hl2, h2⟩ := cpull_rot (L := kA + n' + 1) ⟨κ, by omega, htr, hrun⟩
      exact ⟨κ2, by omega, h2⟩
    intro a g hal hgl htr hrun gl hgl'
    obtain ⟨eR, g1, rfl⟩ : ∃ e g1, g = e :: g1 := by
      cases g with
      | nil => simp at hgl
      | cons e g1 => exact ⟨e, g1, rfl⟩
    obtain ⟨g', eL, rfl⟩ : ∃ g' e, g1 = g' ++ [e] := by
      rcases List.eq_nil_or_concat g1 with rfl | ⟨g', e, rfl⟩
      · simp at hgl
      · exact ⟨g', e, by simp⟩
    have hg'l : g'.length = n' := by simpa using hgl
    have hR : eR ≠ 0 := fun h => htr.1 (by simp [h])
    have hL : eL ≠ 0 := fun h => htr.1 (by simp [h])
    have ha0 : (0 : Color) ∉ a := tr_left htr
    have hrot : (a ++ eR :: (g' ++ [eL])).rotate (kA + n' + 1) = (eL :: (a ++ [eR])) ++ g' := by
      rw [show a ++ eR :: (g' ++ [eL]) = (a ++ eR :: g') ++ [eL] by simp,
        show kA + n' + 1 = (a ++ eR :: g').length by simp [hal, hg'l]; omega, rot_last]; simp
    simp only [runA] at hrun
    rw [hrot] at hrun
    have htr2 : Tr ((eL :: (a ++ [eR])) ++ g') := hrot ▸ tr_rotate (kA + n' + 1) htr
    obtain ⟨a', hRr, ha'l, htr', hrun'⟩ :=
      a_reply (b := eL :: (a ++ [eR])) (by simp [hal]) hv hkA htr2 hrun
    obtain ⟨gl', hgl'', hlift⟩ := hGrel a hal ha0 eL eR hL hR gl hgl' a' hRr
    obtain ⟨w', hw', _, hw'tr, hw'run⟩ := hA a' g' ha'l hg'l htr' hrun' gl' hgl''
    obtain ⟨hnil, hs⟩ := hlift w' hw'
    obtain ⟨h1, h2⟩ := key w' eL eR g' hL hR hg'l hs hw'tr hw'run
    exact ⟨[], hnil, rfl, h1, h2⟩

/-- A step in the far word: the A side mirrors it. -/
theorem goodL_far {lay lay' : List Color → List Color → List Color} {kA kB : ℕ}
    {P : List Color → Prop} {G : List Color → List (List (List Color))}
    {sc : List (Bool × ℕ)} (k : Bool) (i j n' : ℕ) (hj : j + 2 ≤ n' + dl k)
    (hB : ∀ w g, w.length = kB → g.length = n' + dl k →
      stepI k i (lay w g) = (stepI k j g).map (fun g' => lay' w g'))
    (h : GoodL lay' kA kB P G sc n') : GoodL lay kA kB P G ((k, i) :: sc) (n' + dl k) := by
  have key : ∀ w g g', w.length = kB → g'.length = n' → stepI k j g = some g' → (0 : Color) ∉ g →
      Tr (w ++ g') → runI sc (lay' w g') = true →
      g.length = n' + dl k ∧ Tr (w ++ g) ∧ runI ((k, i) :: sc) (lay w g) = true := by
    intro w g g' hwl hg'l hs hg0 htr hrun
    obtain ⟨_, hl⟩ := stepI_some_lt k j g g' hs
    have hgl : g.length = n' + dl k := by omega
    refine ⟨hgl, ⟨by simp [tr_left htr, hg0], ?_⟩, by simp only [runI, hB w g hwl hgl, hs, Option.map_some, hrun]⟩
    have := htr.2
    simp only [List.sum_append] at this ⊢
    rw [sum_step hs]; exact this
  rcases h with ⟨w, g', hP, hwl, hg, htr, hrun⟩ | ⟨scA, ⟨κ', hκl, hκtr, hκrun⟩, hA⟩
  · obtain ⟨g, hs, hg0⟩ := stepI_pre k j g' (by omega) (tr_right htr)
    obtain ⟨h0, h1, h2⟩ := key w g g' hwl hg hs hg0 htr hrun
    exact Or.inl ⟨w, g, hP, hwl, h0, h1, h2⟩
  · refine Or.inr ⟨.inl (k, kA + j) :: scA, ?_, ?_⟩
    · obtain ⟨κ, hs, hκ0⟩ := stepI_pre k (kA + j) κ' (by omega) hκtr.1
      obtain ⟨_, hl⟩ := stepI_some_lt k (kA + j) κ κ' hs
      exact ⟨κ, by omega, stepI_tr_back hs hκtr hκ0, by simp only [runA, hs, hκrun]⟩
    intro a g hal hgl htr hrun gl hgl'
    have hs := stepI_suffix k j a g
    rw [hal] at hs
    simp only [runA, hs] at hrun
    cases hf : stepI k j g with
    | none => simp [hf] at hrun
    | some g' =>
      simp only [hf, Option.map_some] at hrun
      obtain ⟨_, hg'l⟩ := stepI_some_lt k j g g' hf
      have hs' : stepI k (kA + j) (a ++ g) = some (a ++ g') := by rw [hs, hf]; rfl
      obtain ⟨w, hw, hwl, hwtr, hwrun⟩ := hA a g' hal (by omega) (stepI_tr hs' htr) hrun gl hgl'
      obtain ⟨_, h1, h2⟩ := key w g g' hwl (by omega) hf (tr_right htr) hwtr hwrun
      exact ⟨w, hw, hwl, h1, h2⟩

theorem goodL_full {lay : List Color → List Color → List Color} {kA kB : ℕ}
    {P : List Color → Prop} {G : List Color → List (List (List Color))}
    {sc : List (Bool × ℕ)} {n : ℕ} (hP : ∀ w, w.length = kB → (0 : Color) ∉ w → P w)
    (h : ∃ w g, w.length = kB ∧ g.length = n ∧ Tr (w ++ g) ∧ runI sc (lay w g) = true) :
    GoodL lay kA kB P G sc n := by
  obtain ⟨w, g, hwl, hgl, htr, hrun⟩ := h
  exact Or.inl ⟨w, g, hP w hwl (tr_left htr), hwl, hgl, htr, hrun⟩

theorem runA_inl : ∀ (R : List (Bool × ℕ)) (x : List Color), runA (R.map .inl) x = runI R x
  | [], x => rfl
  | (k, i) :: R, x => by
    simp only [List.map_cons, runA, runI]
    cases stepI k i x with
    | none => rfl
    | some z => exact runA_inl R z

theorem goodL_term {lay : List Color → List Color → List Color}
    (hlay : ∀ w g, (lay w g).length = w.length + g.length) {s : GSt} (hsh : stShape s = true)
    {n : ℕ} (hn : 3 < s.kB + n ∨ s.kB + n = 1 → False) (h : termOK s n = true) :
    GoodL lay s.kA s.kB (· ∈ s.P) (Gf s) [] n := by
  have hn3 : s.kB + n ≤ 3 := by by_contra h'; exact hn (Or.inl (by omega))
  simp only [termOK, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact absurd (Or.inl h) hn
  · exact absurd (Or.inr h) hn
  · simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, f, hf, hs⟩ := h
    obtain ⟨hw0, hwl⟩ := shape_P hsh w hw
    obtain ⟨hfl, hf0⟩ := wl_spec n f hf
    exact Or.inl ⟨w, f, hw, hwl, hfl, tr_append_of hw0 hf0 hs, by simp [runI, hlay]; omega⟩
  · split at h
    · rename_i scA _
      simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨κ, hκ, hκs, hκr⟩, hall⟩ := h
      obtain ⟨hκl, hκ0⟩ := wl_spec _ κ hκ
      refine Or.inr ⟨scA.map .inl, ⟨κ, hκl, ⟨hκ0, hκs⟩, by rw [runA_inl]; exact hκr⟩, ?_⟩
      intro a f hal hfl htr hrun gl hgl
      rw [runA_inl] at hrun
      have := hall a (mem_wl _ a hal (tr_left htr)) f (mem_wl _ f hfl (tr_right htr))
      rcases this with h1 | h1
      · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1
        rcases h1 with h1 | h1
        · exact absurd htr.2 h1
        · simp [hrun] at h1
      · obtain ⟨w, hw, hs⟩ := h1 gl hgl
        obtain ⟨hw0, hwl⟩ := shape_G hsh a gl hgl w hw
        exact ⟨w, hw, hwl, tr_append_of hw0 (tr_right htr) hs, by simp [runI, hlay]; omega⟩
    · simp at h


/-! ### The two layouts -/

/-- Protected vertex in the far word: `g = fR ++ fL`, trace `fL ++ w ++ fR`. -/
def layA (nR : ℕ) (w g : List Color) : List Color := g.drop nR ++ w ++ g.take nR

/-- Protected vertex inside the window: `w = wL ++ wR`, trace `wR ++ g ++ wL`. -/
def layB (q : ℕ) (w g : List Color) : List Color := w.drop q ++ g ++ w.take q

theorem layA_app {nR : ℕ} (w fR fL : List Color) (h : fR.length = nR) :
    layA nR w (fR ++ fL) = fL ++ w ++ fR := by
  subst h; simp [layA]

theorem layB_app {q : ℕ} (wL wR g : List Color) (h : wL.length = q) :
    layB q (wL ++ wR) g = wR ++ g ++ wL := by
  subst h; simp [layB]

theorem layA_len (nR : ℕ) (w g : List Color) : (layA nR w g).length = w.length + g.length := by
  simp only [layA, List.length_append, List.length_drop, List.length_take]; omega

theorem layB_len (q : ℕ) (w g : List Color) : (layB q w g).length = w.length + g.length := by
  simp only [layB, List.length_append, List.length_drop, List.length_take]; omega

theorem stepI_mid (k : Bool) (i : ℕ) (X M Y : List Color) (h : i + 1 < M.length) :
    stepI k (X.length + i) (X ++ M ++ Y) = (stepI k i M).map (fun M' => X ++ M' ++ Y) := by
  rw [List.append_assoc, stepI_suffix, stepI_prefix k i M Y h]
  cases stepI k i M <;> simp

theorem split_at (g : List Color) (nR nL : ℕ) (h : g.length = nR + nL) :
    ∃ fR fL, g = fR ++ fL ∧ fR.length = nR ∧ fL.length = nL :=
  ⟨g.take nR, g.drop nR, (List.take_append_drop nR g).symm, by simp; omega, by simp; omega⟩

theorem layA_farL {k : Bool} {i nL nR : ℕ} (w g : List Color) (hg : g.length = nR + nL) (hi : i + 1 < nL) :
    stepI k i (layA nR w g) = (stepI k (nR + i) g).map (fun g' => layA nR w g') := by
  obtain ⟨fR, fL, rfl, hR, hL⟩ := split_at g nR nL hg
  subst hR
  rw [layA_app w fR fL rfl, List.append_assoc, stepI_prefix k i fL _ (by omega), stepI_suffix]
  cases stepI k i fL with
  | none => rfl
  | some x => simp [layA_app w fR x rfl]

theorem layA_farR {k : Bool} {j nL nR : ℕ} (w g : List Color) (hg : g.length = nR + nL) (hj : j + 1 < nR) :
    stepI k (nL + w.length + j) (layA nR w g) = (stepI k j g).map (fun g' => layA (nR - dl k) w g') := by
  obtain ⟨fR, fL, rfl, hR, hL⟩ := split_at g nR nL hg
  rw [layA_app w fR fL hR, show nL + w.length + j = (fL ++ w).length + j by simp [hL], stepI_suffix,
    stepI_prefix k j fR fL (by omega)]
  cases hs : stepI k j fR with
  | none => rfl
  | some x =>
    obtain ⟨_, hl⟩ := stepI_some_lt k j fR x hs
    simp [layA_app w x fL (show x.length = nR - dl k by omega)]

theorem layA_priv {k : Bool} {j nL nR : ℕ} (w g : List Color) (hg : g.length = nR + nL) (hj : j + 1 < w.length) :
    stepI k (nL + j) (layA nR w g) = (stepI k j w).map (fun w' => layA nR w' g) := by
  obtain ⟨fR, fL, rfl, hR, hL⟩ := split_at g nR nL hg
  rw [layA_app w fR fL hR, ← hL, stepI_mid k j fL w fR hj]
  cases stepI k j w with
  | none => rfl
  | some x => simp [layA_app x fR fL hR]

theorem layA_right {k : Bool} {nL nR' : ℕ} (w : List Color) (e : Color) (g' : List Color)
    (hg : g'.length = nR' + nL) (hw : 1 ≤ w.length) :
    stepI k (nL + (w.length - 1)) (layA (nR' + 1) w (e :: g')) =
      (stepI k (w.length - 1) (w ++ [e])).map (fun w' => layA nR' w' g') := by
  obtain ⟨fR, fL, rfl, hR, hL⟩ := split_at g' nR' nL hg
  rw [show e :: (fR ++ fL) = (e :: fR) ++ fL by rfl, layA_app w (e :: fR) fL (by simp [hR]),
    show fL ++ w ++ e :: fR = fL ++ (w ++ [e]) ++ fR by simp, ← hL,
    stepI_mid k (w.length - 1) fL (w ++ [e]) fR (by simp; omega)]
  cases stepI k (w.length - 1) (w ++ [e]) with
  | none => rfl
  | some x => simp [layA_app x fR fL hR]

theorem layA_left {k : Bool} {nL' nR : ℕ} (w : List Color) (e : Color) (g' : List Color)
    (hg : g'.length = nR + nL') (hw : 1 ≤ w.length) :
    stepI k nL' (layA nR w (g' ++ [e])) = (stepI k 0 (e :: w)).map (fun w' => layA nR w' g') := by
  obtain ⟨fR, fL, rfl, hR, hL⟩ := split_at g' nR nL' hg
  rw [show fR ++ fL ++ [e] = fR ++ (fL ++ [e]) by simp, layA_app w fR (fL ++ [e]) hR,
    show fL ++ [e] ++ w ++ fR = fL ++ (e :: w) ++ fR by simp]
  have := stepI_mid k 0 fL (e :: w) fR (by simp; omega)
  rw [hL, Nat.add_zero] at this
  rw [this]
  cases stepI k 0 (e :: w) with
  | none => rfl
  | some x => simp [layA_app x fR fL hR]

theorem layA_double {k : Bool} {nL' nR' : ℕ} (eL eR : Color) (g' : List Color)
    (hg : g'.length = nR' + nL') :
    stepI k nL' (layA (nR' + 1) [] (eR :: (g' ++ [eL]))) =
      (stepI k 0 [eL, eR]).map (fun w' => layA nR' w' g') := by
  obtain ⟨fR, fL, rfl, hR, hL⟩ := split_at g' nR' nL' hg
  rw [show eR :: (fR ++ fL ++ [eL]) = (eR :: fR) ++ (fL ++ [eL]) by simp,
    layA_app [] (eR :: fR) (fL ++ [eL]) (by simp [hR]),
    show fL ++ [eL] ++ [] ++ eR :: fR = fL ++ [eL, eR] ++ fR by simp]
  have := stepI_mid k 0 fL [eL, eR] fR (by simp)
  rw [hL, Nat.add_zero] at this
  rw [this]
  cases stepI k 0 [eL, eR] with
  | none => rfl
  | some x => simp [layA_app x fR fL hR]

theorem layB_privR {k : Bool} {i q : ℕ} (w g : List Color) (hq : q ≤ w.length) (hi : i + 1 < w.length - q) :
    stepI k i (layB q w g) = (stepI k (q + i) w).map (fun w' => layB q w' g) := by
  obtain ⟨wL, wR, rfl, hL, hR⟩ := split_at w q (w.length - q) (by omega)
  subst hL
  simp only [List.length_append] at hi
  rw [layB_app wL wR g rfl, List.append_assoc, stepI_prefix k i wR _ (by omega), stepI_suffix]
  cases stepI k i wR with
  | none => rfl
  | some x => simp [layB_app wL x g rfl]

theorem layB_right {k : Bool} {q : ℕ} (w : List Color) (e : Color) (g' : List Color) (hq : q < w.length) :
    stepI k (w.length - q - 1) (layB q w (e :: g')) =
      (stepI k (w.length - 1) (w ++ [e])).map (fun w' => layB q w' g') := by
  obtain ⟨wL, wR, rfl, hL, hR⟩ := split_at w q (w.length - q) (by omega)
  subst hL
  simp only [List.length_append] at hq ⊢
  have h1 : wL.length + wR.length - wL.length - 1 = wR.length - 1 := by omega
  have h2 : wL.length + wR.length - 1 = wL.length + (wR.length - 1) := by omega
  rw [h1, h2, layB_app wL wR _ rfl,
    show wR ++ e :: g' ++ wL = (wR ++ [e]) ++ (g' ++ wL) by simp,
    stepI_prefix k _ (wR ++ [e]) _ (by simp; omega),
    show wL ++ wR ++ [e] = wL ++ (wR ++ [e]) by simp, stepI_suffix]
  cases stepI k (wR.length - 1) (wR ++ [e]) with
  | none => rfl
  | some x => simp [layB_app wL x g' rfl]

theorem layB_wrap {k : Bool} {q : ℕ} (w : List Color) (hq1 : 1 ≤ q) (hq : q < w.length) :
    stepI k (w.length - q - 1) (layB q w []) =
      (stepI k (w.length - 2) (w.rotate 1)).map (fun w' => layB (q - 1) w' []) := by
  obtain ⟨c, v, rfl⟩ : ∃ c v, w = c :: v := by
    cases w with
    | nil => simp at hq
    | cons c v => exact ⟨c, v, rfl⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  simp only [List.length_cons] at hq
  obtain ⟨vL, vR, rfl, hL, hR⟩ := split_at v q' (v.length - q') (by omega)
  subst hL
  simp only [List.length_cons, List.length_append] at hq ⊢
  have e1 : layB (vL.length + 1) (c :: (vL ++ vR)) [] = (vR ++ [c]) ++ vL := by
    simp [layB]
  have e2 : (c :: (vL ++ vR)).rotate 1 = vL ++ (vR ++ [c]) := by simp
  rw [e1, e2, show vL.length + vR.length + 1 - (vL.length + 1) - 1 = vR.length - 1 by omega,
    show vL.length + vR.length + 1 - 2 = vL.length + (vR.length - 1) by omega,
    stepI_prefix k _ (vR ++ [c]) vL (by simp; omega), stepI_suffix, Nat.add_sub_cancel]
  cases stepI k (vR.length - 1) (vR ++ [c]) with
  | none => rfl
  | some x => simp [layB_app vL x [] rfl]

theorem layB_far {k : Bool} {q j : ℕ} (w g : List Color) (hj : j + 1 < g.length) :
    stepI k (w.length - q + j) (layB q w g) = (stepI k j g).map (fun g' => layB q w g') := by
  unfold layB
  have := stepI_mid k j (w.drop q) g (w.take q) hj
  simp only [List.length_drop] at this
  rw [this]

theorem layB_left {k : Bool} {q : ℕ} (w : List Color) (e : Color) (g' : List Color) (hq1 : 1 ≤ q)
    (hq : q ≤ w.length) :
    stepI k (w.length - q + g'.length) (layB q w (g' ++ [e])) =
      (stepI k 0 (e :: w)).map (fun w' => layB (q + 1 - dl k) w' g') := by
  obtain ⟨wL, wR, rfl, hL, hR⟩ := split_at w q (w.length - q) (by omega)
  subst hL
  simp only [List.length_append] at hq ⊢
  rw [layB_app wL wR _ rfl,
    show wL.length + wR.length - wL.length + g'.length = (wR ++ g').length + 0 by
      simp only [List.length_append]; omega,
    show wR ++ (g' ++ [e]) ++ wL = (wR ++ g') ++ (e :: wL) by simp, stepI_suffix,
    show e :: (wL ++ wR) = (e :: wL) ++ wR by rfl, stepI_prefix k 0 (e :: wL) wR (by simp; omega)]
  cases hs : stepI k 0 (e :: wL) with
  | none => rfl
  | some x =>
    obtain ⟨_, hl⟩ := stepI_some_lt k 0 _ x hs
    simp only [List.length_cons] at hl
    simp [layB_app x wR g' (show x.length = wL.length + 1 - dl k by omega)]

theorem layB_privL {k : Bool} {q j : ℕ} (w g : List Color) (hq : q ≤ w.length) (hj : j + 1 < q) :
    stepI k (w.length - q + g.length + j) (layB q w g) =
      (stepI k j w).map (fun w' => layB (q - dl k) w' g) := by
  obtain ⟨wL, wR, rfl, hL, hR⟩ := split_at w q (w.length - q) (by omega)
  subst hL
  simp only [List.length_append] at hq ⊢
  rw [layB_app wL wR _ rfl,
    show wL.length + wR.length - wL.length + g.length + j = (wR ++ g).length + j by
      simp only [List.length_append]; omega,
    stepI_suffix, stepI_prefix k j wL wR hj]
  cases hs : stepI k j wL with
  | none => rfl
  | some x =>
    obtain ⟨_, hl⟩ := stepI_some_lt k j _ x hs
    simp [layB_app x wR g (show x.length = wL.length - dl k by omega)]

/-! ### The rotation layout -/

def rl (r : ℕ) (w g : List Color) : List Color := (w ++ g).rotate r

theorem rl_A {r nR : ℕ} (w g : List Color) (hr : r = w.length + nR) (h : nR ≤ g.length) :
    rl r w g = layA nR w g := by
  subst hr
  unfold rl layA
  rw [List.rotate_eq_drop_append_take (by simp; omega)]
  have h1 : (w.take (w.length + nR)) = w := List.take_of_length_le (by omega)
  have h2 : (w.drop (w.length + nR)) = [] := List.drop_eq_nil_of_le (by omega)
  simp [List.drop_append, List.take_append, h1, h2]

theorem rl_B {q : ℕ} (w g : List Color) (h : q ≤ w.length) : rl q w g = layB q w g := by
  unfold rl layB
  rw [List.rotate_eq_drop_append_take (by simp; omega), List.drop_append_of_le_length h,
    List.take_append_of_le_length h]

theorem rl_zero (w g : List Color) : rl 0 w g = layA g.length w g := by
  simp [rl, layA]

theorem rl_len (r : ℕ) (w g : List Color) : (rl r w g).length = w.length + g.length := by
  simp [rl]

theorem goodL_congr {lay lay' : List Color → List Color → List Color} {kA kB : ℕ}
    {P : List Color → Prop} {G : List Color → List (List (List Color))} {sc : List (Bool × ℕ)} {n : ℕ}
    (h : ∀ w g, w.length = kB → g.length = n → lay w g = lay' w g)
    (hg : GoodL lay kA kB P G sc n) : GoodL lay' kA kB P G sc n := by
  rcases hg with ⟨w, g, hP, hw, hgl, htr, hrun⟩ | ⟨scA, hcol, hA⟩
  · exact Or.inl ⟨w, g, hP, hw, hgl, htr, by rw [← h w g hw hgl]; exact hrun⟩
  · refine Or.inr ⟨scA, hcol, fun a g ha hg' htr hrun gl hgl => ?_⟩
    obtain ⟨w, hw, hwl, hwtr, hwrun⟩ := hA a g ha hg' htr hrun gl hgl
    exact ⟨w, hw, hwl, hwtr, by rw [← h w g hwl hg']; exact hwrun⟩

theorem col_rl {sc : List (Bool × ℕ)} {kB n r : ℕ} (hr : r ≤ kB + n)
    (h : ∃ κ, κ.length = kB + n ∧ Tr κ ∧ runI sc κ = true) :
    ∃ w g, w.length = kB ∧ g.length = n ∧ Tr (w ++ g) ∧ runI sc (rl r w g) = true := by
  obtain ⟨κ, hl, htr, hrun⟩ := h
  have hκ' : (κ.rotate (κ.length - r)).rotate r = κ := by
    rw [List.rotate_rotate, show κ.length - r + r = κ.length by omega, List.rotate_length]
  refine ⟨(κ.rotate (κ.length - r)).take kB, (κ.rotate (κ.length - r)).drop kB,
    by simp; omega, by simp; omega, ?_, ?_⟩
  · rw [List.take_append_drop]; exact tr_rotate _ htr
  · unfold rl; rw [List.take_append_drop, hκ']; exact hrun

/-! ### Checker for the two-sided game -/

def edgeOKL (s t : GSt) (k : Bool) (R : List (Bool × ℕ)) : Bool :=
  validR R (s.kA + 1) && decide (t.kA = rlen R (s.kA + 1)) && decide (t.kB + dl k = s.kB + 1) &&
  t.P.all (fun w' => s.P.any (fun w => nzs.any (fun e => decide (stepI k 0 (e :: w) = some w')))) &&
  (wl s.kA).all (fun a => nzs.all (fun e => match applyR R (e :: a) with
    | none => true
    | some a' => (Gf s a).all (fun gl => (Gf t a').any (fun gl' =>
        gl'.all (fun w' => gl.any (fun w => decide (stepI k 0 (e :: w) = some w')))))))

def edgeOKD (s t : GSt) (k : Bool) (R : List (Bool × ℕ)) : Bool :=
  validR R (s.kA + 2) && decide (t.kA = rlen R (s.kA + 2)) && decide (t.kB + dl k = 2) &&
  t.P.all (fun w' => decide ([] ∈ s.P) &&
    nzs.any (fun eL => nzs.any (fun eR => decide (stepI k 0 [eL, eR] = some w')))) &&
  (wl s.kA).all (fun a => nzs.all (fun eL => nzs.all (fun eR =>
    match applyR R (eL :: (a ++ [eR])) with
    | none => true
    | some a' => (Gf s a).all (fun gl => (Gf t a').any (fun gl' =>
        gl'.all (fun w' => decide ([] ∈ gl) && decide (stepI k 0 [eL, eR] = some w')))))))

def edgeOKW (s t : GSt) (k : Bool) (R : List (Bool × ℕ)) : Bool :=
  validR R s.kA && decide (t.kA = rlen R s.kA) && decide (t.kB + dl k = s.kB) &&
  t.P.all (fun w' => s.P.any (fun w => decide (stepI k (s.kB - 2) (w.rotate 1) = some w'))) &&
  (wl s.kA).all (fun a => !decide (a.sum = 0) || match applyR R a with
    | none => true
    | some a' => (Gf s a).all (fun gl => (Gf t a').any (fun gl' =>
        gl'.all (fun w' => gl.any (fun w => decide (stepI k (s.kB - 2) (w.rotate 1) = some w'))))))

def edgeAt (cert : List GSt) (s : GSt) (k : Bool) (key : ℕ) (f : GSt → List (Bool × ℕ) → Bool) : Bool :=
  match lookupE s k key with
  | some (R, idx) =>
    match cert[idx]? with
    | some t => f t R
    | none => false
  | none => false

theorem edgeAt_spec {cert : List GSt} {s : GSt} {k : Bool} {key : ℕ} {f : GSt → List (Bool × ℕ) → Bool}
    (h : edgeAt cert s k key f = true) : ∃ R t, t ∈ cert ∧ f t R = true := by
  unfold edgeAt at h
  split at h
  · split at h
    · rename_i t ht; exact ⟨_, t, List.mem_of_getElem? ht, h⟩
    · simp at h
  · simp at h

/-- Every move of the two-sided game has an edge: window steps and the right anchor (keys
`0 … kB-1`), left anchor (1000), double anchor (1001), wrap (1002). -/
def movesOK2 (cert : List GSt) (s : GSt) : Bool :=
  [true, false].all (fun k =>
    (List.range s.kB).all (fun i => edgeAt cert s k i (fun t R => edgeOK s t k i R)) &&
    (decide (s.kB = 0) || edgeAt cert s k 1000 (fun t R => edgeOKL s t k R)) &&
    (decide (s.kB ≠ 0) || edgeAt cert s k 1001 (fun t R => edgeOKD s t k R)) &&
    (decide (s.kB < 2) || edgeAt cert s k 1002 (fun t R => edgeOKW s t k R)))

def stOK2 (cert : List GSt) (s : GSt) : Bool :=
  stShape s && (fullB s || ((List.range 4).all (termOK s) && movesOK2 cert s))

def certOK2 (cert : List GSt) : Bool := cert.all (stOK2 cert)

theorem moves2_get {cert : List GSt} {s : GSt} (h : movesOK2 cert s = true) (k : Bool) :
    (∀ i < s.kB, ∃ R t, t ∈ cert ∧ edgeOK s t k i R = true) ∧
    (1 ≤ s.kB → ∃ R t, t ∈ cert ∧ edgeOKL s t k R = true) ∧
    (s.kB = 0 → ∃ R t, t ∈ cert ∧ edgeOKD s t k R = true) ∧
    (2 ≤ s.kB → ∃ R t, t ∈ cert ∧ edgeOKW s t k R = true) := by
  have hk := List.all_eq_true.mp h k (by cases k <;> simp)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
  refine ⟨fun i hi => edgeAt_spec (h1 i hi), fun hb => ?_, fun hb => ?_, fun hb => ?_⟩
  · rcases h2 with h2 | h2
    · omega
    · exact edgeAt_spec h2
  · rcases h3 with h3 | h3
    · exact absurd hb h3
    · exact edgeAt_spec h3
  · rcases h4 with h4 | h4
    · omega
    · exact edgeAt_spec h4

theorem ne_of_mem_nzs {a : Color} (h : a ∈ nzs) : a ≠ 0 := by revert h; cases a <;> simp [nzs]
theorem mem_nzs_of_ne {a : Color} (h : a ≠ 0) : a ∈ nzs := by revert h; cases a <;> simp [nzs]

/-! ### Decoding the edge checks -/

theorem dec_priv {s t : GSt} {k : Bool} {j : ℕ} {R : List (Bool × ℕ)} (hj : j + 1 < s.kB)
    (h : edgeOK s t k j R = true) :
    validR R s.kA = true ∧ t.kA = rlen R s.kA ∧ t.kB + dl k = s.kB ∧
    (∀ w' ∈ t.P, ∃ w ∈ s.P, stepI k j w = some w') ∧
    (∀ a ∈ wl s.kA, ∀ a', applyR R a = some a' → ∀ gl ∈ Gf s a,
      ∃ gl' ∈ Gf t a', ∀ w' ∈ gl', ∃ w ∈ gl, stepI k j w = some w') := by
  unfold edgeOK at h
  simp only [hj, ↓reduceIte] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hv, hkA⟩, hkB⟩, hP⟩, hG⟩ := h
  refine ⟨hv, hkA, hkB, hP, fun a ha a' hR => ?_⟩
  have := hG a ha
  rw [hR] at this
  simpa only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] using this

theorem dec_right {s t : GSt} {k : Bool} {R : List (Bool × ℕ)} (hk : 1 ≤ s.kB)
    (h : edgeOK s t k (s.kB - 1) R = true) :
    validR R (s.kA + 1) = true ∧ t.kA = rlen R (s.kA + 1) ∧ t.kB + dl k = s.kB + 1 ∧
    (∀ w' ∈ t.P, ∃ w ∈ s.P, ∃ e ∈ nzs, stepI k (s.kB - 1) (w ++ [e]) = some w') ∧
    (∀ a ∈ wl s.kA, ∀ e ∈ nzs, ∀ a', applyR R (a ++ [e]) = some a' → ∀ gl ∈ Gf s a,
      ∃ gl' ∈ Gf t a', ∀ w' ∈ gl', ∃ w ∈ gl, stepI k (s.kB - 1) (w ++ [e]) = some w') := by
  unfold edgeOK at h
  simp only [show ¬ (s.kB - 1 + 1 < s.kB) by omega, ↓reduceIte] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, hv⟩, hkA⟩, hkB⟩, hP⟩, hG⟩ := h
  refine ⟨hv, hkA, hkB, hP, fun a ha e he a' hR => ?_⟩
  have := hG a ha e he
  rw [hR] at this
  simpa only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] using this

theorem dec_left {s t : GSt} {k : Bool} {R : List (Bool × ℕ)} (h : edgeOKL s t k R = true) :
    validR R (s.kA + 1) = true ∧ t.kA = rlen R (s.kA + 1) ∧ t.kB + dl k = s.kB + 1 ∧
    (∀ w' ∈ t.P, ∃ w ∈ s.P, ∃ e ∈ nzs, stepI k 0 (e :: w) = some w') ∧
    (∀ a ∈ wl s.kA, ∀ e ∈ nzs, ∀ a', applyR R (e :: a) = some a' → ∀ gl ∈ Gf s a,
      ∃ gl' ∈ Gf t a', ∀ w' ∈ gl', ∃ w ∈ gl, stepI k 0 (e :: w) = some w') := by
  unfold edgeOKL at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hv, hkA⟩, hkB⟩, hP⟩, hG⟩ := h
  refine ⟨hv, hkA, hkB, hP, fun a ha e he a' hR => ?_⟩
  have := hG a ha e he
  rw [hR] at this
  simpa only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] using this

theorem dec_double {s t : GSt} {k : Bool} {R : List (Bool × ℕ)} (h : edgeOKD s t k R = true) :
    validR R (s.kA + 2) = true ∧ t.kA = rlen R (s.kA + 2) ∧ t.kB + dl k = 2 ∧
    (∀ w' ∈ t.P, [] ∈ s.P ∧ ∃ eL ∈ nzs, ∃ eR ∈ nzs, stepI k 0 [eL, eR] = some w') ∧
    (∀ a ∈ wl s.kA, ∀ eL ∈ nzs, ∀ eR ∈ nzs, ∀ a', applyR R (eL :: (a ++ [eR])) = some a' →
      ∀ gl ∈ Gf s a, ∃ gl' ∈ Gf t a', ∀ w' ∈ gl', [] ∈ gl ∧ stepI k 0 [eL, eR] = some w') := by
  unfold edgeOKD at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hv, hkA⟩, hkB⟩, hP⟩, hG⟩ := h
  refine ⟨hv, hkA, hkB, hP, fun a ha eL heL eR heR a' hR => ?_⟩
  have := hG a ha eL heL eR heR
  rw [hR] at this
  simpa only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true] using this

theorem dec_wrap {s t : GSt} {k : Bool} {R : List (Bool × ℕ)} (h : edgeOKW s t k R = true) :
    validR R s.kA = true ∧ t.kA = rlen R s.kA ∧ t.kB + dl k = s.kB ∧
    (∀ w' ∈ t.P, ∃ w ∈ s.P, stepI k (s.kB - 2) (w.rotate 1) = some w') ∧
    (∀ a ∈ wl s.kA, a.sum = 0 → ∀ a', applyR R a = some a' → ∀ gl ∈ Gf s a,
      ∃ gl' ∈ Gf t a', ∀ w' ∈ gl', ∃ w ∈ gl, stepI k (s.kB - 2) (w.rotate 1) = some w') := by
  unfold edgeOKW at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hv, hkA⟩, hkB⟩, hP⟩, hG⟩ := h
  refine ⟨hv, hkA, hkB, hP, fun a ha hs a' hR => ?_⟩
  have := hG a ha
  rw [hR] at this
  simpa only [hs, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] using this

/-! ### One move of each kind -/

section cases
variable {lay lay' : List Color → List Color → List Color} {s t : GSt} {k : Bool} {i : ℕ}
  {R : List (Bool × ℕ)} {sc : List (Bool × ℕ)}

theorem case_priv {j n : ℕ} (hsh : stShape s = true) (hj : j + 1 < s.kB) (he : edgeOK s t k j R = true)
    (hB : ∀ w g, w.length = s.kB → g.length = n →
      stepI k i (lay w g) = (stepI k j w).map (fun w' => lay' w' g))
    (ih : GoodL lay' t.kA t.kB (· ∈ t.P) (Gf t) sc n) :
    GoodL lay s.kA s.kB (· ∈ s.P) (Gf s) ((k, i) :: sc) n := by
  obtain ⟨hv, hkA, _, hP, hG⟩ := dec_priv hj he
  exact goodL_priv (fun w => w) (fun w => List.Perm.refl w) k i j R hB (shape_P hsh) (shape_G hsh)
    hv hkA hP (fun a g hal _ htr gl hgl a' hR => hG a (mem_wl _ a hal (tr_left htr)) a' hR gl hgl) ih

theorem case_wrap (hsh : stShape s = true) (he : edgeOKW s t k R = true)
    (hB : ∀ w g, w.length = s.kB → g.length = 0 →
      stepI k i (lay w g) = (stepI k (s.kB - 2) (w.rotate 1)).map (fun w' => lay' w' g))
    (ih : GoodL lay' t.kA t.kB (· ∈ t.P) (Gf t) sc 0) :
    GoodL lay s.kA s.kB (· ∈ s.P) (Gf s) ((k, i) :: sc) 0 := by
  obtain ⟨hv, hkA, _, hP, hG⟩ := dec_wrap he
  refine goodL_priv (fun w => w.rotate 1) (fun w => List.rotate_perm w 1) k i (s.kB - 2) R hB
    (shape_P hsh) (shape_G hsh) hv hkA hP ?_ ih
  intro a g hal hgl htr gl hgl' a' hR
  have hg : g = [] := List.eq_nil_of_length_eq_zero hgl
  subst hg
  exact hG a (mem_wl _ a hal (tr_left htr)) (by simpa using htr.2) a' hR gl hgl'

theorem case_right {n' : ℕ} (hsh : stShape s = true) (hk1 : 1 ≤ s.kB)
    (he : edgeOK s t k (s.kB - 1) R = true)
    (hB : ∀ w e g', w.length = s.kB → g'.length = n' →
      stepI k i (lay w (e :: g')) = (stepI k (s.kB - 1) (w ++ [e])).map (fun w' => lay' w' g'))
    (ih : GoodL lay' t.kA t.kB (· ∈ t.P) (Gf t) sc n') :
    GoodL lay s.kA s.kB (· ∈ s.P) (Gf s) ((k, i) :: sc) (n' + 1) := by
  obtain ⟨hv, hkA, _, hP, hG⟩ := dec_right hk1 he
  refine goodL_ranchor k i (s.kB - 1) R hB (shape_P hsh) (shape_G hsh) hv hkA ?_ ?_ ih
  · intro w' hw'
    obtain ⟨w, hw, e, he, hs⟩ := hP w' hw'
    exact ⟨w, e, hw, ne_of_mem_nzs he, hs⟩
  · intro a hal ha0 e he gl hgl a' hR
    exact hG a (mem_wl _ a hal ha0) e (mem_nzs_of_ne he) a' hR gl hgl

theorem case_left {n' : ℕ} (hsh : stShape s = true) (he : edgeOKL s t k R = true)
    (hB : ∀ w e g', w.length = s.kB → g'.length = n' →
      stepI k i (lay w (g' ++ [e])) = (stepI k 0 (e :: w)).map (fun w' => lay' w' g'))
    (ih : GoodL lay' t.kA t.kB (· ∈ t.P) (Gf t) sc n') :
    GoodL lay s.kA s.kB (· ∈ s.P) (Gf s) ((k, i) :: sc) (n' + 1) := by
  obtain ⟨hv, hkA, _, hP, hG⟩ := dec_left he
  refine goodL_lanchor k i R hB (shape_P hsh) (shape_G hsh) hv hkA ?_ ?_ ih
  · intro w' hw'
    obtain ⟨w, hw, e, he, hs⟩ := hP w' hw'
    exact ⟨w, e, hw, ne_of_mem_nzs he, hs⟩
  · intro a hal ha0 e he gl hgl a' hR
    exact hG a (mem_wl _ a hal ha0) e (mem_nzs_of_ne he) a' hR gl hgl

theorem case_double {n' : ℕ} (hk0 : s.kB = 0) (he : edgeOKD s t k R = true)
    (hB : ∀ eL eR g', g'.length = n' →
      stepI k i (lay [] (eR :: (g' ++ [eL]))) = (stepI k 0 [eL, eR]).map (fun w' => lay' w' g'))
    (ih : GoodL lay' t.kA t.kB (· ∈ t.P) (Gf t) sc n') :
    GoodL lay s.kA s.kB (· ∈ s.P) (Gf s) ((k, i) :: sc) (n' + 2) := by
  obtain ⟨hv, hkA, _, hP, hG⟩ := dec_double he
  rw [hk0]
  refine goodL_double k i R hB hv hkA ?_ ?_ ih
  · intro w' hw'
    obtain ⟨h0, eL, heL, eR, heR, hs⟩ := hP w' hw'
    exact ⟨h0, eL, eR, ne_of_mem_nzs heL, ne_of_mem_nzs heR, hs⟩
  · intro a hal ha0 eL eR heL heR gl hgl a' hR
    exact hG a (mem_wl _ a hal ha0) eL (mem_nzs_of_ne heL) eR (mem_nzs_of_ne heR) a' hR gl hgl

end cases

/-! ### Soundness of the two-sided certificate -/

theorem step2A {cert : List GSt} {s : GSt} (hs : s ∈ cert) (hsh : stShape s = true)
    (hm : movesOK2 cert s = true) {k : Bool} {i : ℕ} {sc : List (Bool × ℕ)} {n nR : ℕ}
    (hnR : nR ≤ n) (hlt : i + 1 < s.kB + n)
    (IH : ∀ t ∈ cert, ∀ n' nR', nR' ≤ n' → t.kB + n' + dl k = s.kB + n →
      GoodL (layA nR') t.kA t.kB (· ∈ t.P) (Gf t) sc n') :
    GoodL (layA nR) s.kA s.kB (· ∈ s.P) (Gf s) ((k, i) :: sc) n := by
  obtain ⟨hP, hL, hD, _⟩ := moves2_get hm k
  have hdl : 1 ≤ dl k ∧ dl k ≤ 2 := by cases k <;> simp [dl]
  obtain ⟨nL, rfl⟩ : ∃ nL, n = nR + nL := ⟨n - nR, by omega⟩
  rcases Nat.lt_or_ge (i + 1) nL with h1 | h1
  · -- a step inside the left far part
    obtain ⟨n', hn'⟩ : ∃ n', nR + nL = n' + dl k := ⟨nR + nL - dl k, by omega⟩
    rw [hn']
    exact goodL_far k i (nR + i) n' (by omega)
      (fun w g _ hg => layA_farL w g (nL := nL) (by omega) h1) (IH s hs n' nR (by omega) (by omega))
  rcases Nat.lt_or_ge i nL with h2 | h2
  · obtain ⟨nL', rfl⟩ : ∃ nL', nL = i + 1 := ⟨nL - 1, by omega⟩
    rcases Nat.eq_zero_or_pos s.kB with hk0 | hk1
    · -- double anchor (empty window)
      rcases Nat.eq_zero_or_pos nR with hR0 | hR1
      · omega
      obtain ⟨R, t, ht, he⟩ := hD hk0
      obtain ⟨_, _, hkB, _, _⟩ := dec_double he
      obtain ⟨nR', rfl⟩ : ∃ nR', nR = nR' + 1 := ⟨nR - 1, by omega⟩
      rw [show nR' + 1 + (i + 1) = (nR' + i) + 2 by omega]
      exact case_double hk0 he (fun eL eR g' hg => layA_double eL eR g' hg)
        (IH t ht (nR' + i) nR' (by omega) (by omega))
    · -- left anchor
      obtain ⟨R, t, ht, he⟩ := hL hk1
      obtain ⟨_, _, hkB, _, _⟩ := dec_left he
      rw [show nR + (i + 1) = (nR + i) + 1 by omega]
      exact case_left hsh he (fun w e g' hw hg => layA_left w e g' (nL' := i) hg (by omega))
        (IH t ht (nR + i) nR (by omega) (by omega))
  obtain ⟨j, rfl⟩ : ∃ j, i = nL + j := ⟨i - nL, by omega⟩
  rcases Nat.lt_or_ge (j + 1) s.kB with h3 | h3
  · -- window step
    obtain ⟨R, t, ht, he⟩ := hP j (by omega)
    obtain ⟨_, _, hkB, _, _⟩ := dec_priv h3 he
    exact case_priv hsh h3 he (fun w g hw hg => layA_priv w g (nL := nL) (by omega) (by omega))
      (IH t ht (nR + nL) nR (by omega) (by omega))
  rcases Nat.lt_or_ge j s.kB with h4 | h4
  · -- right anchor
    have hk1 : 1 ≤ s.kB := by omega
    rcases Nat.eq_zero_or_pos nR with hR0 | hR1
    · omega
    obtain ⟨nR', rfl⟩ : ∃ nR', nR = nR' + 1 := ⟨nR - 1, by omega⟩
    obtain ⟨R, t, ht, he⟩ := hP (s.kB - 1) (by omega)
    obtain ⟨_, _, hkB, _, _⟩ := dec_right hk1 he
    rw [show nR' + 1 + nL = (nR' + nL) + 1 by omega, show nL + j = nL + (s.kB - 1) by omega]
    refine case_right hsh hk1 he (fun w e g' hw hg => ?_) (IH t ht (nR' + nL) nR' (by omega) (by omega))
    have := layA_right (k := k) (nL := nL) w e g' hg (by omega)
    rw [hw] at this; exact this
  · -- a step inside the right far part
    obtain ⟨j', rfl⟩ : ∃ j', j = s.kB + j' := ⟨j - s.kB, by omega⟩
    obtain ⟨n', hn'⟩ : ∃ n', nR + nL = n' + dl k := ⟨nR + nL - dl k, by omega⟩
    rw [hn']
    refine goodL_far k (nL + (s.kB + j')) j' n' (by omega) (fun w g hw hg => ?_)
      (IH s hs n' (nR - dl k) (by omega) (by omega))
    have := layA_farR (k := k) (j := j') (nL := nL) (nR := nR) w g (by omega) (by omega)
    rw [hw, show nL + s.kB + j' = nL + (s.kB + j') by omega] at this
    exact this

theorem step2B {cert : List GSt} {s : GSt} (hs : s ∈ cert) (hsh : stShape s = true)
    (hm : movesOK2 cert s = true) {k : Bool} {i : ℕ} {sc : List (Bool × ℕ)} {n q : ℕ}
    (hq1 : 1 ≤ q) (hq : q < s.kB) (hlt : i + 1 < s.kB + n)
    (IH : ∀ t ∈ cert, ∀ n' q', q' ≤ t.kB → t.kB + n' + dl k = s.kB + n →
      GoodL (layB q') t.kA t.kB (· ∈ t.P) (Gf t) sc n') :
    GoodL (layB q) s.kA s.kB (· ∈ s.P) (Gf s) ((k, i) :: sc) n := by
  obtain ⟨hP, hL, _, hW⟩ := moves2_get hm k
  have hdl : 1 ≤ dl k ∧ dl k ≤ 2 := by cases k <;> simp [dl]
  rcases Nat.lt_or_ge (i + 1) (s.kB - q) with h1 | h1
  · -- window step right of the protected vertex
    have hj : q + i + 1 < s.kB := by omega
    obtain ⟨R, t, ht, he⟩ := hP (q + i) (by omega)
    obtain ⟨_, _, hkB, _, _⟩ := dec_priv hj he
    exact case_priv hsh hj he (fun w g hw hg => layB_privR w g (by omega) (by omega))
      (IH t ht n q (by omega) (by omega))
  rcases Nat.lt_or_ge i (s.kB - q) with h2 | h2
  · have hi : i = s.kB - q - 1 := by omega
    subst hi
    rcases Nat.eq_zero_or_pos n with hn0 | hn1
    · -- wrap (no far part left)
      subst hn0
      obtain ⟨R, t, ht, he⟩ := hW (by omega)
      obtain ⟨_, _, hkB, _, _⟩ := dec_wrap he
      refine case_wrap hsh he (fun w g hw hg => ?_) (IH t ht 0 (q - 1) (by omega) (by omega))
      rw [List.eq_nil_of_length_eq_zero hg]
      have := layB_wrap (k := k) w hq1 (by omega)
      rw [hw] at this; exact this
    · -- right anchor
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨R, t, ht, he⟩ := hP (s.kB - 1) (by omega)
      obtain ⟨_, _, hkB, _, _⟩ := dec_right (by omega) he
      refine case_right hsh (by omega) he (fun w e g' hw hg => ?_) (IH t ht n' q (by omega) (by omega))
      have := layB_right (k := k) w e g' (q := q) (by omega)
      rw [hw] at this; exact this
  obtain ⟨j, rfl⟩ : ∃ j, i = (s.kB - q) + j := ⟨i - (s.kB - q), by omega⟩
  rcases Nat.lt_or_ge (j + 1) n with h3 | h3
  · -- far step
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + dl k := ⟨n - dl k, by omega⟩
    subst hn'
    refine goodL_far k _ j n' (by omega) (fun w g hw hg => ?_) (IH s hs n' q (by omega) (by omega))
    have := layB_far (k := k) (q := q) (j := j) w g (by omega)
    rw [hw] at this; exact this
  rcases Nat.lt_or_ge j n with h4 | h4
  · -- left anchor
    obtain ⟨n', rfl⟩ : ∃ n', n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨R, t, ht, he⟩ := hL (by omega)
    obtain ⟨_, _, hkB, _, _⟩ := dec_left he
    refine case_left hsh he (fun w e g' hw hg => ?_) (IH t ht j (q + 1 - dl k) (by omega) (by omega))
    have := layB_left (k := k) w e g' hq1 (by omega)
    rw [hw, hg] at this; exact this
  · -- window step left of the protected vertex
    obtain ⟨j', rfl⟩ : ∃ j', j = n + j' := ⟨j - n, by omega⟩
    have hj : j' + 1 < s.kB := by omega
    obtain ⟨R, t, ht, he⟩ := hP j' (by omega)
    obtain ⟨_, _, hkB, _, _⟩ := dec_priv hj he
    refine case_priv hsh hj he (fun w g hw hg => ?_) (IH t ht n (q - dl k) (by omega) (by omega))
    have := layB_privL (k := k) (j := j') (q := q) w g (by omega) (by omega)
    rw [hw, hg, show s.kB - q + n + j' = s.kB - q + (n + j') by omega] at this; exact this

theorem step2 {cert : List GSt} {s : GSt} (hs : s ∈ cert) (hsh : stShape s = true)
    (hm : movesOK2 cert s = true) {k : Bool} {i : ℕ} {sc : List (Bool × ℕ)} {n r : ℕ}
    (hr : r ≤ s.kB + n) (hlt : i + 1 < s.kB + n)
    (IH : ∀ t ∈ cert, ∀ n' r', r' ≤ t.kB + n' → t.kB + n' + dl k = s.kB + n →
      GoodL (rl r') t.kA t.kB (· ∈ t.P) (Gf t) sc n') :
    GoodL (rl r) s.kA s.kB (· ∈ s.P) (Gf s) ((k, i) :: sc) n := by
  by_cases hrB : 1 ≤ r ∧ r < s.kB
  · refine goodL_congr (fun w g hw _ => (rl_B w g (by omega)).symm)
      (step2B hs hsh hm hrB.1 hrB.2 hlt ?_)
    intro t ht n' q' hq' hl'
    exact goodL_congr (fun w g hw _ => rl_B w g (by omega)) (IH t ht n' q' (by omega) hl')
  · obtain ⟨nR, hnR, hA⟩ : ∃ nR, nR ≤ n ∧
        ∀ w g, w.length = s.kB → g.length = n → rl r w g = layA nR w g := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · exact ⟨n, le_refl n, fun w g _ hg => by subst h0; rw [rl_zero, hg]⟩
      · exact ⟨r - s.kB, by omega, fun w g hw hg => rl_A w g (by omega) (by omega)⟩
    refine goodL_congr (fun w g hw hg => (hA w g hw hg).symm) (step2A hs hsh hm hnR hlt ?_)
    intro t ht n' nR' hnR' hl'
    exact goodL_congr (fun w g hw hg => rl_A w g (by omega) (by omega))
      (IH t ht n' (t.kB + nR') (by omega) hl')

theorem cert2_sound (cert : List GSt) (hc : certOK2 cert = true) :
    ∀ (sc : List (Bool × ℕ)) (s : GSt), s ∈ cert → ∀ n r, r ≤ s.kB + n →
      (∃ κ, κ.length = s.kB + n ∧ Tr κ ∧ runI sc κ = true) →
      GoodL (rl r) s.kA s.kB (· ∈ s.P) (Gf s) sc n := by
  intro sc
  induction sc with
  | nil =>
    intro s hs n r hr hcol
    have hst := List.all_eq_true.mp hc s hs
    simp only [stOK2, Bool.and_eq_true, Bool.or_eq_true] at hst
    obtain ⟨hsh, hfull | ⟨hterm, _⟩⟩ := hst
    · refine goodL_full (fun w hl h0 => ?_) (col_rl hr hcol)
      simp only [fullB, List.all_eq_true, decide_eq_true_eq] at hfull
      exact hfull w (mem_wl _ w hl h0)
    · obtain ⟨κ, hl, htr, hrun⟩ := hcol
      have hle : κ.length ≤ 3 := by simpa [runI] using hrun
      refine goodL_term (rl_len r) hsh ?_ (List.all_eq_true.mp hterm n (List.mem_range.mpr (by omega)))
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
    intro s hs n r hr hcol
    have hst := List.all_eq_true.mp hc s hs
    simp only [stOK2, Bool.and_eq_true, Bool.or_eq_true] at hst
    obtain ⟨hsh, hfull | ⟨_, hmoves⟩⟩ := hst
    · refine goodL_full (fun w hl h0 => ?_) (col_rl hr hcol)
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
      exact step2 hs hsh hmoves hr (by omega)
        (fun t ht n' r' hr' hl' => ih t ht n' r' hr' ⟨κ', by omega, htr', hrun⟩)

end Stromquist
end FourColor
