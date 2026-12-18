import FourColorGeometry.StromquistReplace

/-!
# Stromquist's Theorem 4: a 3-extension keeps C*-irreducibility (trace layer)

Stromquist (1975 thesis, Ch. III, Thm 4).  `A` has ring `(v1, x, v5, rest)`; `B` is the
3-extension: `x` becomes interior, joined to `v1, …, v5` where `v2, v3, v4` are new ring
vertices.  Traces are the port's edge traces (vertex colors are prefix sums).

* `ext3 PA`: the traces of `B` that extend, given the traces `PA` of `A` that extend.
* AB-diagrams (configurations without interior vertices) are given by *reduction scripts*:
  `chord` (the first ring vertex after the base is an ear: its two neighbors differ and become
  adjacent), `merge` (its two neighbors are equal and are identified), `rot`.
* `CStarComplete U n`: `U` holds a coloring of every AB-diagram on a ring of `n` vertices.
* `CStarIrred P n`: some Kempe-closed set of non-extending traces is C*-complete.

Stromquist's set for `B` is `W = W1 ∪ W2`: `W1` = `v1 … v5` show four colors and `v1 ≠ v5`;
`W2` = splice of `W_A` with the hexagon set (some color of `x` makes the hexagon
`x v1 … v5` four-colored and puts `(v1, x, v5, rest)` in `W_A`).

This file proves (LEAN-PROVEN part):
* `W` is Kempe-closed and none of its traces extends into `B` (`stromquistW_open`);
* the theorem itself from the completeness statement `W_complete` (`thm4_of_complete`).
The completeness statement is the part whose thesis proof has a gap; it is proved in
`StromquistGame`, `StromquistGame2` and `StromquistThm4` from a kernel-checked game certificate.
-/

namespace FourColor
namespace Stromquist

open Color ValencyLowering

/-! ### 3-extensions -/

/-- Colors of `v1, …, v5` relative to `v1`. -/
def offs4 (β : List Color) : List Color :=
  [0, (β.take 1).sum, (β.take 2).sum, (β.take 3).sum, (β.take 4).sum]

/-- Ring traces of the 3-extension `B` that extend: some color `a` of `x` misses `v1 … v5`
and the trace `(v1, x, v5, rest)` extends into `A`. -/
def ext3 (PA : List Color → Prop) (β : List Color) : Prop :=
  ∃ a : Color, a ∉ offs4 β ∧ PA (a :: (a + (β.take 4).sum) :: β.drop 4)

/-! ### AB-diagrams as reduction scripts -/

inductive DStep
  | rot
  | chord
  | merge
  deriving DecidableEq, Repr

/-- Does the trace survive the script?  Steps need a ring of at least four vertices; a script
ends on a ring of at most three. -/
def runD : List DStep → List Color → Bool
  | [], κ => decide (κ.length ≤ 3)
  | .rot :: ss, κ => decide (4 ≤ κ.length) && runD ss (κ.rotate 1)
  | .chord :: ss, e0 :: e1 :: t => decide (4 ≤ t.length + 2) && decide (e0 + e1 ≠ 0) &&
      runD ss ((e0 + e1) :: t)
  | .merge :: ss, e0 :: e1 :: t => decide (4 ≤ t.length + 2) && decide (e0 + e1 = 0) && runD ss t
  | _ :: _, _ => false

/-- `U` meets every (colorable) AB-diagram on a ring of `n` vertices. -/
def CStarComplete (U : List Color → Prop) (n : ℕ) : Prop :=
  ∀ sc : List DStep, (∃ κ, AllTr n κ ∧ runD sc κ = true) → ∃ κ, U κ ∧ runD sc κ = true

/-- C*-irreducibility (Stromquist): a Kempe-closed set of non-extending ring traces is
C*-complete. -/
def CStarIrred (P : List Color → Prop) (n : ℕ) : Prop :=
  ∃ U, KempeClosed U ∧ (∀ κ, U κ → AllTr n κ ∧ ¬ P κ) ∧ CStarComplete U n

/-! ### The two hexagon sets -/

def hoffs : List Color → List Color
  | [e1, e2, e3, e4, e5, _] => [0, e1, e1 + e2, e1 + e2 + e3, e1 + e2 + e3 + e4,
      e1 + e2 + e3 + e4 + e5]
  | _ => []

def prop6 : List Color → Bool
  | [e1, e2, e3, e4, e5, e6] => decide (e1 ≠ 0 ∧ e2 ≠ 0 ∧ e3 ≠ 0 ∧ e4 ≠ 0 ∧ e5 ≠ 0 ∧ e6 ≠ 0 ∧
      e1 + e2 + e3 + e4 + e5 + e6 = 0)
  | _ => false

/-- `W_H`: proper hexagon traces using all four colors. -/
def hexB (κ : List Color) : Bool :=
  prop6 κ && [(0 : Color), .c1, .c2, .c3].all (fun c => decide (c ∈ hoffs κ))

/-- Hexagon traces whose first five vertices use all four colors, first ≠ fifth. -/
def h1B (κ : List Color) : Bool :=
  prop6 κ && [(0 : Color), .c1, .c2, .c3].all (fun c => decide (c ∈ (hoffs κ).take 5)) &&
    decide ((hoffs κ).take 5 ≠ (hoffs κ).take 4 ++ [0])

def hexTable : List (List Color × Chromogram) :=
  Gen.hexTable

def h1Table : List (List Color × Chromogram) :=
  Gen.h1Table

def tableCheck (P : List Color → Bool) (T : List (List Color × Chromogram)) : Bool :=
  (words 6).all (fun κ => !P κ || (match T.lookup κ with
    | none => false
    | some w => matchg [] κ w && (words 6).all (fun κ' => !matchg [] κ' w || P κ')))

theorem hexCheck : tableCheck hexB hexTable = true := by decide +kernel
theorem h1Check : tableCheck h1B h1Table = true := by decide +kernel

theorem prop6_shape (κ : List Color) (h : prop6 κ = true) :
    ∃ e1 e2 e3 e4 e5 e6, κ = [e1, e2, e3, e4, e5, e6] := by
  rcases κ with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, κ⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [prop6] at h
  exact ⟨e1, e2, e3, e4, e5, e6, rfl⟩

theorem hexB_prop (κ : List Color) (h : hexB κ = true) : prop6 κ = true := by
  simp only [hexB, Bool.and_eq_true] at h; exact h.1

theorem h1B_prop (κ : List Color) (h : h1B κ = true) : prop6 κ = true := by
  simp only [h1B, Bool.and_eq_true] at h; exact h.1.1

theorem hexB_perm : ∀ (g : EdgePerm) (e1 e2 e3 e4 e5 e6 : Color),
    hexB [g e1, g e2, g e3, g e4, g e5, g e6] = hexB [e1, e2, e3, e4, e5, e6] := by
  decide +kernel

theorem h1B_perm : ∀ (g : EdgePerm) (e1 e2 e3 e4 e5 e6 : Color),
    h1B [g e1, g e2, g e3, g e4, g e5, g e6] = h1B [e1, e2, e3, e4, e5, e6] := by
  decide +kernel

theorem prop6_nz : ∀ e1 e2 e3 e4 e5 e6 : Color, prop6 [e1, e2, e3, e4, e5, e6] = true →
    ∀ c ∈ [e1, e2, e3, e4, e5, e6], c ≠ 0 := by
  intro e1 e2 e3 e4 e5 e6 h
  simp only [prop6, decide_eq_true_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl | rfl | rfl) <;> tauto

theorem closed_of_table (P : List Color → Bool) (T : List (List Color × Chromogram))
    (hc : tableCheck P T = true) (hprop : ∀ κ, P κ = true → prop6 κ = true)
    (hperm : ∀ (g : EdgePerm) (e1 e2 e3 e4 e5 e6 : Color),
      P [g e1, g e2, g e3, g e4, g e5, g e6] = P [e1, e2, e3, e4, e5, e6]) :
    KempeClosed (fun κ => P κ = true) := by
  intro κ hκ
  obtain ⟨e1, e2, e3, e4, e5, e6, rfl⟩ := prop6_shape κ (hprop _ hκ)
  refine ⟨fun g => by simpa [hperm] using hκ, ?_⟩
  simp only [tableCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  rcases hc _ (mem_words 6 _ rfl (prop6_nz _ _ _ _ _ _ (hprop _ hκ))) with h | h
  · rw [hκ] at h; simp at h
  cases hl : T.lookup [e1, e2, e3, e4, e5, e6] with
  | none => rw [hl] at h; simp at h
  | some w =>
    rw [hl] at h
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hm, hall⟩ := h
    refine ⟨w, hm, fun κ' hκ' => ?_⟩
    have hlen : κ'.length = 6 := by
      rw [length_of_matchg _ _ _ hκ', ← length_of_matchg _ _ _ hm]; rfl
    rcases hall κ' (mem_words 6 κ' hlen
      (fun c hc h0 => matchg_notMem_zero κ' [] w hκ' (h0 ▸ hc))) with h' | h'
    · rw [hκ'] at h'; simp at h'
    · exact h'

theorem hex_closed : KempeClosed (fun κ => hexB κ = true) :=
  closed_of_table hexB hexTable hexCheck hexB_prop hexB_perm

theorem h1_closed : KempeClosed (fun κ => h1B κ = true) :=
  closed_of_table h1B h1Table h1Check h1B_prop h1B_perm

/-! ### Stromquist's open set for `B` -/

theorem kclosed_or {X Y : List Color → Prop} (hX : KempeClosed X) (hY : KempeClosed Y) :
    KempeClosed (fun t => X t ∨ Y t) := by
  intro t ht
  rcases ht with hx | hy
  · obtain ⟨hp, w, hm, hall⟩ := hX t hx
    exact ⟨fun g => Or.inl (hp g), w, hm, fun t' h => Or.inl (hall t' h)⟩
  · obtain ⟨hp, w, hm, hall⟩ := hY t hy
    exact ⟨fun g => Or.inr (hp g), w, hm, fun t' h => Or.inr (hall t' h)⟩

/-- Proper traces of a fixed length. -/
def TrL (k : ℕ) (x : List Color) : Prop := Tr x ∧ x.length = k

theorem kclosed_trL (k : ℕ) : KempeClosed (TrL k) := by
  intro x ⟨hx, hl⟩
  obtain ⟨hp, w, hm, hall⟩ := kclosed_tr x hx
  refine ⟨fun g => ⟨hp g, by simp [hl]⟩, w, hm, fun t h => ⟨hall t h, ?_⟩⟩
  rw [length_of_matchg _ _ _ h, ← length_of_matchg _ _ _ hm, hl]

/-- `W1`: `v1 … v5` four-colored, `v1 ≠ v5`, rest any proper coloring. -/
def W1 (m : ℕ) : List Color → Prop := splice 4 (m + 1) (fun κ => h1B κ = true) (TrL (m + 3))

/-- `W2`: Stromquist's splice of `W_A` with the hexagon set. -/
def W2 (m : ℕ) (WA : List Color → Prop) : List Color → Prop :=
  splice 4 (m + 1) (fun κ => hexB κ = true) WA

def stromquistW (m : ℕ) (WA : List Color → Prop) : List Color → Prop :=
  fun β => W1 m β ∨ W2 m WA β

theorem prop6_len (κ : List Color) (h : prop6 κ = true) : κ.length = 6 := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := prop6_shape κ h; rfl

/-- Finite facts about the hexagon sets. -/
theorem h1_covers : ∀ e1 e2 e3 e4 b a c : Color, h1B [e1, e2, e3, e4, b, a] = true →
    c ∈ [0, e1, e1 + e2, e1 + e2 + e3, e1 + e2 + e3 + e4] := by decide +kernel

theorem hex_forces : ∀ e1 e2 e3 e4 b a c : Color, hexB [e1, e2, e3, e4, b, a] = true →
    c ∉ [0, e1, e1 + e2, e1 + e2 + e3, e1 + e2 + e3 + e4] →
    c = a ∧ c + (e1 + e2 + e3 + e4) = b := by decide +kernel

theorem offs4_four (e1 e2 e3 e4 : Color) (t : List Color) :
    offs4 ([e1, e2, e3, e4] ++ t) = [0, e1, e1 + e2, e1 + e2 + e3, e1 + e2 + e3 + e4] := by
  simp [offs4, add_assoc]

theorem sum_glue : ∀ s b a t : Color, s + b + a = 0 → a + (b + t) = 0 → s + t = 0 := by
  decide

theorem hexW_closed (m : ℕ) {WA : List Color → Prop} (hWA : KempeClosed WA) :
    KempeClosed (stromquistW m WA) :=
  kclosed_or (kclosed_splice h1_closed (kclosed_trL _) (fun x hx => prop6_len x (h1B_prop x hx)))
    (kclosed_splice hex_closed hWA (fun x hx => prop6_len x (hexB_prop x hx)))

theorem take4_drop4 (e1 e2 e3 e4 : Color) (t : List Color) :
    ([e1, e2, e3, e4] ++ t).take 4 = [e1, e2, e3, e4] ∧ ([e1, e2, e3, e4] ++ t).drop 4 = t := by
  simp

/-- Common part: a spliced trace is a proper trace of `B`, and its pieces. -/
theorem splice_parts {m : ℕ} {H : List Color → Bool} {X : List Color → Prop}
    (hH : ∀ κ, H κ = true → prop6 κ = true)
    (hX : ∀ α, X α → AllTr (m + 3) α) {β : List Color}
    (hβ : splice 4 (m + 1) (fun κ => H κ = true) X β) :
    ∃ e1 e2 e3 e4 b a tA, β = [e1, e2, e3, e4] ++ tA ∧ H [e1, e2, e3, e4, b, a] = true ∧
      X (a :: b :: tA) ∧ AllTr (m + 5) β := by
  obtain ⟨tC, tA, a, b, rfl, hCl, hAl, hC, hA⟩ := splice_dest
    (fun x hx => prop6_len x (hH x hx)) (fun x hx => (hX x hx).1) hβ
  rcases tC with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, tC⟩⟩⟩⟩⟩ <;> simp at hCl
  have hC' : H [e1, e2, e3, e4, b, a] = true := by simpa using hC
  refine ⟨e1, e2, e3, e4, b, a, tA, rfl, hC', hA, ?_⟩
  have hp := hH _ hC'
  have hnz := prop6_nz _ _ _ _ _ _ hp
  simp only [prop6, decide_eq_true_eq] at hp
  obtain ⟨hAl', hAnz, hAs⟩ := hX _ hA
  refine ⟨by simp; omega, ?_, ?_⟩
  · intro c hc
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hc
    · exact hnz _ (by simp)
    · exact hnz _ (by simp)
    · exact hnz _ (by simp)
    · exact hnz _ (by simp)
    · exact hAnz c (by simp [hc])
  · simp only [List.sum_cons] at hAs
    simp only [List.cons_append, List.nil_append, List.sum_cons]
    have := sum_glue (e1 + e2 + e3 + e4) b a tA.sum (by
      have h := hp.2.2.2.2.2.2; simpa [add_assoc] using h) hAs
    simpa [add_assoc] using this

/-- **Stromquist's set is open and complementary to `B`.**  `W = W1 ∪ W2` is Kempe-closed and
none of its traces extends into the 3-extension `B`. -/
theorem stromquistW_open (m : ℕ) (PA WA : List Color → Prop) (hWA : KempeClosed WA)
    (hWAp : ∀ α, WA α → AllTr (m + 3) α ∧ ¬ PA α) :
    KempeClosed (stromquistW m WA) ∧
      ∀ β, stromquistW m WA β → AllTr (m + 5) β ∧ ¬ ext3 PA β := by
  refine ⟨hexW_closed m hWA, fun β hβ => ?_⟩
  rcases hβ with h1 | h2
  · obtain ⟨e1, e2, e3, e4, b, a, tA, rfl, hC, -, hAll⟩ :=
      splice_parts h1B_prop (fun α hα => ⟨hα.2, fun c hc h0 => hα.1.1 (h0 ▸ hc), hα.1.2⟩) h1
    refine ⟨hAll, fun ⟨c, hc, _⟩ => hc ?_⟩
    rw [offs4_four]; exact h1_covers e1 e2 e3 e4 b a c hC
  · obtain ⟨e1, e2, e3, e4, b, a, tA, rfl, hC, hA, hAll⟩ :=
      splice_parts hexB_prop (fun α hα => (hWAp α hα).1) h2
    refine ⟨hAll, fun ⟨c, hc, hP⟩ => ?_⟩
    rw [offs4_four] at hc
    obtain ⟨rfl, hb⟩ := hex_forces e1 e2 e3 e4 b a c hC hc
    obtain ⟨-, -⟩ := take4_drop4 e1 e2 e3 e4 tA
    have e : ([e1, e2, e3, e4] ++ tA).take 4 = [e1, e2, e3, e4] := (take4_drop4 _ _ _ _ _).1
    have e' : ([e1, e2, e3, e4] ++ tA).drop 4 = tA := (take4_drop4 _ _ _ _ _).2
    rw [e, e'] at hP
    simp only [List.sum_cons, List.sum_nil, add_zero] at hP
    have hb' : c + (e1 + (e2 + (e3 + e4))) = b := by rw [← hb]; simp only [add_assoc]
    rw [hb'] at hP
    exact (hWAp _ hA).2 hP

/-- The completeness statement (Stromquist's case analysis; the thesis proof of it misses
the fan from a far vertex; proved in `StromquistThm4`). -/
def WComplete (m : ℕ) : Prop :=
  ∀ WA : List Color → Prop, (∀ α, WA α → AllTr (m + 3) α) → CStarComplete WA (m + 3) →
    CStarComplete (stromquistW m WA) (m + 5)

/-- **Stromquist's Theorem 4** (3-extension keeps C*-irreducibility), trace layer, from the
completeness statement. -/
theorem thm4_of_complete (m : ℕ) (hcomp : WComplete m) (PA : List Color → Prop)
    (h : CStarIrred PA (m + 3)) : CStarIrred (ext3 PA) (m + 5) := by
  obtain ⟨U, hU, hUp, hUc⟩ := h
  obtain ⟨hcl, hprops⟩ := stromquistW_open m PA U hU hUp
  exact ⟨stromquistW m U, hcl, hprops, hcomp U (fun α hα => (hUp α hα).1) hUc⟩

end Stromquist
end FourColor
