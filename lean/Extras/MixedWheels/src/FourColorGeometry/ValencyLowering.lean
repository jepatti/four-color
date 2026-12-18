-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Chromogram

/-!
# Valency lowering keeps D-reducibility (Allaire–Swart 1978, Thm 7.1): trace layer

Stated against the port's own Kempe semantics (`matchg`, `KempeClosed`,
`KempeCoclosure` from `FourColor.Chromogram`), on edge-color traces of the ring.

Lowering a valency digit deletes one ring face `q` (between faces colored `a'`, `c'`).
In trace terms (ring listed starting at the lowered spot):

* **m1** (digit `L → L-1`): the two trace entries `a, b` on either side of `q` become the
  single entry `a + b` (`proj1`).  They differ since the neighbors of `q` differ.
* **m2** (digit `3 → 1`): `q` is deleted and its two neighbors, which then have the
  same color, are merged: the trace entries `a, a` disappear (`proj2`).

`coclosure_transfer` is the general argument: if every coloring of the big patch
restricts to one of the small patch (`hPQ`, the geometric "Step 0"; only needed on `Dom`), the projection
commutes with color permutations, and every chromogram of a projected trace lifts
to a chromogram of the trace whose matches all project back (`hlift`), then the
Kempe co-closure is carried along the projection.  `lift1` / `lift2` prove `hlift`
for m1 / m2.  `dreducible_lower1` / `dreducible_lower2` give the D-reducibility
statement.

What is NOT in this file: the hypermap surgery that proves `hPQ` for the port's
configuration maps (`cfmap`), and rotation of the ring to the lowered spot.
-/

namespace FourColor
namespace ValencyLowering

open Color

/-! ### Local copy of the port's `gramNeg` (it lives in `FourColor.Kempe`,
which pulls in the hypermap development; copied to keep this file light). -/

/-- Negate the bit of the first unmatched `pop`, in a context of `n` open chords. -/
def negRec : ℕ → Chromogram → Chromogram
  | _, [] => []
  | n, .push :: w => .push :: negRec (n + 1) w
  | n, .skip :: w => .skip :: negRec n w
  | 0, .pop0 :: w => .pop1 :: w
  | 0, .pop1 :: w => .pop0 :: w
  | n + 1, .pop0 :: w => .pop0 :: negRec n w
  | n + 1, .pop1 :: w => .pop1 :: negRec n w

theorem matchg_negRec : ∀ (w : Chromogram) (et : List Color) (lb : List Bool)
    (b₀ : Bool),
    matchg (lb ++ [b₀]) et (negRec lb.length w) = matchg (lb ++ [!b₀]) et w := by
  intro w
  induction w with
  | nil =>
    intro et lb b₀
    cases et with
    | nil => cases lb <;> rfl
    | cons e et => rfl
  | cons s w ih =>
    intro et lb b₀
    cases et with
    | nil => cases s <;> cases lb <;> rfl
    | cons e et =>
      cases s with
      | push =>
        cases e with
        | c0 => rfl
        | c1 => rfl
        | c2 => simpa [negRec, matchg, matchStep] using ih et (false :: lb) b₀
        | c3 => simpa [negRec, matchg, matchStep] using ih et (true :: lb) b₀
      | skip =>
        cases e with
        | c0 => rfl
        | c1 => simpa [negRec, matchg, matchStep] using ih et lb b₀
        | c2 => rfl
        | c3 => rfl
      | pop0 =>
        cases lb with
        | nil => cases e <;> cases b₀ <;> rfl
        | cons b lb =>
          cases e with
          | c0 => rfl
          | c1 => rfl
          | c2 => cases b <;> simpa [negRec, matchg, matchStep] using ih et lb b₀
          | c3 => cases b <;> simpa [negRec, matchg, matchStep] using ih et lb b₀
      | pop1 =>
        cases lb with
        | nil => cases e <;> cases b₀ <;> rfl
        | cons b lb =>
          cases e with
          | c0 => rfl
          | c1 => rfl
          | c2 => cases b <;> simpa [negRec, matchg, matchStep] using ih et lb b₀
          | c3 => cases b <;> simpa [negRec, matchg, matchStep] using ih et lb b₀

theorem matchg_neg (b₀ : Bool) (et : List Color) (w : Chromogram) :
    matchg [b₀] et (negRec 0 w) = matchg [!b₀] et w :=
  matchg_negRec w et [] b₀

/-! ### Addition table for `simp` -/

@[simp] private theorem t11 : (c1 + c1 : Color) = c0 := by decide
@[simp] private theorem t12 : (c1 + c2 : Color) = c3 := by decide
@[simp] private theorem t13 : (c1 + c3 : Color) = c2 := by decide
@[simp] private theorem t21 : (c2 + c1 : Color) = c3 := by decide
@[simp] private theorem t22 : (c2 + c2 : Color) = c0 := by decide
@[simp] private theorem t23 : (c2 + c3 : Color) = c1 := by decide
@[simp] private theorem t31 : (c3 + c1 : Color) = c2 := by decide
@[simp] private theorem t32 : (c3 + c2 : Color) = c1 := by decide
@[simp] private theorem t33 : (c3 + c3 : Color) = c0 := by decide
@[simp] private theorem t0x (c : Color) : (c0 + c : Color) = c := by cases c <;> decide
@[simp] private theorem tx0 (c : Color) : (c + c0 : Color) = c := by cases c <;> decide

/-! ### The general transfer argument -/

/-- **Co-closure transfer.**  `Dom` is the set of big-patch traces where the projection
is meant to be used. -/
theorem coclosure_transfer {P Q Dom : List Color → Prop} (proj : List Color → List Color)
    (hPQ : ∀ κ, Dom κ → P κ → Q (proj κ))
    (hperm : ∀ (g : EdgePerm) κ, proj (κ.map g) = (proj κ).map g)
    (hdom : ∀ (g : EdgePerm) κ, Dom κ → Dom (κ.map g))
    (hlift : ∀ κ, Dom κ → ∀ w', matchg [] (proj κ) w' = true →
      ∃ w, matchg [] κ w = true ∧
        ∀ κ'', matchg [] κ'' w = true → Dom κ'' ∧ matchg [] (proj κ'') w' = true)
    {κ : List Color} (hκ : Dom κ) (h : KempeCoclosure P κ) :
    KempeCoclosure Q (proj κ) := by
  intro P' hP' hPκ
  have hcl : KempeClosed (fun x => Dom x ∧ P' (proj x)) := by
    intro x ⟨hx, hPx⟩
    obtain ⟨hperm', w', hm, hall⟩ := hP' _ hPx
    refine ⟨fun g => ⟨hdom g x hx, by rw [hperm]; exact hperm' g⟩, ?_⟩
    obtain ⟨w, hw, hw'⟩ := hlift x hx w' hm
    exact ⟨w, hw, fun y hy => ⟨(hw' y hy).1, hall _ (hw' y hy).2⟩⟩
  obtain ⟨κ', h1, hd, h2⟩ := h _ hcl ⟨hκ, hPκ⟩
  exact ⟨proj κ', hPQ _ hd h1, h2⟩

/-! ### m1: digit `L → L - 1` -/

/-- Delete one ring face: its two trace entries are replaced by their sum. -/
def proj1 : List Color → List Color
  | a :: b :: t => (a + b) :: t
  | l => l

/-- Traces where `proj1` is used: the two entries are non-zero and different. -/
def Dom1 (κ : List Color) : Prop :=
  ∃ a b t, κ = a :: b :: t ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b

theorem proj1_perm (g : EdgePerm) : ∀ κ : List Color, proj1 (κ.map g) = (proj1 κ).map g
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by simp [proj1]

theorem dom1_perm (g : EdgePerm) (κ : List Color) (h : Dom1 κ) : Dom1 (κ.map g) := by
  obtain ⟨a, b, t, rfl, ha, hb, hab⟩ := h
  refine ⟨g a, g b, t.map g, rfl, ?_, ?_, ?_⟩
  · simpa using ha
  · simpa using hb
  · exact fun h => hab (EdgePerm.apply_injective g h)

/-- Any trace matching `push :: pop1 :: v` starts with two different chord colors. -/
private theorem match_push_pop1 (v : Chromogram) :
    ∀ κ : List Color, matchg [] κ (.push :: .pop1 :: v) = true →
      Dom1 κ ∧ matchg [] (proj1 κ) (.skip :: v) = true
  | [] => by simp [matchg]
  | [x] => by cases x <;> simp [matchg, matchStep]
  | x :: y :: t => by
    cases x <;> cases y <;> simp [matchg, matchStep, Dom1, proj1]

/-- Any trace matching `skip :: push :: negRec 0 v` starts `c1, y`; its projection
matches `push :: v`. -/
private theorem match_skip_push (v : Chromogram) :
    ∀ κ : List Color, matchg [] κ (.skip :: .push :: negRec 0 v) = true →
      Dom1 κ ∧ matchg [] (proj1 κ) (.push :: v) = true
  | [] => by simp [matchg]
  | [x] => by cases x <;> simp [matchg, matchStep]
  | x :: y :: t => by
    cases x <;> cases y <;> simp [matchg, matchStep, Dom1, proj1, matchg_neg]

private theorem match_push_skip (v : Chromogram) :
    ∀ κ : List Color, matchg [] κ (.push :: .skip :: negRec 0 v) = true →
      Dom1 κ ∧ matchg [] (proj1 κ) (.push :: v) = true
  | [] => by simp [matchg]
  | [x] => by cases x <;> simp [matchg, matchStep]
  | x :: y :: t => by
    cases x <;> cases y <;> simp [matchg, matchStep, Dom1, proj1, matchg_neg]

/-- **Chromogram lift for m1.** -/
theorem lift1 (κ : List Color) (hκ : Dom1 κ) (w' : Chromogram)
    (hm : matchg [] (proj1 κ) w' = true) :
    ∃ w, matchg [] κ w = true ∧
      ∀ κ'', matchg [] κ'' w = true → Dom1 κ'' ∧ matchg [] (proj1 κ'') w' = true := by
  obtain ⟨a, b, t, rfl, ha, hb, hab⟩ := hκ
  cases w' with
  | nil => simp [proj1, matchg] at hm
  | cons s v =>
    cases a <;> cases b <;> simp at ha hb hab <;>
      cases s <;> simp [proj1, matchg, matchStep] at hm
    -- (c1, c2): sum c3, s = push
    · exact ⟨_, by simpa [matchg, matchStep, matchg_neg] using hm, match_skip_push v⟩
    · exact ⟨_, by simpa [matchg, matchStep, matchg_neg] using hm, match_skip_push v⟩
    · exact ⟨_, by simpa [matchg, matchStep, matchg_neg] using hm, match_push_skip v⟩
    · exact ⟨_, by simpa [matchg, matchStep] using hm, match_push_pop1 v⟩
    · exact ⟨_, by simpa [matchg, matchStep, matchg_neg] using hm, match_push_skip v⟩
    · exact ⟨_, by simpa [matchg, matchStep] using hm, match_push_pop1 v⟩

/-! ### m2: digit `3 → 1` -/

/-- Delete one ring face and merge its two (equally colored) neighbors: the two equal
trace entries disappear. -/
def proj2 : List Color → List Color
  | _ :: _ :: t => t
  | l => l

def Dom2 (κ : List Color) : Prop := ∃ a t, κ = a :: a :: t ∧ a ≠ 0

theorem proj2_perm (g : EdgePerm) : ∀ κ : List Color, proj2 (κ.map g) = (proj2 κ).map g
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem dom2_perm (g : EdgePerm) (κ : List Color) (h : Dom2 κ) : Dom2 (κ.map g) := by
  obtain ⟨a, t, rfl, ha⟩ := h
  exact ⟨g a, t.map g, rfl, by simpa using ha⟩

private theorem match_skip_skip (v : Chromogram) :
    ∀ κ : List Color, matchg [] κ (.skip :: .skip :: v) = true →
      Dom2 κ ∧ matchg [] (proj2 κ) v = true
  | [] => by simp [matchg]
  | [x] => by cases x <;> simp [matchg, matchStep]
  | x :: y :: t => by
    cases x <;> cases y <;> simp [matchg, matchStep, Dom2, proj2]

private theorem match_push_pop0 (v : Chromogram) :
    ∀ κ : List Color, matchg [] κ (.push :: .pop0 :: v) = true →
      Dom2 κ ∧ matchg [] (proj2 κ) v = true
  | [] => by simp [matchg]
  | [x] => by cases x <;> simp [matchg, matchStep]
  | x :: y :: t => by
    cases x <;> cases y <;> simp [matchg, matchStep, Dom2, proj2]

/-- **Chromogram lift for m2.** -/
theorem lift2 (κ : List Color) (hκ : Dom2 κ) (w' : Chromogram)
    (hm : matchg [] (proj2 κ) w' = true) :
    ∃ w, matchg [] κ w = true ∧
      ∀ κ'', matchg [] κ'' w = true → Dom2 κ'' ∧ matchg [] (proj2 κ'') w' = true := by
  obtain ⟨a, t, rfl, ha⟩ := hκ
  cases a
  · simp at ha
  · exact ⟨_, by simpa [proj2, matchg, matchStep] using hm, match_skip_skip w'⟩
  · exact ⟨_, by simpa [proj2, matchg, matchStep] using hm, match_push_pop0 w'⟩
  · exact ⟨_, by simpa [proj2, matchg, matchStep] using hm, match_push_pop0 w'⟩

/-! ### D-reducibility statements

`AllTr n κ`: `κ` is a candidate ring trace of length `n` (non-zero entries, sum zero).
"D-reducible" = every candidate trace is in the Kempe co-closure of the colorable ones. -/

def AllTr (n : ℕ) (κ : List Color) : Prop :=
  κ.length = n ∧ (∀ c ∈ κ, c ≠ 0) ∧ κ.sum = 0

/-- Every non-zero color is a sum of two different non-zero colors. -/
private theorem split_color : ∀ e : Color, e ≠ 0 →
    ∃ a b : Color, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a + b = e := by decide

/-- **Valency lowering m1 (trace layer).**  If the big patch (ring `n + 1`) is
D-reducible and every coloring of it restricts to one of the lowered patch, the
lowered patch (ring `n`) is D-reducible. -/
theorem dreducible_lower1 {P Q : List Color → Prop} {n : ℕ}
    (hPQ : ∀ κ, Dom1 κ → P κ → Q (proj1 κ))
    (hK : ∀ κ, AllTr (n + 1) κ → KempeCoclosure P κ) :
    ∀ μ, AllTr n μ → 0 < n → KempeCoclosure Q μ := by
  intro μ ⟨hlen, hnz, hsum⟩ hn
  obtain ⟨e, t, rfl⟩ : ∃ e t, μ = e :: t := by
    cases μ with
    | nil => simp at hlen; omega
    | cons e t => exact ⟨e, t, rfl⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := split_color e (hnz e (by simp))
  have hdom : Dom1 (a :: b :: t) := ⟨a, b, t, rfl, ha, hb, hab⟩
  have hall : AllTr (n + 1) (a :: b :: t) := by
    refine ⟨by simpa using hlen, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · exact ha
      · exact hb
      · exact hnz c (by simp [hc])
    · simpa [add_assoc] using hsum
  exact coclosure_transfer proj1 hPQ proj1_perm dom1_perm lift1 hdom (hK _ hall)

/-- **Valency lowering m2 (trace layer).**  Ring `n + 2` to ring `n`. -/
theorem dreducible_lower2 {P Q : List Color → Prop} {n : ℕ}
    (hPQ : ∀ κ, Dom2 κ → P κ → Q (proj2 κ))
    (hK : ∀ κ, AllTr (n + 2) κ → KempeCoclosure P κ) :
    ∀ μ, AllTr n μ → KempeCoclosure Q μ := by
  intro μ ⟨hlen, hnz, hsum⟩
  have hdom : Dom2 (c1 :: c1 :: μ) := ⟨c1, μ, rfl, by decide⟩
  have hall : AllTr (n + 2) (c1 :: c1 :: μ) := by
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · decide
      · decide
      · exact hnz c hc
    · have : (c1 + c1 : Color) = 0 := by decide
      simp [hsum, ← add_assoc, this]
  exact coclosure_transfer proj2 hPQ proj2_perm dom2_perm lift2 hdom (hK _ hall)

/-! ### Negative controls -/

/-- Without the parity flip (`negRec`) the m1 lift is wrong: the trace `c1 c2 c2 c1`
projects to `c3 c2 c1`, which matches `push pop1 skip`, but the unflipped lift
`skip push pop1 skip` does not match the original trace. -/
example : matchg [] (proj1 [c1, c2, c2, c1]) [.push, .pop1, .skip] = true := by decide
example : matchg [] [c1, c2, c2, c1] [.skip, .push, .pop1, .skip] = false := by decide
example : matchg [] [c1, c2, c2, c1] (.skip :: .push :: negRec 0 [.pop1, .skip])
    = true := by decide

/-- m2 needs the merged ends to have the same color: with different entries the
projected trace has odd parity and matches nothing. -/
example : ∀ w : Chromogram, w.length = 2 → matchg [] (proj2 [c1, c2, c3, c1]) w = false := by
  intro w hw
  match w, hw with
  | [s₁, s₂], _ => cases s₁ <;> cases s₂ <;> decide

end ValencyLowering
end FourColor
