-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import WinnMayer.Sound

/-!
# Presentations without discharging rules

The presentation vocabulary of the port (`Successful`, `ForcedPart`, `SucceedsIn`,
the split step), restated for hubs of a minimal counter-example whose faces all
have arity at most `c`.  No charge condition: a hub is any face, so no discharge
rule enters this proof.  A part closes by reducibility (`freeRedpart`) or because
it forces a face above the degree bound.
-/

namespace FourColor.WinnMayer

open FourColor FourColor.Hypermap

/-- A face of a minimal counter-example all of whose faces have arity at most `c`. -/
structure MaxHub {D : Type} [Finite D] (c : ℕ) (G : Hypermap D) (x : D) : Prop where
  mce : G.MinimalCounterExample
  pentagonal : G.Pentagonal
  hmax : ∀ y, G.arity y ≤ c

def SuccessfulC (c : ℕ) (p : Part) : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), MaxHub c G x → ¬ G.ExactFitp x p

def ForcedPartC (c : ℕ) (p₀ p : Part) : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), MaxHub c G x →
    G.ExactFitp x p₀ → G.ExactFitp x p

def SucceedsInC (c : ℕ) (p₀ p : Part) : Prop := ForcedPartC c p₀ p → SuccessfulC c p

instance (i : SubpartLoc) (j k : ℕ) (p : Part) : Decidable (Part.GoodSplit i j k p) := by
  unfold Part.GoodSplit
  split
  all_goals infer_instance

theorem splitCond_not (lo : Bool) (k n : ℕ) :
    PRange.SplitCond (!lo) k n ↔ ¬ PRange.SplitCond lo k n := by
  cases lo
  · simp only [PRange.SplitCond, Bool.not_false, Bool.cond_true, Bool.cond_false]
    omega
  · simp only [PRange.SplitCond, Bool.not_true, Bool.cond_true, Bool.cond_false]
    omega

/-- Reducibility step. -/
theorem succeedC_by_reducibility {c : ℕ} {p₀ p : Part} (h : freeRedpart p = true) :
    SucceedsInC c p₀ p := by
  intro _ D _ G x hx
  exact freeRedpart_sound G hx.mce x p h

/-- The split step. -/
theorem succeedC_by_split {c : ℕ} (i : SubpartLoc) (j k : ℕ) (lo : Bool) {p₀ p : Part}
    (hgs : Part.GoodSplit i j k p)
    (hl : SucceedsInC c
      (if Part.GoodSplit i j k p₀ then Part.splitPart i j k lo p₀
        else Part.splitPart i j k lo p) (Part.splitPart i j k lo p))
    (hr : SuccessfulC c
      (if Part.GoodSplit i j k p₀ then Part.splitPart i j k lo p₀
        else Part.splitPart i j k lo p) →
      SucceedsInC c p₀ (Part.splitPart i j k (!lo) p)) :
    SucceedsInC c p₀ p := by
  intro hforced
  have hp0lpl : ForcedPartC c
      (if Part.GoodSplit i j k p₀ then Part.splitPart i j k lo p₀
        else Part.splitPart i j k lo p) (Part.splitPart i j k lo p) := by
    intro D _ G x hx hfit
    by_cases hgs0 : Part.GoodSplit i j k p₀
    · simp only [hgs0, ite_true] at hfit
      rw [G.exact_fitp_split hx.pentagonal i j k p₀ hgs0 lo x] at hfit
      rw [G.exact_fitp_split hx.pentagonal i j k p hgs lo x]
      exact ⟨hfit.1, hforced G x hx hfit.2⟩
    · simp only [hgs0, ite_false] at hfit
      exact hfit
  have hplok : SuccessfulC c (Part.splitPart i j k lo p) := hl hp0lpl
  have hprok : SuccessfulC c (Part.splitPart i j k (!lo) p) := by
    refine hr (fun G x hx hfit => hplok G x hx (hp0lpl G x hx hfit)) ?_
    intro D _ G x hx hfit
    have h1 := hplok G x hx
    rw [G.exact_fitp_split hx.pentagonal i j k p hgs lo x] at h1
    rw [G.exact_fitp_split hx.pentagonal i j k p hgs (!lo) x]
    have h2 : G.ExactFitp x p := hforced G x hx hfit
    exact ⟨(splitCond_not lo k _).mpr fun hc => h1 ⟨hc, h2⟩, h2⟩
  intro D _ G x hx hfit
  have h1 := hplok G x hx
  have h2 := hprok G x hx
  rw [G.exact_fitp_split hx.pentagonal i j k p hgs lo x] at h1
  rw [G.exact_fitp_split hx.pentagonal i j k p hgs (!lo) x] at h2
  by_cases hc : PRange.SplitCond lo k (G.arity (i.dart G (G.face^[j] x)))
  · exact h1 ⟨hc, hfit⟩
  · exact h2 ⟨(splitCond_not lo k _).mpr hc, hfit⟩

/-- Every range of the part starts at most at `c` (spokes of known fans count). -/
def Part.maxOk (c : ℕ) : Part → Bool
  | .nil => true
  | .cons s h p => decide (s.lo ≤ c) && decide (h.lo ≤ c) && Part.maxOk c p
  | .cons6 h f1 p => decide (6 ≤ c) && decide (h.lo ≤ c) && decide (f1.lo ≤ c) && Part.maxOk c p
  | .cons7 h f1 f2 p => decide (7 ≤ c) && decide (h.lo ≤ c) && decide (f1.lo ≤ c) &&
      decide (f2.lo ≤ c) && Part.maxOk c p
  | .cons8 h f1 f2 f3 p => decide (8 ≤ c) && decide (h.lo ≤ c) && decide (f1.lo ≤ c) &&
      decide (f2.lo ≤ c) && decide (f3.lo ≤ c) && Part.maxOk c p

theorem maxOk_of_fitp {D : Type} {G : Hypermap D} {c : ℕ} (hmax : ∀ y, G.arity y ≤ c) :
    ∀ (p : Part) (x : D), G.Fitp x p → Part.maxOk c p = true := by
  intro p
  induction p with
  | nil => intro _ _; rfl
  | cons s h p ih =>
    intro x hf
    simp only [Fitp] at hf
    simp only [Part.maxOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨le_trans hf.1.1 (hmax _), le_trans hf.2.1.1 (hmax _)⟩, ih _ hf.2.2⟩
  | cons6 h f1 p ih =>
    intro x hf
    simp only [Fitp] at hf
    simp only [Part.maxOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨le_trans hf.1.1 (hmax _), le_trans hf.2.1.1 (hmax _)⟩, le_trans hf.2.2.1.1 (hmax _)⟩,
      ih _ hf.2.2.2⟩
  | cons7 h f1 f2 p ih =>
    intro x hf
    simp only [Fitp] at hf
    simp only [Part.maxOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨le_trans hf.1.1 (hmax _), le_trans hf.2.1.1 (hmax _)⟩, le_trans hf.2.2.1.1 (hmax _)⟩,
      le_trans hf.2.2.2.1.1 (hmax _)⟩, ih _ hf.2.2.2.2⟩
  | cons8 h f1 f2 f3 p ih =>
    intro x hf
    simp only [Fitp] at hf
    simp only [Part.maxOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨le_trans hf.1.1 (hmax _), le_trans hf.2.1.1 (hmax _)⟩, le_trans hf.2.2.1.1 (hmax _)⟩,
      le_trans hf.2.2.2.1.1 (hmax _)⟩, le_trans hf.2.2.2.2.1.1 (hmax _)⟩, ih _ hf.2.2.2.2.2⟩

/-- A part that forces a face above the degree bound fits no hub under that bound. -/
theorem succeedC_by_max {c : ℕ} {p₀ p : Part} (h : Part.maxOk c p = false) : SucceedsInC c p₀ p := by
  intro _ D _ G x hx hfit
  have := maxOk_of_fitp hx.hmax p x hfit.2
  rw [h] at this
  exact Bool.false_ne_true this

/-- A bounded presentation for the free part of arity `n` excludes bounded hubs of that arity. -/
theorem excludeC {c n : ℕ} (h : SucceedsInC c (Part.free n) (Part.free n))
    {D : Type} [Finite D] (G : Hypermap D) (x : D) (hx : MaxHub c G x) : G.arity x ≠ n := by
  intro harity
  refine h (fun _ _ _ hfit => hfit) G x hx ?_
  rw [← harity]
  exact G.exact_fitp_free hx.pentagonal x

end FourColor.WinnMayer
