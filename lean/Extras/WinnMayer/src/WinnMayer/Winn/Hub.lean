-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import WinnMayer.Mayer.MHub
import WinnMayer.L2.Sound
import WinnMayer.Winn.SoundW6

/-!
# Winn's lemma: presentations

`WinnHub G x`: a dart of a minimal counter-example whose face has no neighbor of arity >= 7
(every spoke has arity at most 6).  A part closes by reducibility (the Mayer quiz tree or the L₂ quiz
tree, both sound), by forcing a spoke of arity >= 7 (`spokeBig`), or by splitting a range.
No discharging rules.
-/

namespace FourColor.WinnMayer.Winn

open FourColor FourColor.Hypermap FourColor.WinnMayer.Mayer

structure WinnHub {D : Type} [Finite D] (G : Hypermap D) (x : D) : Prop where
  mce : G.MinimalCounterExample
  pentagonal : G.Pentagonal
  small : ∀ j, G.arity (G.edge (G.face^[j] x)) ≤ 6
  notAll6 : G.arity x = 6 → ∃ j < 6, G.arity (G.edge (G.face^[j] x)) ≠ 6

def SuccessfulW (p : Part) : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), WinnHub G x → ¬ G.ExactFitp x p

def ForcedPartW (p₀ p : Part) : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), WinnHub G x → G.ExactFitp x p₀ → G.ExactFitp x p

def SucceedsInW (p₀ p : Part) : Prop := ForcedPartW p₀ p → SuccessfulW p

/-- Some spoke is forced to arity at least 7. -/
def spokeBig (p : Part) : Bool := (List.range p.size).any fun j => big 7 (spokeR j p)

theorem succeedW_by_reducibility {p₀ p : Part} (h : redpart mayerQuizTree p = true) :
    SucceedsInW p₀ p := by
  intro _ D _ G x hx
  exact mayerRedpart_sound G hx.mce x p h

theorem succeedW_by_reducibility2 {p₀ p : Part} (h : L2.l2Redpart p = true) : SucceedsInW p₀ p := by
  intro _ D _ G x hx
  exact L2.l2Redpart_sound G hx.mce x p h

theorem succeedW_by_big {p₀ p : Part} (h : spokeBig p = true) : SucceedsInW p₀ p := by
  intro _ D _ G x hx hfit
  unfold spokeBig at h
  rw [List.any_eq_true] at h
  obtain ⟨j, -, hj⟩ := h
  have := fit_spokeR hx.pentagonal (G.fitp_drop j hfit.2) (by rw [← spokeR_drop]; exact hj)
  have := hx.small j
  omega

theorem succeedW_by_reducibility3 {p₀ p : Part} (h : redpart w6QuizTree p = true) :
    SucceedsInW p₀ p := by
  intro _ D _ G x hx
  exact w6Redpart_sound G hx.mce x p h

/-- A hub of arity 6 whose six spokes are all forced to arity exactly 6. -/
def allSix (p : Part) : Bool :=
  p.size == 6 && (List.range 6).all fun j => decide ((spokeR j p).lo = 6 ∧ (spokeR j p).hi = 6)

theorem fit_spoke_six {D : Type} {G : Hypermap D} {q : Part} {y : D} (hf : G.Fitp y q)
    (h : (spokeR 0 q).lo = 6 ∧ (spokeR 0 q).hi = 6) : G.arity (G.edge y) = 6 := by
  have key : ∀ (r : PRange) (a : ℕ), r.Mem a → r.lo = 6 → r.hi = 6 → a = 6 := by
    intro r a hm h1 h2
    unfold PRange.Mem at hm
    rw [h1, h2] at hm
    omega
  cases q with
  | nil => exact absurd h.1 (by decide)
  | cons s hh p => exact key _ _ hf.1 h.1 h.2
  | cons6 hh f p => exact key _ _ hf.1 h.1 h.2
  | cons7 hh f1 f2 p => exact key _ _ hf.1 h.1 h.2
  | cons8 hh f1 f2 f3 p => exact key _ _ hf.1 h.1 h.2

theorem succeedW_by_allSix {p₀ p : Part} (h : allSix p = true) : SucceedsInW p₀ p := by
  intro _ D _ G x hx hfit
  unfold allSix at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨hs, hall⟩ := h
  have h6 : G.arity x = 6 := by rw [hfit.1, hs]
  obtain ⟨j, hj, hne⟩ := hx.notAll6 h6
  exact hne (fit_spoke_six (G.fitp_drop j hfit.2) (by rw [← spokeR_drop]; exact hall j hj))

theorem succeedW_by_split (i : SubpartLoc) (j k : ℕ) (lo : Bool) {p₀ p : Part}
    (hgs : Part.GoodSplit i j k p)
    (hl : SucceedsInW
      (if Part.GoodSplit i j k p₀ then Part.splitPart i j k lo p₀
        else Part.splitPart i j k lo p) (Part.splitPart i j k lo p))
    (hr : SuccessfulW
      (if Part.GoodSplit i j k p₀ then Part.splitPart i j k lo p₀
        else Part.splitPart i j k lo p) →
      SucceedsInW p₀ (Part.splitPart i j k (!lo) p)) :
    SucceedsInW p₀ p := by
  intro hforced
  have hp0lpl : ForcedPartW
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
  have hplok : SuccessfulW (Part.splitPart i j k lo p) := hl hp0lpl
  have hprok : SuccessfulW (Part.splitPart i j k (!lo) p) := by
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

theorem excludeW {n : ℕ} (h : SucceedsInW (Part.free n) (Part.free n))
    {D : Type} [Finite D] (G : Hypermap D) (x : D) (hx : WinnHub G x) : G.arity x ≠ n := by
  intro harity
  refine h (fun _ _ _ hfit => hfit) G x hx ?_
  rw [← harity]
  exact G.exact_fitp_free hx.pentagonal x

end FourColor.WinnMayer.Winn
