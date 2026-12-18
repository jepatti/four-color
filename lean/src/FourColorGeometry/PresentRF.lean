-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Present
import FourColorGeometry.PresentR

/-!
# Receiver presentations (copy of the port's presentation vocabulary for `rscore`)

A hub is valid when `0 < rscore (symmetrizeDrules base) x`: charge plus donor inflow positive. A successful
receiver presentation of arity `n` shows `rscore ≤ 0` at every hub of arity `n`.
-/

namespace FourColor.RecvPres

open FourColor

variable {s : List Part}

open Hypermap

/-- A hub of a counter-example: a dart of a minimal counter-example whose face
carries a positive charge.

The reference's `valid_hub` has only the first and third fields; pentagonality
is a theorem about minimal counter-examples (`min_arity` of `birkhoff.v`).
Until that file is ported it travels with the hub. -/
structure ValidHub (s : List Part) {D : Type} [Finite D] (G : Hypermap D) (x : D) : Prop where
  /-- The map is a minimal counter-example. -/
  mce : G.MinimalCounterExample
  /-- Every face has at least five sides. -/
  pentagonal : G.Pentagonal
  /-- The face of the dart carries a positive charge. -/
  sizes : ∀ p ∈ s, 0 < p.size
  /-- charge plus possible inflow is positive -/
  pos : 0 < G.rscore (symmetrizeDrules s) x

/-- No hub of a counter-example fits the part exactly. -/
def Successful (s : List Part) (p : Part) : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), ValidHub s G x → ¬ G.ExactFitp x p

/-- Every hub fitting `p₀` also fits `p`. -/
def ForcedPart (s : List Part) (p₀ p : Part) : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), ValidHub s G x →
    G.ExactFitp x p₀ → G.ExactFitp x p

/-- The shape of a presentation subgoal: `p` is successful as soon as it is
forced by the more general part `p₀`. -/
def SucceedsIn (s : List Part) (p₀ p : Part) : Prop := ForcedPart s p₀ p → Successful s p

/-- Assuming `Red`, no hub of a counter-example has arity `n`. -/
def ExcludedArity (s : List Part) (Red : Prop) (n : ℕ) : Prop :=
  Red → ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), ValidHub s G x → G.arity x ≠ n

/-- Starting a presentation: a successful presentation for the free part of
arity `n` excludes that arity. -/
theorem exclude_arity {Red : Prop} (n : ℕ)
    (h : Red → SucceedsIn s (Part.free n) (Part.free n)) : ExcludedArity s Red n := by
  intro hred D _ G x hx harity
  refine h hred (fun _ _ _ hfit => hfit) G x hx ?_
  rw [← harity]
  exact G.exact_fitp_free hx.pentagonal x

/-! ### Splitting an arity range -/



/-- A `Pcase` step: splitting the arity range at one location of the part
replaces the goal by the two halves, the second of which may use the first as
an extra hypothesis. -/
theorem succeed_by_split (i : SubpartLoc) (j k : ℕ) (lo : Bool) {p₀ p : Part}
    (hgs : Part.GoodSplit i j k p)
    (hl : SucceedsIn s
      (if Part.GoodSplit i j k p₀ then Part.splitPart i j k lo p₀
        else Part.splitPart i j k lo p) (Part.splitPart i j k lo p))
    (hr : Successful s
      (if Part.GoodSplit i j k p₀ then Part.splitPart i j k lo p₀
        else Part.splitPart i j k lo p) →
      SucceedsIn s p₀ (Part.splitPart i j k (!lo) p)) :
    SucceedsIn s p₀ p := by
  intro hforced
  have hp0lpl : ForcedPart s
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
  have hplok : Successful s (Part.splitPart i j k lo p) := hl hp0lpl
  have hprok : Successful s (Part.splitPart i j k (!lo) p) := by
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

/-! ### Reusing a case already settled -/

/-- Mirroring a hub gives a hub of the mirror map. -/
theorem ValidHub.mirror {D : Type} [Finite D] {G : Hypermap D} {x : D} (h : ValidHub s G x) :
    ValidHub s G.mirror x where
  mce := h.mce.mirror
  pentagonal := fun y => by rw [arity_mirror]; exact h.pentagonal y
  sizes := h.sizes
  pos := by rw [rscore_mirror h.mce.plain h.mce.cubic s h.sizes]; exact h.pos

/-- Turning a hub around its face gives a hub. -/
theorem ValidHub.iterate_face {D : Type} [Finite D] {G : Hypermap D} {x : D}
    (h : ValidHub s G x) (n : ℕ) : ValidHub s G (G.face^[n] x) where
  mce := h.mce
  pentagonal := h.pentagonal
  sizes := h.sizes
  pos := by
    rw [← G.rscore_cface _ (show G.CFace x (G.face^[n] x) from ⟨n, by simp [Equiv.Perm.coe_pow]⟩)]
    exact h.pos

/-- A `Similar to` step: a goal is closed by a case already settled, up to a
rotation and possibly a reflection of the part. -/
theorem succeed_by_similarity (j : ℕ) (mir : Bool) {ps : Part} (hps : Successful s ps)
    {p₀ p : Part} (hj : j ≤ p.size)
    (hsz : ps.size = (Part.rot j (if mir then p.mirror else p)).size)
    (hcmp : (Part.rot j (if mir then p.mirror else p)).cmp ps = .subset) :
    SucceedsIn s p₀ p := by
  intro _ D _ G x hx hfit
  -- pass to the mirror map if the similarity is a reflection
  cases mir with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hsz hcmp
    have hfit2 : G.ExactFitp (G.face^[j] x) (Part.rot j p) :=
      (G.exact_fitp_rot (by rw [← hfit.1] at hj ⊢; exact hj) x).mp hfit
    exact hps G _ (ValidHub.iterate_face hx j) ⟨by rw [hfit2.1, hsz],
      G.fitp_cmp_subset _ _ _ hcmp hfit2.2⟩
  | true =>
    simp only [ite_true] at hsz hcmp
    have hmfit : G.mirror.ExactFitp x p.mirror := by
      have h := fitp_mirror G hx.mce.plain hx.mce.cubic x p.mirror
      rw [Part.mirror_mirror] at h
      exact h.mp hfit
    have hj' : j ≤ p.mirror.size := by rwa [Part.size_mirror]
    have hfit2 : G.mirror.ExactFitp (G.mirror.face^[j] x) (Part.rot j p.mirror) :=
      (G.mirror.exact_fitp_rot (by rw [← hmfit.1] at hj' ⊢; exact hj') x).mp hmfit
    exact hps G.mirror _ (ValidHub.iterate_face (ValidHub.mirror hx) j) ⟨by rw [hfit2.1, hsz],
      G.mirror.fitp_cmp_subset _ _ _ hcmp hfit2.2⟩

/-! ### Closing a case by reducibility

The reducibility test itself is `redpart` of `FourColor.RedPart`, and its
soundness is the embedding theorem of `embed.v`; both are stated elsewhere, so
the test and its soundness are parameters here.
-/

/-- A `Reducible` step: a part the reducibility test accepts is successful. -/
theorem succeed_by_reducibility {redp : Part → Bool} (hred : RedpartSound redp)
    {p₀ p : Part} (h : redp p = true) : SucceedsIn s p₀ p := by
  intro _ D _ G x hx
  exact hred G hx.mce x p h

/-! ### Closing a case by discharging -/


/-- A receiver `Hubcap` step: the port's hubcap check with the targets extended by the converses of the donors -/
theorem succeed_by_hubcap {redp : Part → Bool} (hredp : RedpartSound redp)
    (hc : Hubcap) {p₀ p : Part} (h2 : 2 ≤ p.size)
    (hcover : hubcapCover p.size hc = true)
    (hfitc : L.hubcapFitL redp (L.Hypermap.recvLists Part.conversePart p.size (symmetrizeDrules s)) p hc = true) :
    SucceedsIn s p₀ p := by
  intro _ D _ G x hx hfit
  have hconv := converseSpec_conversePart hx.mce.plain hx.mce.cubic hx.pentagonal
  have h1 := L.Hypermap.recv_le_of_hubcap (symmetrizeDrules s) hx.mce.plain hconv
    (fun y q hq => hredp G hx.mce y q hq) rfl h2 hcover hfitc hfit
  have h3 := G.rscore_le hx.mce.plain hconv (symmetrizeDrules s) x
  have hx' : G.arity x = p.size := hfit.1
  rw [hx'] at h3
  have := hx.pos
  omega

end FourColor.RecvPres
