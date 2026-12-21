import FCT.Thom.Chord

/-!
# The bridge: every labelled rooted map in the class `N` is in Thomassen's class `Dec`

Induction on the number of darts. Disconnected maps split off (`split_step`), two faces are the
base case; otherwise the root step: degree-2 root node (`d2_step`), a face meeting `W` twice
(`cut2_step`), a chord from `W` (`chord_step`), or the removal of `W` (`remove_step`).
-/

namespace FCT.Thom

open Equiv Function FCT FCT.Map Zoo.Thomassen Relation

variable {V0 : Type} [DecidableEq V0] {Adj0 : V0 → V0 → Prop}

theorem two_closed {E : Type} (σ : Perm E) {s t : E} (hst : s ≠ t) (hs : σ s = s ∨ σ s = t)
    (ht : σ t = s ∨ σ t = t) (a : E) : (a = s ∨ a = t) ↔ (σ a = s ∨ σ a = t) := by
  constructor
  · rintro (rfl | rfl)
    · exact hs
    · exact ht
  · intro ha
    by_contra h
    push Not at h
    have i1 : σ a ≠ σ s := fun e => h.1 (σ.injective e)
    have i2 : σ a ≠ σ t := fun e => h.2 (σ.injective e)
    have i3 : σ s ≠ σ t := fun e => hst (σ.injective e)
    rcases ha with ha | ha <;> rcases hs with hs | hs <;> rcases ht with ht | ht <;>
      simp_all

/-- The steps at the root node, for a connected map with a third face. -/
theorem root_step {N : ℕ} {E : Type} [Fintype E] [DecidableEq E] (ih : IHyp Adj0 N) {H : Map E}
    {ρ : E} {φ : E → V0} (hcard : Fintype.card E ≤ N) (hN : ClassN H ρ) (hF : FaceLab H φ)
    (hA : AdjOK Adj0 H φ) (hconn : ∀ y, H.Conn ρ y)
    (hthird : ∃ z, ¬ H.f.SameCycle ρ z ∧ ¬ H.f.SameCycle (H.e ρ) z) : Goal Adj0 H ρ φ := by
  classical
  by_cases h2 : H.n (H.n ρ) = ρ
  · have hne : H.n ρ ≠ H.e ρ := by
      intro hne
      obtain ⟨z, hz1, hz2⟩ := hthird
      have hρe : ρ ≠ H.e ρ := fun h => (hN.plain ρ).2 h.symm
      have fρ : H.f ρ = ρ := by
        have := f_e_eq H (H.e ρ); rw [(hN.plain ρ).1, ← hne] at this; rw [this]; simp
      have feρ : H.f (H.e ρ) = H.e ρ := by
        rw [f_e_eq, Equiv.symm_apply_eq, ← hne, h2]
      have neρ : H.n (H.e ρ) = ρ := by rw [← hne, h2]
      have key : ∀ a b, H.Conn a b → ((a = ρ ∨ a = H.e ρ) ↔ (b = ρ ∨ b = H.e ρ)) := by
        intro a b h
        induction h with
        | rel u v huv =>
          rcases huv with rfl | rfl | rfl
          · exact two_closed H.e hρe (Or.inr rfl) (Or.inl (hN.plain ρ).1) u
          · exact two_closed H.n hρe (Or.inr hne) (Or.inl neρ) u
          · exact two_closed H.f hρe (Or.inl fρ) (Or.inr feρ) u
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      rcases (key _ _ (hconn z)).1 (Or.inl rfl) with rfl | rfl
      · exact hz1 (Perm.SameCycle.refl _ _)
      · exact hz2 (Perm.SameCycle.refl _ _)
    exact d2_step ih hcard hN h2 hne hF hA
  · by_cases hR : NoRing2 H ρ
    · by_cases hC : NoChord H ρ
      · exact remove_step ih hcard hN h2 hR hC hF hA
      · exact chord_step ih hcard hN h2 hR hC hconn hF hA
    · unfold NoRing2 at hR
      push Not at hR
      obtain ⟨w, w', hw, hw', hX2, hww⟩ := hR
      by_cases hK : Kr H w w' ρ
      · exact cut2_step ih hcard hN h2 hw hw' hww hX2 hK hconn hF hA
      · have hc : ∀ z, H.Conn w z := fun z =>
          EqvGen.trans _ _ _ (EqvGen.symm _ _ (hconn w)) (hconn z)
        have hK' : Kr H w' w ρ := (side_rev hN.plain hN.bridgeless (c_hW hN h2 hw hw' hww hX2)
          hww hX2 hN.planar hc ρ).2 hK
        exact cut2_step ih hcard hN h2 hw' hw hww.symm hX2.symm hK' hconn hF hA

/-- **The bridge**: every labelled rooted map in the class is in Thomassen's class. -/
theorem bridge : ∀ (N : ℕ) {E : Type} [Fintype E] [DecidableEq E] (H : Map E) (ρ : E)
    (φ : E → V0), Fintype.card E ≤ N → ClassN H ρ → FaceLab H φ → AdjOK Adj0 H φ →
    Goal Adj0 H ρ φ := by
  intro N
  induction N with
  | zero =>
    intro E _ _ H ρ φ hc
    have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨ρ⟩
    omega
  | succ N ihN =>
    intro E _ _ H ρ φ hc hN hF hA
    have ih : IHyp Adj0 (N + 1) := fun H' ρ' φ' h' => ihN H' ρ' φ' (by omega)
    by_cases hconn : ∀ y, H.Conn ρ y
    · by_cases hthird : ∃ z, ¬ H.f.SameCycle ρ z ∧ ¬ H.f.SameCycle (H.e ρ) z
      · exact root_step ih hc hN hF hA hconn hthird
      · push Not at hthird
        exact base hN hF (fun z => by
          by_cases h : H.f.SameCycle ρ z
          · exact Or.inl h
          · exact Or.inr (hthird z h))
    · push Not at hconn
      obtain ⟨y, hy⟩ := hconn
      exact split_step ih hc hN hF hA hy

end FCT.Thom
