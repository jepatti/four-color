import FourColorGeometry.StromquistOneFan

/-!
# The n−4 fan: the open set `Wc`

`Wc js` is Stromquist's splice of `W_P` along the chain `js`: Kempe-closed, and none of its
traces extends into `chain js` (the first two parts of `one_irred_ext2` and
`oneIrred_rotSet1`, for the explicit set).
-/

namespace FourColor
namespace Stromquist

open Color ValencyLowering

/-- `U` is a Kempe-closed set of ring traces of length `n`, none of which is in `P`. -/
def Opn (P : List Color → Prop) (n : ℕ) (U : List Color → Prop) : Prop :=
  KempeClosed U ∧ ∀ α, U α → AllTr n α ∧ ¬ P α

/-- Stromquist's splice along a 2-extension. -/
def spl (U : List Color → Prop) : List Color → Prop := fun β => ∃ α, Trel 2 3 rel1 β α ∧ U α

theorem opn_ext2 (P U : List Color → Prop) (n : ℕ) (h : Opn P (n + 3) U) :
    Opn (ext2 P) (n + 4) (spl U) := by
  obtain ⟨hU, hUP⟩ := h
  refine ⟨?_, ?_⟩
  · intro x ⟨y, hxy, hy⟩
    obtain ⟨hpy, w, hm, hall⟩ := hU y hy
    refine ⟨fun g => ⟨y.map g, Trel1_perm g x y hxy, hpy g⟩, ?_⟩
    obtain ⟨w', hw', hall'⟩ := Trel_lift fc1 rel1_nz x y hxy w hm
    exact ⟨w', hw', fun κ hκ => by
      obtain ⟨b', hT', hm'⟩ := hall' κ hκ
      exact ⟨b', hT', hall b' hm'⟩⟩
  · intro β ⟨α, hT, hα⟩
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

theorem opn_rotSet1 (P U : List Color → Prop) (n : ℕ) (h : Opn P n U) :
    Opn (rotSet 1 P) n (rotSet 1 U) := by
  obtain ⟨hU, hUP⟩ := h
  refine ⟨?_, ?_⟩
  · rintro t ⟨s, hs, rfl⟩
    obtain ⟨hp, w, hm, hall⟩ := hU s hs
    refine ⟨fun g => ⟨s.map g, hp g, List.map_rotate _ _ _⟩, gramRot^[1] w, ?_, ?_⟩
    · rw [matchg_gramRot_iter]; exact hm
    · intro κ hκ
      have hb := rotate_back' κ 1
      set κ' := κ.rotate (κ.length - 1 % κ.length)
      have hm' : matchg [] κ' w = true := by
        rw [← matchg_gramRot_iter w 1 κ', hb]; exact hκ
      exact ⟨κ', hall κ' hm', hb.symm⟩
  · rintro t ⟨s, hs, rfl⟩
    obtain ⟨⟨hl, hnz, hsum⟩, hnP⟩ := hUP s hs
    refine ⟨⟨by simp [hl], fun c hc => hnz c (List.mem_rotate.mp hc), ?_⟩, ?_⟩
    · rw [(List.rotate_perm s 1).sum_eq]; exact hsum
    · rintro ⟨s', hs', he⟩
      rw [List.rotate_eq_rotate] at he
      exact hnP (he ▸ hs')

theorem opn_rotSet : ∀ (j : ℕ) (P U : List Color → Prop) (n : ℕ),
    Opn P n U → Opn (rotSet j P) n (rotSet j U)
  | 0, P, U, n, h => by rw [rotSet_zero, rotSet_zero]; exact h
  | j + 1, P, U, n, h => by
    rw [rotSet_succ j P, rotSet_succ j U]; exact opn_rotSet1 _ _ _ (opn_rotSet j P U n h)

/-- The open set of `chain js`. -/
def Wc : List ℕ → (List Color → Prop)
  | [] => fun κ => wpB κ = true
  | j :: js => spl (rotSet j (Wc js))

theorem Wc_open : ∀ js : List ℕ, Opn (chain js) (js.length + 5) (Wc js)
  | [] => by
    refine ⟨wp_closed, fun α hα => ?_⟩
    obtain ⟨e1, e2, e3, e4, e5, rfl⟩ := wpB_shape α hα
    exact ⟨⟨rfl, wpB_nz _ _ _ _ _ hα, wpB_sum _ _ _ _ _ hα⟩,
      fun hp => pent_wp_disjoint e1 e2 e3 e4 e5 ⟨hp, hα⟩⟩
  | j :: js => by
    have h := opn_rotSet j _ _ _ (Wc_open js)
    rw [show js.length + 5 = js.length + 2 + 3 by omega] at h
    have h2 := opn_ext2 _ _ _ h
    show Opn (ext2 (rotSet j (chain js))) (js.length + 1 + 5) (spl (rotSet j (Wc js)))
    rw [show js.length + 1 + 5 = js.length + 2 + 4 by omega]
    exact h2

end Stromquist
end FourColor
