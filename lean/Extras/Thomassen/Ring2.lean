import Thomassen.D2

/-!
# Two-face rings: setup

A face `W` sharing two edges `w ≠ w'` with one face `X` gives a kit ring of length 2,
`x 0 = w`, `x 1 = e w'`.  In a connected map the cut has exactly two sides, and the reversed
ring `(e w', e w)` has the other side.
-/

set_option linter.unusedSectionVars false

namespace FCT.Thom

open Equiv Function FCT FCT.Map Zoo.Thomassen Relation

variable {E : Type} [Fintype E] [DecidableEq E] {G : Map E}

/-- The ring sequence `a, b, b, …`. -/
def rx (a b : E) : ℕ → E := fun i => if i = 0 then a else b

@[simp] theorem rx0 (a b : E) : rx a b 0 = a := rfl
@[simp] theorem rx1 (a b : E) : rx a b 1 = b := rfl

theorem conn_mono {M M' : Map E} (he : ∀ z, M.e z = M'.e z) (hn : ∀ z, M.n z = M'.n z)
    (hf : ∀ z, M.f z = M'.f z) {a b : E} (h : M.Conn a b) : M'.Conn a b := by
  induction h with
  | rel u v huv =>
    apply EqvGen.rel
    rcases huv with h | h | h
    · exact Or.inl (h.trans (he u))
    · exact Or.inr (Or.inl (h.trans (hn u)))
    · exact Or.inr (Or.inr (h.trans (hf u)))
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

section Ring
variable (hp : G.Plain) (hb : G.Bridgeless) {w w' : E} (hW : G.f.SameCycle w w') (hww : w ≠ w')
  (hX2 : G.f.SameCycle (G.e w) (G.e w'))

include hp hb hW hww hX2

theorem r2_h1 : w ≠ G.e w' := fun h => hb w (by have := hX2; rw [← h] at this; exact this.symm)
theorem r2_h2 : G.e w' ≠ G.e w := fun h => hww (G.e.injective h).symm

theorem r2_hX : ∀ i j, i < 2 → j < 2 → (rx w (G.e w') i = rx w (G.e w') j ∨
    rx w (G.e w') i = G.e (rx w (G.e w') j)) → i = j := by
  have h1 := r2_h1 hp hb hW hww hX2
  have h2 := r2_h2 hp hb hW hww hX2
  intro i j hi hj h
  interval_cases i <;> interval_cases j <;> simp only [rx0, rx1, (hp _).1] at h ⊢
  · rcases h with h | h
    · exact (h1 h).elim
    · exact (hww h).elim
  · rcases h with h | h
    · exact (h1 h.symm).elim
    · exact (h2 h).elim

theorem r2_hF : ∀ i j, i < 2 → j < 2 →
    G.f.SameCycle (rx w (G.e w') i) (rx w (G.e w') j) → i = j := by
  intro i j hi hj h
  interval_cases i <;> interval_cases j <;> simp only [rx0, rx1] at h ⊢
  · exact (hb w (h.trans hX2.symm)).elim
  · exact (hb w (h.symm.trans hX2.symm)).elim

theorem r2_hR : ∀ i, i < 2 →
    G.f.SameCycle (G.e (rx w (G.e w') i)) (rx w (G.e w') ((i + 1) % 2)) := by
  intro i hi
  interval_cases i
  · exact hX2
  · simp only [rx1, show (1 + 1) % 2 = 0 from rfl, rx0, (hp _).1]; exact hW.symm

end Ring

/-- In a connected map the cut along a face ring has two sides. -/
theorem two_sides {x : ℕ → E} {k : ℕ} (hp : G.Plain)
    (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
    (hF : ∀ i j, i < k → j < k → G.f.SameCycle (x i) (x j) → i = j)
    (hR : ∀ i, i < k → G.f.SameCycle (G.e (x i)) (x ((i + 1) % k)))
    (hconn : ∀ z, G.Conn (x 0) z) (z : E) :
    (cutF G x k).Conn z (x 0) ∨ (cutF G x k).Conn z (G.e (x 0)) := by
  classical
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  let P : E → Prop := fun z => (cutF G x k).Conn z (x 0) ∨ (cutF G x k).Conn z (G.e (x 0))
  have ring : ∀ a, G.InX x k a → P a := by
    rintro a ⟨l, hl, h | h⟩ <;> subst h
    · exact Or.inl (hS.symm (conn_x0 hp hX hF hR hl).1)
    · exact Or.inr (hS.symm (conn_x0 hp hX hF hR hl).2)
  have ringE : ∀ a, G.InX x k a → G.InX x k (G.e a) := by
    rintro a ⟨l, hl, h | h⟩ <;> subst h
    · exact ⟨l, hl, Or.inr rfl⟩
    · exact ⟨l, hl, Or.inl (hp _).1⟩
  have close : ∀ a b, (cutF G x k).Conn a b → (P a ↔ P b) := fun a b h =>
    ⟨fun ha => ha.imp (hS.trans (hS.symm h)) (hS.trans (hS.symm h)),
      fun hb => hb.imp (hS.trans h) (hS.trans h)⟩
  have step : ∀ a b, G.Link a b → (P a ↔ P b) := by
    intro a b hab
    rcases hab with rfl | rfl | rfl
    · by_cases ha : G.InX x k a
      · exact ⟨fun _ => ring _ (ringE a ha), fun _ => ring a ha⟩
      · apply close
        have := cutF_e hp hX k le_rfl a; rw [ite_eq_right ha] at this
        rw [← this]; exact EqvGen.rel _ _ (Or.inl rfl)
    · apply close; rw [← cutF_n (x := x) k]; exact EqvGen.rel _ _ (Or.inr (Or.inl rfl))
    · by_cases ha : G.InX x k a
      · have he := ringE a ha
        have := cutF_f hp hX k le_rfl (G.e a); rw [ite_eq_left he, (hp a).1] at this
        have hc : (cutF G x k).Conn (G.e a) (G.f a) := by
          rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
        exact ⟨fun _ => (close _ _ hc).1 (ring _ he), fun _ => ring a ha⟩
      · apply close
        have := cutF_f hp hX k le_rfl a; rw [ite_eq_right ha] at this
        rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
  have key : ∀ a b, G.Conn a b → (P a ↔ P b) := by
    intro a b h
    induction h with
    | rel u v huv => exact step u v huv
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key _ _ (hconn z)).1 (Or.inl (hS.refl _))

section Rev
variable (hp : G.Plain) (hb : G.Bridgeless) {w w' : E} (hW : G.f.SameCycle w w') (hww : w ≠ w')
  (hX2 : G.f.SameCycle (G.e w) (G.e w'))

include hp in
theorem inX_rev (z : E) : G.InX (rx w' (G.e w)) 2 z ↔ G.InX (rx w (G.e w')) 2 z := by
  have key : ∀ a b : E, G.InX (rx a (G.e b)) 2 z ↔ (z = a ∨ z = G.e a ∨ z = b ∨ z = G.e b) := by
    intro a b
    constructor
    · rintro ⟨j, hj, h | h⟩ <;> interval_cases j <;> simp only [rx0, rx1, (hp _).1] at h <;> tauto
    · rintro (h | h | h | h)
      · exact ⟨0, by omega, Or.inl h⟩
      · exact ⟨0, by omega, Or.inr h⟩
      · exact ⟨1, by omega, Or.inr (by simp only [rx1, (hp _).1]; exact h)⟩
      · exact ⟨1, by omega, Or.inl h⟩
  rw [key, key]; tauto

include hp hb hW hww hX2 in
theorem cut_rev_e (z : E) : (cutF G (rx w' (G.e w)) 2).e z = (cutF G (rx w (G.e w')) 2).e z := by
  classical
  rw [cutF_e hp (r2_hX hp hb hW.symm hww.symm hX2.symm) 2 le_rfl,
    cutF_e hp (r2_hX hp hb hW hww hX2) 2 le_rfl]
  simp only [inX_rev hp]

include hp hb hW hww hX2 in
theorem cut_rev_f (z : E) : (cutF G (rx w' (G.e w)) 2).f z = (cutF G (rx w (G.e w')) 2).f z := by
  classical
  rw [cutF_f hp (r2_hX hp hb hW.symm hww.symm hX2.symm) 2 le_rfl,
    cutF_f hp (r2_hX hp hb hW hww hX2) 2 le_rfl]
  simp only [inX_rev hp]

include hp hb hW hww hX2 in
/-- The reversed ring has the other side. -/
theorem side_rev (hP : G.Planar) (hconn : ∀ z, G.Conn w z) (z : E) :
    ringSide G (rx w' (G.e w)) 2 z ↔ ¬ ringSide G (rx w (G.e w')) 2 z := by
  have hXx := r2_hX hp hb hW hww hX2
  have hFx := r2_hF hp hb hW hww hX2
  have hRx := r2_hR hp hb hW hww hX2
  have hS : Equivalence (cutF G (rx w (G.e w')) 2).Conn := EqvGen.is_equivalence _
  have c1 : ∀ a b, (cutF G (rx w' (G.e w)) 2).Conn a b ↔ (cutF G (rx w (G.e w')) 2).Conn a b :=
    fun a b => ⟨conn_mono (cut_rev_e hp hb hW hww hX2) (by simp [cutF_n])
      (cut_rev_f hp hb hW hww hX2),
      conn_mono (fun z => (cut_rev_e hp hb hW hww hX2 z).symm) (by simp [cutF_n])
      (fun z => (cut_rev_f hp hb hW hww hX2 z).symm)⟩
  have c2 : (cutF G (rx w (G.e w')) 2).Conn (G.e w) w' := by
    have := (conn_x0 hp hXx hFx hRx (i := 1) (by omega)).2
    simpa [(hp w').1] using this
  unfold ringSide
  rw [c1]
  simp only [rx0]
  constructor
  · intro h h'
    exact ring_separates hp le_rfl hXx hFx hRx hP
      (by simpa using hS.trans (hS.symm h') (hS.trans h (hS.symm c2)))
  · intro h
    rcases two_sides hp hXx hFx hRx (by simpa using hconn) z with h1 | h1
    · exact absurd (by simpa using h1) h
    · simpa using hS.trans h1 c2
end Rev

end FCT.Thom
