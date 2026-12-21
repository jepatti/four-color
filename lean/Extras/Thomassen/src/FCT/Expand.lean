import FCT.Cubic

/-!
# From hypermaps to plain maps

`G.expand` (on `D ⊕ D`) turns every dart `z` into an edge `inl z — inr z`; the old nodes stay
(`n` on `inl`) and every old edge cycle becomes a node (`e` on `inr`). It is plain, planar when
`G` is, bridgeless when `G` is, and a coloring of it restricts to a coloring of `G`. So the four
color statement for all maps follows from the plain case, and with `colorable_of_noGood` from
"no face-minimal cubic counterexample".
Ours; nothing here comes from the Lean port.
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function Relation

universe u

namespace Map

variable {D : Type u} [Finite D] (G : Map D)

/-- The edge-node expansion of a map. -/
def expand : Map (D ⊕ D) :=
  ⟨Equiv.sumComm D D, Equiv.sumCongr G.n G.e,
    (Equiv.sumCongr G.n G.e).symm * (Equiv.sumComm D D).symm, fun x => by simp⟩

variable {G}

theorem expand_e_inl (z : D) : G.expand.e (.inl z) = .inr z := rfl
theorem expand_e_inr (z : D) : G.expand.e (.inr z) = .inl z := rfl
theorem expand_n_inl (z : D) : G.expand.n (.inl z) = .inl (G.n z) := rfl
theorem expand_n_inr (z : D) : G.expand.n (.inr z) = .inr (G.e z) := rfl
theorem expand_f_inl (z : D) : G.expand.f (.inl z) = .inr (G.e.symm z) := rfl
theorem expand_f_inr (z : D) : G.expand.f (.inr z) = .inl (G.n.symm z) := rfl

omit [Finite D] in
theorem f_eq_ne (z : D) : G.f z = G.n.symm (G.e.symm z) := by
  rw [← f_e']; simp

theorem expand_plain : G.expand.Plain := by
  rintro (z | z) <;> exact ⟨rfl, by simp [expand_e_inl, expand_e_inr]⟩

/-- Projection of a dart of the expansion to a dart on the same face of `G`. -/
def proj : D ⊕ D → D
  | .inl z => z
  | .inr w => G.f (G.e w)

theorem proj_step (x : D ⊕ D) : G.f.SameCycle (proj (G := G) x) (proj (G := G) (G.expand.f x)) := by
  rcases x with z | w
  · show G.f.SameCycle z (G.f (G.e (G.e.symm z))); simp only [Equiv.apply_symm_apply]; exact sc_f z
  · show G.f.SameCycle (G.f (G.e w)) (G.n.symm w); rw [f_e']

theorem proj_sameCycle {x y : D ⊕ D} (h : G.expand.f.SameCycle x y) :
    G.f.SameCycle (proj (G := G) x) (proj (G := G) y) :=
  sameCycle_rec G.expand.f (R := fun x y => G.f.SameCycle (proj (G := G) x) (proj (G := G) y))
    ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (fun x => proj_step x) h

theorem expand_bridgeless (hb : G.Bridgeless) : G.expand.Bridgeless := by
  have key : ∀ z, ¬ G.expand.f.SameCycle (.inl z) (.inr z) := by
    intro z h
    have := proj_sameCycle h
    simp only [proj] at this
    exact hb z (this.trans (sc_f (G.e z)).symm)
  rintro (z | z) h
  · exact key z h
  · exact key z h.symm

omit [Finite D] in
theorem expand_conn {z w : D} (h : G.Conn z w) :
    G.expand.Conn (.inl z) (.inl w) := by
  have hS : Equivalence G.expand.Conn := EqvGen.is_equivalence _
  have le : ∀ x, G.expand.Conn (.inl x) (.inr x) := fun x => EqvGen.rel _ _ (Or.inl rfl)
  have ln : ∀ x, G.expand.Conn (.inl x) (.inl (G.n x)) := fun x => EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  have lr : ∀ x, G.expand.Conn (.inr x) (.inr (G.e x)) := fun x => EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  have le' : ∀ x, G.expand.Conn (.inl x) (.inl (G.e x)) := fun x =>
    hS.trans (le x) (hS.trans (lr x) (hS.symm (le _)))
  have lf : ∀ x, G.expand.Conn (.inl x) (.inl (G.f x)) := by
    intro x
    have h1 : G.expand.Conn (.inl (G.f x)) (.inl x) := by
      have a := ln (G.f x)
      have b : G.n (G.f x) = G.e.symm x := by rw [f_eq_ne]; simp
      rw [b] at a
      have c := le' (G.e.symm x); simp only [Equiv.apply_symm_apply] at c
      exact hS.trans a c
    exact hS.symm h1
  refine eqvGen_le (S := fun a b => G.expand.Conn (.inl a) (.inl b)) ⟨fun _ => hS.refl _,
    fun h => hS.symm h, fun h1 h2 => hS.trans h1 h2⟩ ?_ h
  rintro a b (rfl | rfl | rfl)
  · exact le' a
  · exact ln a
  · exact lf a

theorem expand_components : G.expand.components ≤ G.components := by
  unfold components
  apply Nat.card_le_card_of_surjective
    (Quotient.map (sa := ⟨EqvGen G.Link, EqvGen.is_equivalence _⟩)
      (sb := ⟨EqvGen G.expand.Link, EqvGen.is_equivalence _⟩) Sum.inl
      (fun a b hab => expand_conn hab))
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    rcases x with z | z
    · exact ⟨Quotient.mk _ z, rfl⟩
    · refine ⟨Quotient.mk _ z, Quotient.sound ?_⟩
      exact EqvGen.rel _ _ (Or.inl rfl)

theorem ncyc_sumCongr [DecidableEq D] (σ τ : Perm D) :
    ncyc (Equiv.sumCongr σ τ) = ncyc σ + ncyc τ := by
  classical
  have hinv : ∀ x, (Equiv.sumCongr σ τ x).isLeft = true ↔ x.isLeft = true := by
    rintro (x | x) <;> simp
  rw [ncyc_split _ (fun u : D ⊕ D => u.isLeft = true) hinv]
  congr 1
  · symm
    let φ : D ≃ {u : D ⊕ D // u.isLeft = true} :=
      ⟨fun x => ⟨.inl x, rfl⟩, fun u => u.1.getLeft u.2, fun x => rfl,
        fun u => Subtype.ext (Sum.inl_getLeft _ _)⟩
    exact ncyc_congr φ σ _ (fun x => rfl)
  · symm
    let φ : D ≃ {u : D ⊕ D // ¬ u.isLeft = true} :=
      ⟨fun b => ⟨.inr b, by simp⟩, fun u => u.1.getRight (by simpa using u.2), fun b => rfl,
        fun u => Subtype.ext (Sum.inr_getRight _ _)⟩
    exact ncyc_congr φ τ _ (fun x => rfl)

theorem expand_planar [DecidableEq D] (hP : G.Planar) : G.expand.Planar := by
  classical
  have hN : orbits G.expand.n = orbits G.n + orbits G.e := by
    rw [orbits_eq, orbits_eq, orbits_eq]; exact ncyc_sumCongr G.n G.e
  have hC := expand_components (G := G)
  -- faces: at least as many as in `G`
  have hF : orbits G.f ≤ orbits G.expand.f := by
    unfold orbits
    apply Nat.card_le_card_of_surjective
      (Quotient.map (sa := Perm.SameCycle.setoid G.expand.f) (sb := Perm.SameCycle.setoid G.f)
        (proj (G := G)) (fun a b hab => proj_sameCycle hab))
    intro q
    induction q using Quotient.inductionOn with
    | h z => exact ⟨Quotient.mk _ (.inl z), rfl⟩
  -- edges: one per dart of `G`
  have hE : Nat.card D ≤ orbits G.expand.e := by
    unfold orbits
    apply Nat.card_le_card_of_injective (fun z => (Quotient.mk _ (.inl z) :
      Quotient (Perm.SameCycle.setoid G.expand.e)))
    intro z w h
    have h' : G.expand.e.SameCycle (.inl z) (.inl w) := Quotient.exact h
    have := sameCycle_rec G.expand.e (R := fun x y : D ⊕ D => Sum.elim id id x = Sum.elim id id y)
      ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (by rintro (x | x) <;> rfl) h'
    simpa using this
  have hD : Nat.card (D ⊕ D) = Nat.card D + Nat.card D := Nat.card_sum
  have hEu := G.expand.euler_le
  unfold Planar at hP ⊢
  omega

end Map

/-- **Hypermaps reduce to plain maps.** -/
theorem colorable_of_expand {D : Type u} [Finite D] {G : Map D}
    (h : G.expand.FourColorable) : G.FourColorable := by
  obtain ⟨κ, hκ⟩ := h
  have fpart : ∀ z, κ (.inl (G.f z)) = κ (.inl z) := by
    intro z
    have h1 := (hκ (.inl z)).1
    have h2 := (hκ (G.expand.f (.inl z))).1
    have : (.inl (G.f z) : D ⊕ D) = G.expand.f (G.expand.f (.inl z)) := by
      rw [Map.expand_f_inl, Map.expand_f_inr, Map.f_eq_ne]
    rw [this, h2, h1]
  refine ⟨fun z => κ (.inl z), fun z => ⟨fpart z, ?_⟩⟩
  show κ (.inl (G.e z)) ≠ κ (.inl z)
  have h1 : κ (.inl (G.e z)) = κ (.inr z) := by
    rw [← fpart (G.e z), Map.f_e', ← (hκ (.inr z)).1, Map.expand_f_inr]
  rw [h1]
  exact (hκ (.inl z)).2

/-- **The four color theorem from the cubic case.** -/
theorem fourColor_of_noGood
    (hno : ∀ (D : Type) [DecidableEq D] [Finite D] (G : Map D), G.Planar → G.Plain →
      G.Bridgeless → G.Cubic → G.NoPinch → G.MinBelow → ¬ G.FourColorable → False) :
    FourColorStatement := by
  intro D _ G hP hb
  classical
  apply colorable_of_expand
  exact Map.colorable_of_noGood hno _ _ G.expand (Nat.lt_succ_self _) (Map.expand_planar hP)
    Map.expand_plain (Map.expand_bridgeless hb)

end FCT
