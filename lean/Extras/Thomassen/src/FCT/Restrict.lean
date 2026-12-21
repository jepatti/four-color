import FCT.MapStep

/-!
# Restricting a map to a union of components-like invariant set

If a set `P` of darts is invariant under `e`, `n` and `f`, the map restricts to `P` and to
its complement, and orbit counts, component counts and the Euler defect all add up.
The main use: after a few steps (`FCT.MapStep`) some darts are *isolated* (fixed by all
three permutations); dropping them gives a map on fewer darts with the same defect.

Ours; nothing here comes from the Lean port.
-/

namespace FCT

open Equiv Relation

universe u

variable {α : Type u}

section Split

variable (s : Setoid α) (P : α → Prop) [DecidablePred P]

/-- A setoid whose classes never cross `P`: its quotient is the sum of the two parts. -/
noncomputable def quotSplit (hP : ∀ x y, s x y → (P x ↔ P y)) :
    Quotient s ≃ Quotient (s.comap (Subtype.val : {x // P x} → α)) ⊕
      Quotient (s.comap (Subtype.val : {x // ¬ P x} → α)) where
  toFun := Quotient.lift
    (fun x => if h : P x then Sum.inl (Quotient.mk _ ⟨x, h⟩) else Sum.inr (Quotient.mk _ ⟨x, h⟩))
    (by
      intro x y hxy
      by_cases hx : P x
      · have hy : P y := (hP x y hxy).1 hx
        simp only [hx, hy, dite_true]
        exact congrArg Sum.inl (Quotient.sound ((Setoid.comap_rel _ _ _ _).2 hxy))
      · have hy : ¬ P y := fun hy => hx ((hP x y hxy).2 hy)
        simp only [hx, hy, dite_false]
        exact congrArg Sum.inr (Quotient.sound ((Setoid.comap_rel _ _ _ _).2 hxy)))
  invFun := Sum.elim
    (Quotient.lift (fun x => Quotient.mk s x.1) (fun x y h => Quotient.sound h))
    (Quotient.lift (fun x => Quotient.mk s x.1) (fun x y h => Quotient.sound h))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with | h x => ?_
    by_cases hx : P x
    · simp [hx]
    · simp [hx]
  right_inv := by
    rintro (q | q)
    · induction q using Quotient.inductionOn with | h x => ?_
      simp [x.2]
    · induction q using Quotient.inductionOn with | h x => ?_
      simp [x.2]

theorem card_quot_split [Finite α] (hP : ∀ x y, s x y → (P x ↔ P y)) :
    Nat.card (Quotient s) = Nat.card (Quotient (s.comap (Subtype.val : {x // P x} → α))) +
      Nat.card (Quotient (s.comap (Subtype.val : {x // ¬ P x} → α))) := by
  rw [Nat.card_congr (quotSplit s P hP), Nat.card_sum]

end Split

section PermSplit

variable [Finite α] (p : Perm α) (P : α → Prop) [DecidablePred P]

theorem ncyc_split (h : ∀ x, P (p x) ↔ P x) :
    ncyc p = ncyc (p.subtypePerm h) +
      ncyc (p.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (h x))) := by
  have hP : ∀ x y, (Perm.SameCycle.setoid p) x y → (P x ↔ P y) := by
    intro x y hxy
    exact sameCycle_rec p (R := fun x y : α => P x ↔ P y) ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
      (fun z => (h z).symm) hxy
  unfold ncyc
  rw [card_quot_split _ P hP]
  have e1 : (Perm.SameCycle.setoid p).comap (Subtype.val : {x // P x} → α) =
      Perm.SameCycle.setoid (p.subtypePerm h) := by
    ext x y; exact Perm.sameCycle_subtypePerm.symm
  have e2 : (Perm.SameCycle.setoid p).comap (Subtype.val : {x // ¬ P x} → α) =
      Perm.SameCycle.setoid (p.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (h x))) := by
    ext x y; exact Perm.sameCycle_subtypePerm.symm
  rw [e1, e2]

end PermSplit

/-- `ncyc` of the identity on any finite type is its size. -/
theorem ncyc_one' [Finite α] : ncyc (1 : Perm α) = Nat.card α := ncyc_one

namespace Map

variable {D : Type u} (M : Map D) (P : D → Prop)

/-- `P` is a union of "orbit pieces": invariant under all three permutations. -/
structure Invariant : Prop where
  e : ∀ x, P (M.e x) ↔ P x
  n : ∀ x, P (M.n x) ↔ P x
  f : ∀ x, P (M.f x) ↔ P x

variable {M P}

/-- The map restricted to an invariant set of darts. -/
def restrict (h : M.Invariant P) : Map {x // P x} :=
  ⟨M.e.subtypePerm h.e, M.n.subtypePerm h.n, M.f.subtypePerm h.f,
    fun x => Subtype.ext (by simp [M.nfe])⟩

theorem Invariant.compl (h : M.Invariant P) : M.Invariant (fun x => ¬ P x) :=
  ⟨fun x => not_congr (h.e x), fun x => not_congr (h.n x), fun x => not_congr (h.f x)⟩

/-- Connectivity inside an invariant set is connectivity in the whole map. -/
theorem conn_restrict_iff (h : M.Invariant P) (x y : {x // P x}) :
    EqvGen (M.restrict h).Link x y ↔ EqvGen M.Link x.1 y.1 := by
  constructor
  · intro hxy
    induction hxy with
    | rel x y hl =>
      apply EqvGen.rel
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    | refl x => exact EqvGen.refl _
    | symm x y _ ih => exact EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  · have hiff : ∀ u v, EqvGen M.Link u v → (P u ↔ P v) := by
      intro u v huv
      refine eqvGen_le (S := fun x y : D => P x ↔ P y) ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ ?_ huv
      rintro u v (rfl | rfl | rfl)
      · exact (h.e u).symm
      · exact (h.n u).symm
      · exact (h.f u).symm
    suffices H : ∀ u v, EqvGen M.Link u v → ∀ (hu : P u) (hv : P v),
        EqvGen (M.restrict h).Link ⟨u, hu⟩ ⟨v, hv⟩ from fun hxy => H _ _ hxy x.2 y.2
    intro u v huv
    induction huv with
    | rel u v hl =>
      intro hu hv
      rcases hl with rfl | rfl | rfl
      · exact EqvGen.rel _ _ (Or.inl rfl)
      · exact EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      · exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    | refl u => exact fun _ _ => EqvGen.refl _
    | symm u v _ ih => exact fun hv hu => EqvGen.symm _ _ (ih hu hv)
    | trans u v w huv _ ih1 ih2 =>
      intro hu hw
      have hv : P v := (hiff u v huv).1 hu
      exact EqvGen.trans _ _ _ (ih1 hu hv) (ih2 hv hw)

theorem conn_iff_of_invariant (h : M.Invariant P) {u v : D} (huv : EqvGen M.Link u v) :
    P u ↔ P v := by
  refine eqvGen_le (S := fun x y : D => P x ↔ P y) ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ ?_ huv
  rintro u v (rfl | rfl | rfl)
  · exact (h.e u).symm
  · exact (h.n u).symm
  · exact (h.f u).symm

variable [DecidablePred P]

theorem components_split [Finite D] (h : M.Invariant P) :
    M.components = (M.restrict h).components + (M.restrict h.compl).components := by
  unfold components
  have hP : ∀ x y, (⟨EqvGen M.Link, EqvGen.is_equivalence _⟩ : Setoid D) x y → (P x ↔ P y) :=
    fun x y hxy => conn_iff_of_invariant h hxy
  rw [card_quot_split _ P hP]
  have e1 : (⟨EqvGen M.Link, EqvGen.is_equivalence _⟩ : Setoid D).comap
      (Subtype.val : {x // P x} → D) =
      ⟨EqvGen (M.restrict h).Link, EqvGen.is_equivalence _⟩ := by
    ext x y; exact (conn_restrict_iff h x y).symm
  have e2 : (⟨EqvGen M.Link, EqvGen.is_equivalence _⟩ : Setoid D).comap
      (Subtype.val : {x // ¬ P x} → D) =
      ⟨EqvGen (M.restrict h.compl).Link, EqvGen.is_equivalence _⟩ := by
    ext x y; exact (conn_restrict_iff h.compl x y).symm
  rw [e1, e2]

theorem orbits_split [Finite D] (h : M.Invariant P) :
    orbits M.e = orbits (M.restrict h).e + orbits (M.restrict h.compl).e ∧
    orbits M.n = orbits (M.restrict h).n + orbits (M.restrict h.compl).n ∧
    orbits M.f = orbits (M.restrict h).f + orbits (M.restrict h.compl).f :=
  ⟨ncyc_split M.e P h.e, ncyc_split M.n P h.n, ncyc_split M.f P h.f⟩

theorem card_split [Finite D] :
    Nat.card D = Nat.card {x // P x} + Nat.card {x // ¬ P x} := by
  rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl P).symm

/-- The defect adds over an invariant split. -/
theorem defect_split [Finite D] (h : M.Invariant P) :
    M.defect = (M.restrict h).defect + (M.restrict h.compl).defect := by
  have h0 := M.euler_le
  have h1 := (M.restrict h).euler_le
  have h2 := (M.restrict h.compl).euler_le
  have hc := components_split h
  obtain ⟨oe, on, of⟩ := orbits_split h
  have hd := card_split (D := D) (P := P)
  unfold defect
  omega

/-- A map in which every dart is fixed by all three permutations has defect zero. -/
theorem defect_of_isolated [Finite D] (hiso : ∀ x, M.e x = x ∧ M.n x = x ∧ M.f x = x) :
    M.defect = 0 := by
  have he : M.e = 1 := Perm.ext fun x => (hiso x).1
  have hn : M.n = 1 := Perm.ext fun x => (hiso x).2.1
  have hf : M.f = 1 := Perm.ext fun x => (hiso x).2.2
  have hc : M.components = Nat.card D := by
    unfold components
    apply Nat.card_congr
    refine (Equiv.ofBijective (Quotient.mk _) ⟨?_, Quotient.mk_surjective⟩).symm
    intro x y hxy
    have := Quotient.exact hxy
    refine eqvGen_le (S := Eq) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ ?_ this
    rintro u v (rfl | rfl | rfl)
    · exact ((hiso u).1).symm
    · exact ((hiso u).2.1).symm
    · exact ((hiso u).2.2).symm
  unfold defect
  rw [he, hn, hf, hc, orbits_eq, ncyc_one]
  omega

/-- Dropping isolated darts keeps the defect. -/
theorem defect_drop_isolated [Finite D] (h : M.Invariant P)
    (hiso : ∀ x, ¬ P x → M.e x = x ∧ M.n x = x ∧ M.f x = x) :
    (M.restrict h).defect = M.defect := by
  have := (M.restrict h.compl).defect_of_isolated (fun x => by
    have := hiso x.1 x.2
    exact ⟨Subtype.ext this.1, Subtype.ext this.2.1, Subtype.ext this.2.2⟩)
  rw [defect_split h]; omega

end Map

end FCT
