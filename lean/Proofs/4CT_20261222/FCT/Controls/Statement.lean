module

public import FCT.Map
public import FCT.Perm.SwapCycles
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Statement controls for `FourColorStatement`

Concrete maps that show each hypothesis of the theorem matters and the statement is
not vacuous:
* `k4`: the tetrahedron, planar and bridgeless, and four colorable (positive control).
* `edge1`: one edge in the plane: planar, has a bridge, not colorable (the bridgeless
  hypothesis is needed).
* `k7`: the seven mutually touching countries on the torus (dual of the K7 triangulation):
  bridgeless, plain, cubic, not planar, and NOT four colorable (planarity is needed).
Orbit and component counts are proved from explicit labelings checked by `decide`.
-/

namespace FCT.Controls.Stmt
open Equiv Function FCT FCT.Map

theorem card_quot {D : Type} (s : Setoid D) {c : ℕ} (lab : D → Fin c) (r : Fin c → D)
    (h1 : ∀ x y, s x y → lab x = lab y) (h2 : ∀ i, lab (r i) = i) (h3 : ∀ x, s (r (lab x)) x) :
    Nat.card (Quotient s) = c := by
  have e : Quotient s ≃ Fin c :=
    { toFun := Quotient.lift lab h1
      invFun := fun i => Quotient.mk s (r i)
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h x => exact Quotient.sound (h3 x)
      right_inv := fun i => h2 i }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem orbits_of_label {m c : ℕ} {p : Perm (Fin m)} (lab : Fin m → Fin c) (r : Fin c → Fin m)
    (d : Fin m → ℕ) (hstep : ∀ x, lab (p x) = lab x) (h2 : ∀ i, lab (r i) = i)
    (hd : ∀ x, (⇑p)^[d x] (r (lab x)) = x) : orbits p = c := by
  unfold orbits
  refine card_quot _ lab r (fun x y h => ?_) h2 (fun x => ?_)
  · exact sameCycle_rec p (R := fun x y => lab x = lab y) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      (fun z => (hstep z).symm) h
  · have := sameCycle_iter (σ := p) (d x) (r (lab x)); rwa [hd x] at this

theorem link_iterF {D : Type} (M : Map D) (k : ℕ) (y : D) :
    Relation.EqvGen M.Link y ((⇑M.f)^[k] y) := by
  induction k generalizing y with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    rw [iterate_succ_apply]
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))) (ih _)

theorem link_iterE {D : Type} (M : Map D) (k : ℕ) (y : D) :
    Relation.EqvGen M.Link y ((⇑M.e)^[k] y) := by
  induction k generalizing y with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    rw [iterate_succ_apply]
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)) (ih _)

theorem components_one {m : ℕ} (M : Map (Fin m)) (b : Fin m) (a e c : Fin m → ℕ)
    (h : ∀ x, (⇑M.f)^[a x] ((⇑M.e)^[e x] ((⇑M.f)^[c x] b)) = x) : M.components = 1 := by
  unfold components
  refine card_quot _ (fun _ => 0) (fun _ => b) (fun _ _ _ => rfl) (fun i => Subsingleton.elim _ _)
    (fun x => ?_)
  show Relation.EqvGen M.Link b x
  rw [← h x]
  exact ((link_iterF M _ b).trans _ _ _ (link_iterE M _ _)).trans _ _ _ (link_iterF M _ _)

/-- A coloring is constant along faces. -/
theorem col_iter {D : Type} {M : Map D} {k : D → Fin 4} (hk : M.Coloring k) (n : ℕ) (y : D) :
    k ((⇑M.f)^[n] y) = k y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, ih, (hk y).1]

def k4ET : Fin 12 → Fin 12 := ![3, 7, 11, 0, 10, 8, 9, 1, 5, 6, 4, 2]
def k4EI : Fin 12 → Fin 12 := ![3, 7, 11, 0, 10, 8, 9, 1, 5, 6, 4, 2]
def k4E : Perm (Fin 12) := ⟨k4ET, k4EI, by decide, by decide⟩
def k4FT : Fin 12 → Fin 12 := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9]
def k4FI : Fin 12 → Fin 12 := ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10]
def k4F : Perm (Fin 12) := ⟨k4FT, k4FI, by decide, by decide⟩
def k4 : Map (Fin 12) := ⟨k4E, (k4F * k4E)⁻¹, k4F, fun x => by simp⟩
theorem k4_n : ∀ x, k4.n x = (k4F * k4E)⁻¹ x := fun _ => rfl
theorem k4_orb_e : orbits k4.e = 6 :=
  orbits_of_label (c := 6) ![0, 1, 2, 0, 3, 4, 5, 1, 4, 5, 3, 2] ![0, 1, 2, 4, 5, 6] ![0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem k4_orb_n : orbits k4.n = 4 :=
  orbits_of_label (c := 4) ![0, 1, 2, 1, 0, 3, 3, 2, 1, 2, 3, 0] ![0, 1, 2, 5] ![0, 0, 0, 1, 2, 0, 2, 1, 2, 2, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem k4_orb_f : orbits k4.f = 4 :=
  orbits_of_label (c := 4) ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3] ![0, 3, 6, 9] ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem k4_comp : k4.components = 1 :=
  components_one k4 0 ![0, 0, 0, 0, 1, 2, 2, 0, 1, 1, 2, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 2, 2] (by decide +kernel)

theorem k4_planar : k4.Planar := by
  unfold Planar; rw [k4_comp, k4_orb_e, k4_orb_n, k4_orb_f, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem k4_bridgeless : k4.Bridgeless := by
  have hne : ∀ x, (![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3] : Fin 12 → Fin 4) x ≠ (![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3] : Fin 12 → Fin 4) (k4.e x) := by decide +kernel
  intro x hx
  exact hne x (sameCycle_rec k4.f (R := fun x y => (![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3] : Fin 12 → Fin 4) x =
    (![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3] : Fin 12 → Fin 4) y) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (by decide +kernel) hx)

theorem k4_colorable : k4.FourColorable :=
  ⟨![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3], by unfold Coloring; decide +kernel⟩

/-- One edge alone in the plane: a bridge. -/
def edge1 : Map (Fin 2) := ⟨swap 0 1, 1, swap 0 1, fun x => by revert x; decide⟩

theorem edge1_planar : edge1.Planar := by
  unfold Planar
  rw [orbits_of_label (p := edge1.e) (c := 1) ![0, 0] ![0] ![0, 1] (by decide) (by decide) (by decide),
    orbits_of_label (p := edge1.n) (c := 2) ![0, 1] ![0, 1] ![0, 0] (by decide) (by decide) (by decide),
    orbits_of_label (p := edge1.f) (c := 1) ![0, 0] ![0] ![0, 1] (by decide) (by decide) (by decide),
    components_one edge1 0 ![0, 1] ![0, 0] ![0, 0] (by decide),
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem edge1_not_bridgeless : ¬ edge1.Bridgeless := fun h => h 0 ⟨1, by decide⟩

theorem edge1_not_colorable : ¬ edge1.FourColorable := by
  rintro ⟨k, hk⟩
  have h1 := (hk 0).1; have h2 := (hk 0).2
  exact h2 (by simpa [edge1] using h1)

def k7ET : Fin 42 → Fin 42 := ![9, 22, 17, 36, 25, 32, 15, 28, 23, 0, 31, 38, 21, 34, 29, 6, 37, 2, 27, 40, 35, 12, 1, 8, 33, 4, 41, 18, 7, 14, 39, 10, 5, 24, 13, 20, 3, 16, 11, 30, 19, 26]
def k7EI : Fin 42 → Fin 42 := ![9, 22, 17, 36, 25, 32, 15, 28, 23, 0, 31, 38, 21, 34, 29, 6, 37, 2, 27, 40, 35, 12, 1, 8, 33, 4, 41, 18, 7, 14, 39, 10, 5, 24, 13, 20, 3, 16, 11, 30, 19, 26]
def k7E : Perm (Fin 42) := ⟨k7ET, k7EI, by decide, by decide⟩
def k7FT : Fin 42 → Fin 42 := ![1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16, 17, 12, 19, 20, 21, 22, 23, 18, 25, 26, 27, 28, 29, 24, 31, 32, 33, 34, 35, 30, 37, 38, 39, 40, 41, 36]
def k7FI : Fin 42 → Fin 42 := ![5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16, 23, 18, 19, 20, 21, 22, 29, 24, 25, 26, 27, 28, 35, 30, 31, 32, 33, 34, 41, 36, 37, 38, 39, 40]
def k7F : Perm (Fin 42) := ⟨k7FT, k7FI, by decide, by decide⟩
def k7 : Map (Fin 42) := ⟨k7E, (k7F * k7E)⁻¹, k7F, fun x => by simp⟩
theorem k7_n : ∀ x, k7.n x = (k7F * k7E)⁻¹ x := fun _ => rfl
theorem k7_orb_e : orbits k7.e = 21 :=
  orbits_of_label (c := 21) ![0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10, 11, 12, 13, 6, 14, 2, 15, 16, 17, 11, 1, 8, 18, 4, 19, 15, 7, 13, 20, 9, 5, 18, 12, 17, 3, 14, 10, 20, 16, 19] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20, 24, 26, 30] ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem k7_orb_n : orbits k7.n = 14 :=
  orbits_of_label (c := 14) ![0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 0, 9, 2, 10, 11, 7, 6, 3, 8, 12, 13, 10, 2, 1, 11, 5, 4, 12, 8, 7, 13, 9, 0, 5, 11, 10, 4, 3, 6, 9, 13, 12] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 19, 20] ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 1, 2, 1, 2, 0, 0, 1, 1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem k7_orb_f : orbits k7.f = 7 :=
  orbits_of_label (c := 7) ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6] ![0, 6, 12, 18, 24, 30, 36] ![0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem k7_comp : k7.components = 1 :=
  components_one k7 0 ![0, 0, 0, 0, 0, 0, 3, 4, 5, 0, 1, 2, 1, 2, 3, 4, 5, 0, 2, 3, 4, 5, 0, 1, 5, 0, 1, 2, 3, 4, 4, 5, 0, 1, 2, 3, 0, 1, 2, 3, 4, 5] ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![0, 1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 3, 3, 3, 3, 3, 3] (by decide +kernel)

theorem k7_not_planar : ¬ k7.Planar := by
  unfold Planar; rw [k7_comp, k7_orb_e, k7_orb_n, k7_orb_f, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

theorem k7_bridgeless : k7.Bridgeless := by
  have hne : ∀ x, (![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6] : Fin 42 → Fin 7) x ≠ (![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6] : Fin 42 → Fin 7) (k7.e x) := by decide +kernel
  intro x hx
  exact hne x (sameCycle_rec k7.f (R := fun x y => (![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6] : Fin 42 → Fin 7) x =
    (![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6] : Fin 42 → Fin 7) y) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (by decide +kernel) hx)

theorem k7_plain : k7.Plain := by unfold Plain; decide +kernel

theorem k7_cubic : ∀ x, k7.n (k7.n (k7.n x)) = x ∧ k7.n x ≠ x := by decide +kernel

/-- Seven pairwise touching faces cannot be four colored. -/
theorem k7_not_colorable : ¬ k7.FourColorable := by
  rintro ⟨k, hk⟩
  let lab : Fin 42 → Fin 7 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6]
  let r : Fin 7 → Fin 42 := ![0, 6, 12, 18, 24, 30, 36]
  let d : Fin 42 → ℕ := ![0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5]
  have hd : ∀ x, (⇑k7.f)^[d x] (r (lab x)) = x := by decide +kernel
  have hkc : ∀ x, k x = k (r (lab x)) := fun x => by rw [← col_iter hk (d x) (r (lab x)), hd x]
  have adj : ∀ i j : Fin 7, i ≠ j → ∃ x, lab x = i ∧ lab (k7.e x) = j := by decide +kernel
  have inj : Function.Injective (fun i => k (r i)) := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx, hy⟩ := adj i j hne
    have := (hk x).2
    rw [hkc x, hkc (k7.e x), hx, hy] at this
    exact this hij.symm
  have := Fintype.card_le_of_injective _ inj
  simp at this

/-- Planarity is essential: without it the statement fails on the torus. -/
theorem torus_counterexample : ∃ (D : Type) (_ : Finite D) (M : Map D),
    M.Bridgeless ∧ ¬ M.Planar ∧ ¬ M.FourColorable :=
  ⟨Fin 42, inferInstance, k7, k7_bridgeless, k7_not_planar, k7_not_colorable⟩

end FCT.Controls.Stmt
