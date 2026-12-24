import Thomassen.Bridge

/-!
# Thomassen's theorem for planar maps

Every plain planar bridgeless cubic map is 5-face-choosable: from any lists of at least five
colors, constant on faces, the faces can be colored so that the two faces at each edge differ.
(Dual: every planar triangulation, multiple edges allowed, is 5-choosable.)
-/

set_option linter.unusedSectionVars false

namespace FCT.Thom

open Equiv Function FCT FCT.Map Zoo.Thomassen

variable {D : Type} [Fintype D] [DecidableEq D]

theorem const_eq {β : Type} {M : Map D} {g : D → β} (hc : ∀ z, g (M.f z) = g z) {x y : D}
    (h : M.f.SameCycle x y) : g x = g y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hc]; exact ih
  | pred i ih =>
    rw [ih, sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
    have := hc (M.f⁻¹ ((M.f ^ (-(i : ℤ))) x))
    simpa using this

/-- The face of a dart, as a set of darts. -/
noncomputable def faceOf (M : Map D) (z : D) : Finset D := open Classical in Finset.univ.filter fun y => M.f.SameCycle z y

theorem faceLab_faceOf (M : Map D) : FaceLab M (faceOf M) := by
  refine ⟨fun z => ?_, fun x y h => ?_⟩
  · ext y; simp only [faceOf, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : M.f.SameCycle z (M.f z) := ⟨1, by simp⟩
    exact ⟨fun h => h1.trans h, fun h => h1.symm.trans h⟩
  · have : y ∈ faceOf M x := by
      rw [h]; simp only [faceOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Perm.SameCycle.refl _ _
    simpa [faceOf] using this

/-- Face adjacency on face labels. -/
def AdjF (M : Map D) (s t : Finset D) : Prop :=
  ∃ x y, faceOf M x = s ∧ faceOf M y = t ∧ Adjc M x y

theorem adjc_congr {M : Map D} {x x' y y' : D} (hx : M.f.SameCycle x x') (hy : M.f.SameCycle y y')
    (h : Adjc M x' y') : Adjc M x y := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, hx.trans h1, hy.trans h2⟩

theorem adjOK_faceOf (M : Map D) : AdjOK (AdjF M) M (faceOf M) := by
  intro x y
  constructor
  · rintro ⟨x', y', hx, hy, h⟩
    exact adjc_congr ((faceLab_faceOf M).inj _ _ hx).symm ((faceLab_faceOf M).inj _ _ hy).symm h
  · intro h; exact ⟨x, y, rfl, rfl, h⟩

/-- **Thomassen's theorem on planar maps** (cubic form): every plain planar bridgeless cubic
map is 5-face-choosable. -/
theorem five_choosable_cubic (M : Map D) (hp : M.Plain) (hP : M.Planar) (hb : M.Bridgeless)
    (hc : ∀ z, M.n (M.n (M.n z)) = z) (L : D → Finset ℕ) (hLf : ∀ z, L (M.f z) = L z)
    (hL : ∀ z, 5 ≤ (L z).card) :
    ∃ k : D → ℕ, (∀ z, k (M.f z) = k z) ∧ (∀ z, k (M.e z) ≠ k z) ∧ ∀ z, k z ∈ L z := by
  classical
  by_cases hD : Nonempty D
  swap
  · exact ⟨fun _ => 0, fun z => (hD ⟨z⟩).elim, fun z => (hD ⟨z⟩).elim, fun z => (hD ⟨z⟩).elim⟩
  obtain ⟨ρ⟩ := hD
  have hN : ClassN M ρ := ⟨hp, hP, hb, fun z _ => hc z,
    fun z z' h1 h2 h3 => cubic_unpinched hb (hc ρ) h1 h2 h3⟩
  have hG := bridge (Adj0 := AdjF M) (Fintype.card D) M ρ (faceOf M) le_rfl hN
    (faceLab_faceOf M) (adjOK_faceOf M)
  unfold Goal at hG
  have hF := faceLab_faceOf M
  have hLc : ∀ {x y}, M.f.SameCycle x y → L x = L y := fun h => const_eq hLf h
  -- lists on labels
  let LV : Finset D → Finset ℕ := fun s => if h : ∃ z, faceOf M z = s then L h.choose else ∅
  have hLV : ∀ z, LV (faceOf M z) = L z := by
    intro z
    have h : ∃ y, faceOf M y = faceOf M z := ⟨z, rfl⟩
    simp only [LV, dite_eq_left h]
    exact hLc (hF.inj _ _ h.choose_spec)
  have hsymm : ∀ u v, AdjF M u v → AdjF M v u := by
    rintro u v ⟨x, y, rfl, rfl, z, h1, h2⟩
    exact ⟨y, x, rfl, rfl, M.e z, h2, by rw [(hp z).1]; exact h1⟩
  have hirr : ∀ v, ¬ AdjF M v v := by
    rintro v ⟨x, y, rfl, hy, z, h1, h2⟩
    exact hb z (h1.symm.trans ((hF.inj _ _ hy).symm.trans h2))
  obtain ⟨α, hα⟩ : ∃ α, α ∈ L ρ := Finset.card_pos.1 (by have := hL ρ; omega)
  obtain ⟨β, hβ, hαβ⟩ : ∃ β, β ∈ L (M.e ρ) ∧ α ≠ β := by
    obtain ⟨β, hβ⟩ := Finset.card_pos.1 (show 0 < ((L (M.e ρ)).erase α).card by
      have := Finset.pred_card_le_card_erase (s := L (M.e ρ)) (a := α); have := hL (M.e ρ); omega)
    exact ⟨β, Finset.mem_of_mem_erase hβ, (Finset.ne_of_mem_erase hβ).symm⟩
  obtain ⟨c, ca, cb, cL, cP⟩ := thomassen hsymm hirr hG LV α β hαβ
    (fun v hv _ _ => by
      obtain ⟨z, -, rfl⟩ := mem_outer.1 hv
      rw [hLV]; have := hL z; omega)
    (fun v hv _ => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hv
      rw [hLV]; exact hL z)
  refine ⟨fun z => c (faceOf M z), fun z => by simp only [hF.const], fun z => ?_, fun z => ?_⟩
  · intro h
    exact cP _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      ((adjOK_faceOf M _ _).2 ⟨z, Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩) h.symm
  · by_cases ha : faceOf M z = faceOf M ρ
    · show c _ ∈ _; rw [ha, ca, hLc (hF.inj _ _ ha)]; exact hα
    by_cases hb' : faceOf M z = faceOf M (M.e ρ)
    · show c _ ∈ _; rw [hb', cb, hLc (hF.inj _ _ hb')]; exact hβ
    have := cL _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ha hb'
    rwa [hLV] at this

end FCT.Thom
