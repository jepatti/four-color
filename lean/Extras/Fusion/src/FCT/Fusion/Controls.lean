import FCT.Fusion.Main

/-! # Controls: the 4-wheel and the 5-wheel -/

namespace FCT.Fusion

/-- One inner vertex joined to the whole ring. -/
def Wheel (w : List K) : Prop := ∃ x, x ∉ w

/-- Control: the 5-wheel is not D-reducible. -/
theorem wheel5 : ¬ DRed 5 Wheel := fun h => by
  obtain ⟨w, h1, x, h2⟩ := h _ (cons_four le_rfl) (fun w h => ⟨h.1, h.2.1⟩) ⟨[0, (1, 0), 0, (0, 1), (1, 1)], rfl, by unfold Ring; decide, by decide⟩
  exact h2 (h1.2.2 x)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
theorem fact1 : ∀ a b c d : K, (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d) → c - a ≠ 0 ∧ ¬ same (c - a) a b ∧ ¬ same (c - a) a d ∧ ¬ same (c - a) b c := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
theorem fact2 : ∀ a b c d : K, (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d) → (∃ x, x ≠ a + (c - a) ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) ∧ ∃ x, x ≠ a ∧ x ≠ b + (c - a) ∧ x ≠ c ∧ x ≠ d := by decide +kernel

/-- Control: the 4-wheel is D-reducible. -/
theorem wheel4 : DRed 4 Wheel := by
  intro D hD hl ⟨w, hw⟩
  by_contra hno
  have all : ∀ w, D w → ∀ x, x ∈ w := fun w h x => by by_contra e; exact hno ⟨w, h, x, e⟩
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, w = [a, b, c, d] := by
    have := (hl w hw).1
    match w, this with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have q := all _ hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at q
  obtain ⟨f1, f2, f3, f4⟩ := fact1 a b c d q
  obtain ⟨⟨x, x1, x2, x3, x4⟩, y, y1, y2, y3, y4⟩ := fact2 a b c d q
  obtain ⟨r, A, f⟩ := hD _ hw _ f1
  classical
  have n1 : ¬ r 0 1 := fun h => f2 (A.ty (by simp) (by simp) h)
  have n3 : ¬ r 0 3 := fun h => f3 (A.ty (by simp) (by simp) h)
  have n4 : ¬ r 1 2 := fun h => f4 (A.ty (by simp) (by simp) h)
  have fl : ∀ i, D (sw (c - a) (fun j => decide (r i j)) [a, b, c, d]) := fun i => f _ fun j k _ _ h => by
    simp only [decide_eq_decide]; exact ⟨fun h' => A.trans h' h, fun h' => A.trans h' (A.symm h)⟩
  by_cases h : r 0 2
  · have n5 : ¬ r 1 3 := fun h' => n1 (A.nc (by omega) (by omega) (by omega) (by simp) h h')
    have := fl 1
    simp [sw, List.mapIdx_cons, A.refl 1, n4, n5, show ¬ r 1 0 from fun h => n1 (A.symm h)] at this
    have := all _ this y
    simp [y1, y3, y4] at this
    exact y2 (by simpa using this)
  · have := fl 0
    simp [sw, List.mapIdx_cons, A.refl 0, n1, n3, h] at this
    have := all _ this x
    simp [x2, x3, x4] at this

/-- Use: three 5-wheels round a vertex of degree 6 that has three ring neighbors (ring 9) do not make a D-reducible configuration. -/
example : ¬ DRed 9 (Fused 3 (fun _ => 1) (fun _ => 2) fun _ => Wheel) := by
  have := fused (t := 3) (r := fun _ => 1) (l := fun _ => 2) (E := fun _ => Wheel) (fun _ _ => le_rfl) (by decide) (by decide)
    (fun _ _ σ w ⟨x, h⟩ => ⟨σ x, by simpa using h⟩) fun _ _ => wheel5
  simpa using this

end FCT.Fusion
