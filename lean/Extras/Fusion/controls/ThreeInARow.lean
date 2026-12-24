import FCT.Fusion.Controls
/-! Must fail: three ring neighbors in a row, with one sector, are not enough for the theorem. -/
open FCT.Fusion
example : ¬ DRed (∑ i ∈ Finset.range 1, (3 + 2)) (Fused 1 (fun _ => 3) (fun _ => 2) fun _ => Wheel) :=
  fused (fun _ _ => by decide) (by decide) (by decide) (fun _ _ σ _ ⟨x, h⟩ => ⟨σ x, by simpa using h⟩) fun _ _ => wheel5
