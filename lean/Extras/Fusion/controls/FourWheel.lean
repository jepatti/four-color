import FCT.Fusion.Controls
/-! Must fail: the proof for the 5-wheel does not work for the 4-wheel, which is D-reducible. -/
namespace FCT.Fusion
example : ¬ DRed 4 Wheel := fun h => by
  obtain ⟨w, h1, x, h2⟩ := h _ (cons_four (by decide)) (fun w h => ⟨h.1, h.2.1⟩) ⟨[0, (1, 0), (0, 1), (1, 1)], rfl, by unfold Ring; decide, by decide⟩
  exact h2 (h1.2.2 x)
end FCT.Fusion
