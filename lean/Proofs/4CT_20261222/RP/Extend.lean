module

public import RP.Pixels

@[expose] public section

/-!
# Growing a class along a walk until it touches another class

Pixels are in class `A`, class `B`, or free (`F`). Along a walk from an `A`-pixel to a
`B`-pixel, add the free pixels met before the first `B`-pixel to `A`. The added set `E`
consists of free pixels on the walk, each joined to `A` inside `A ∪ E`, and some pixel of
`A ∪ E` is side-adjacent to a `B`-pixel.
-/

namespace RP

theorem extend_walk {S A B F : ℤ × ℤ → Prop} (hAB : ∀ P, A P → ¬ B P) (hFB : ∀ P, F P → ¬ B P)
    (hS : ∀ P, S P → A P ∨ B P ∨ F P) {X Y : ℤ × ℤ} (w : PWalk S X Y) (hX : A X) (hY : B Y) :
    ∃ E : ℤ × ℤ → Prop, (∀ P, E P → F P ∧ S P) ∧
      (∀ P, E P → ∃ Q, A Q ∧ PWalk (fun R => A R ∨ E R) P Q) ∧
      ∃ P Q, (A P ∨ E P) ∧ B Q ∧ ZAdj P Q := by
  let Good : (ℤ × ℤ → Prop) → Prop := fun E => (∀ P, E P → F P ∧ S P) ∧
    (∀ P, E P → ∃ Q, A Q ∧ PWalk (fun R => A R ∨ E R) P Q)
  let Done : Prop := ∃ E, Good E ∧ ∃ P Q, (A P ∨ E P) ∧ B Q ∧ ZAdj P Q
  have key : ∀ Z, PWalk S X Z → Done ∨ ∃ E, Good E ∧ (A Z ∨ E Z) := by
    intro Z wz
    induction wz with
    | refl => exact Or.inr ⟨fun _ => False, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, Or.inl hX⟩
    | @tail Y' Z _ hst ih =>
      rcases ih with hd | ⟨E, ⟨hE1, hE2⟩, hY'⟩
      · exact Or.inl hd
      obtain ⟨hadj, -, hSZ⟩ := hst
      rcases hS Z hSZ with hA | hB | hF
      · exact Or.inr ⟨E, ⟨hE1, hE2⟩, Or.inl hA⟩
      · exact Or.inl ⟨E, ⟨hE1, hE2⟩, Y', Z, hY', hB, hadj⟩
      · refine Or.inr ⟨fun P => E P ∨ P = Z, ⟨fun P hP => ?_, fun P hP => ?_⟩, Or.inr (Or.inr rfl)⟩
        · rcases hP with hP | rfl
          · exact hE1 P hP
          · exact ⟨hF, hSZ⟩
        · have mono : ∀ {P Q}, PWalk (fun R => A R ∨ E R) P Q →
              PWalk (fun R => A R ∨ (E R ∨ R = Z)) P Q :=
            fun w => pwalk_mono (fun R hR => hR.elim Or.inl (fun h => Or.inr (Or.inl h))) w
          rcases hP with hP | rfl
          · obtain ⟨Q, hQ, wq⟩ := hE2 P hP
            exact ⟨Q, hQ, mono wq⟩
          · have step : ZAdj P Y' := zadj_symm hadj
            rcases hY' with hA' | hE'
            · exact ⟨Y', hA', Relation.ReflTransGen.single ⟨step, Or.inr (Or.inr rfl), Or.inl hA'⟩⟩
            · obtain ⟨Q, hQ, wq⟩ := hE2 Y' hE'
              exact ⟨Q, hQ, Relation.ReflTransGen.head
                ⟨step, Or.inr (Or.inr rfl), Or.inr (Or.inl hE')⟩ (mono wq)⟩
  rcases key Y w with ⟨E, hE, h⟩ | ⟨E, ⟨hE1, -⟩, hYE⟩
  · exact ⟨E, hE.1, hE.2, h⟩
  · rcases hYE with h | h
    · exact absurd hY (hAB Y h)
    · exact absurd hY (hFB Y (hE1 Y h).1)

end RP
