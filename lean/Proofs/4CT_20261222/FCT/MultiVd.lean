module

public import FCT.DelMany

@[expose] public section

/-!
# Validity of deleting several edges from face classes

The faces met by the deleted edges `y 0, …, y (m-1)` have pairwise distinct representatives
`ρ t`; edge `y i` joins faces `α i` and `β i`. Labels `labN α β j` are a union-find run over the
first `j` edges. `MRel` (faces glued along the deleted edges) is then the label relation on these
faces and the face relation elsewhere (`mrel_class`). If every edge joins two different labels
when it is deleted and no kept edge joins two faces of one label, the deletion is valid
(`vd_of_labels`).
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function

universe u

/-- Labels after merging along the first `j` edges. -/
def labN (α β : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, t => t
  | j + 1, t => if labN α β j t = labN α β j (β j) then labN α β j (α j) else labN α β j t

theorem labN_pres {α β : ℕ → ℕ} {j x y : ℕ} (h : labN α β j x = labN α β j y) :
    labN α β (j + 1) x = labN α β (j + 1) y := by
  simp only [labN, h]

theorem labN_le {α β : ℕ → ℕ} {j j' x y : ℕ} (hj : j ≤ j') (h : labN α β j x = labN α β j y) :
    labN α β j' x = labN α β j' y := by
  induction j' with
  | zero => have : j = 0 := by omega
            subst this; exact h
  | succ j' ih =>
    rcases Nat.lt_or_eq_of_le hj with h' | h'
    · exact labN_pres (ih (by omega))
    · subst h'; exact h

theorem labN_edge {α β : ℕ → ℕ} {i j : ℕ} (hij : i < j) :
    labN α β j (α i) = labN α β j (β i) := by
  apply labN_le (j := i + 1) hij
  simp only [labN]
  by_cases h : labN α β i (α i) = labN α β i (β i)
  · simp [h]
  · simp [h]

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D}

section Class

variable {y : ℕ → D} {ρ : ℕ → D} {α β : ℕ → ℕ} {p : ℕ}

/-- Faces glued along the first `j` deleted edges. -/
theorem mrel_class {m : ℕ} (hα : ∀ i < m, G.f.SameCycle (y i) (ρ (α i)))
    (hβ : ∀ i < m, G.f.SameCycle (G.e (y i)) (ρ (β i)))
    (hαp : ∀ i < m, α i < p) (hβp : ∀ i < m, β i < p)
    (hρ : ∀ t t', t < p → t' < p → G.f.SameCycle (ρ t) (ρ t') → t = t') {j : ℕ} (hj : j ≤ m)
    {u w : D}
    (h : MRel G (fun z => ∃ i < j, z = y i) u w) :
    G.f.SameCycle u w ∨ ∃ t t', t < p ∧ t' < p ∧ G.f.SameCycle u (ρ t) ∧
      G.f.SameCycle w (ρ t') ∧ labN α β j t = labN α β j t' := by
  induction h with
  | rel a b h =>
    rcases h with h | ⟨⟨i, hi, rfl⟩, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨α i, β i, hαp i (by omega), hβp i (by omega), hα i (by omega),
        hβ i (by omega), labN_edge hi⟩
  | refl a => exact Or.inl (Perm.SameCycle.refl _ _)
  | symm a b _ ih =>
    rcases ih with h | ⟨t, t', ht, ht', h1, h2, h3⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨t', t, ht', ht, h2, h1, h3.symm⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h1 | ⟨t1, t1', ht1, ht1', a1, b1, l1⟩ <;>
      rcases ih2 with h2 | ⟨t2, t2', ht2, ht2', b2, c2, l2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inr ⟨t2, t2', ht2, ht2', h1.trans b2, c2, l2⟩
    · exact Or.inr ⟨t1, t1', ht1, ht1', a1, h2.symm.trans b1, l1⟩
    · have := hρ _ _ ht1' ht2 (b1.symm.trans b2)
      subst this
      exact Or.inr ⟨t1, t2', ht1, ht2', a1, c2, l1.trans l2⟩

theorem vd_of_labels (hb : G.Bridgeless) (m : ℕ) (hα : ∀ i < m, G.f.SameCycle (y i) (ρ (α i)))
    (hβ : ∀ i < m, G.f.SameCycle (G.e (y i)) (ρ (β i)))
    (hαp : ∀ i < m, α i < p) (hβp : ∀ i < m, β i < p)
    (hρ : ∀ t t', t < p → t' < p → G.f.SameCycle (ρ t) (ρ t') → t = t')
    (hdist : ∀ i j, i < j → j < m → y j ≠ y i ∧ y j ≠ G.e (y i))
    (hnode : ∀ i < m, ¬ G.n.SameCycle (y i) (G.e (y i)))
    (hfor : ∀ j < m, labN α β j (α j) ≠ labN α β j (β j))
    (hkept : ∀ z, KeptS G (fun z => ∃ i < m, z = y i) z → ∀ t t', t < p → t' < p →
      G.f.SameCycle z (ρ t) → G.f.SameCycle (G.e z) (ρ t') → labN α β m t ≠ labN α β m t') :
    Vd G (fun _ => False) ((List.range m).map y) := by
  have main : ∀ r j, j + r = m →
      Vd G (fun z => ∃ i < j, z = y i) ((List.range r).map (fun i => y (j + i))) := by
    intro r
    induction r with
    | zero =>
      intro j hj
      have hjm : j = m := by omega
      subst hjm
      simp only [List.range_zero, List.map_nil, Vd]
      intro z hz hm
      rcases mrel_class hα hβ hαp hβp hρ le_rfl hm with h | ⟨t, t', ht, ht', h1, h2, h3⟩
      · exact hb z h
      · exact hkept z hz t t' ht ht' h1 h2 h3
    | succ r ih =>
      intro j hj
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Vd, Nat.add_zero]
      refine ⟨?_, ?_, hnode j (by omega), ?_⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact hdist i j hi (by omega)
      · intro hm
        rcases mrel_class hα hβ hαp hβp hρ (show j ≤ m by omega) hm with
          h | ⟨t, t', ht, ht', h1, h2, h3⟩
        · exact hb _ h
        · have e1 := hρ _ _ (hαp j (by omega)) ht ((hα j (by omega)).symm.trans h1)
          have e2 := hρ _ _ (hβp j (by omega)) ht' ((hβ j (by omega)).symm.trans h2)
          subst e1; subst e2
          exact hfor j (by omega) h3
      · have hS : (fun z => z = y j ∨ ∃ i < j, z = y i) = (fun z => ∃ i < j + 1, z = y i) := by
          funext z
          apply propext
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact ⟨j, by omega, rfl⟩
            · exact ⟨i, by omega, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | h
            · exact Or.inr ⟨i, h, rfl⟩
            · subst h; exact Or.inl rfl
        rw [hS]
        have := ih (j + 1) (by omega)
        have hf : (fun i => y (j + 1 + i)) = (fun i => y (j + (i + 1))) := by
          funext i; congr 1; omega
        rw [hf] at this
        exact this
  have := main m 0 (by omega)
  have hS : (fun z => ∃ i < 0, z = y i) = (fun _ => False) := by
    funext z; simp
  rw [hS] at this
  simpa using this

end Class

end FCT.Map
