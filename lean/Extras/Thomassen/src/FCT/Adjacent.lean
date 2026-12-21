import FCT.RingCut

/-!
# Face adjacency in a minimal counterexample

`Cubic`: every node has three darts (`n³ = 1`; with bridgeless this excludes degree 1).
`NoPinch`: no face passes twice through a node. In a face-minimal counterexample with these
properties, two faces share at most one edge (`one_edge`, from `ring_birkhoff` with `k = 2`).
Ours; nothing here comes from the Lean port.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function Relation

universe u

variable {D : Type u} [DecidableEq D] [Finite D] (G : Map D)

/-- Every node has three darts. -/
def Cubic : Prop := ∀ x, G.n (G.n (G.n x)) = x

/-- No face passes twice through a node (cubic form: `x` and `n x` are on different faces). -/
def NoPinch : Prop := ∀ x, ¬ G.f.SameCycle x (G.n x)

variable {G}

omit [DecidableEq D] [Finite D] in
theorem ninv2 (hc : G.Cubic) (y : D) : G.n.symm (G.n.symm y) = G.n y := by
  apply G.n.injective; apply G.n.injective
  simp [hc y]

omit [DecidableEq D] [Finite D] in
theorem f_e' (y : D) : G.f (G.e y) = G.n.symm y := f_e_eq G y

omit [DecidableEq D] in
theorem sc_f (y : D) : G.f.SameCycle y (G.f y) := Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)

omit [DecidableEq D] in
theorem nopinch' (hn : G.NoPinch) (y : D) : ¬ G.f.SameCycle y (G.n.symm y) := by
  intro h; exact hn (G.n.symm y) (by simpa using h.symm)

/-- **Two faces share at most one edge** in a face-minimal counterexample. -/
theorem one_edge (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable) {a c : D}
    (h1 : G.f.SameCycle a c) (h2 : G.f.SameCycle (G.e a) (G.e c)) : a = c := by
  classical
  by_contra hac
  set x : ℕ → D := fun i => if i = 0 then a else G.e c with hx
  have x0 : x 0 = a := rfl
  have x1 : x 1 = G.e c := rfl
  have hbr : ∀ y, ¬ G.f.SameCycle y (G.e y) := hb
  have hX : ∀ i j, i < 2 → j < 2 → (x i = x j ∨ x i = G.e (x j)) → i = j := by
    intro i j hi hj h
    interval_cases i <;> interval_cases j <;> simp only [x0, x1, (hp _).1] at h <;> try rfl
    · rcases h with h | h
      · exact absurd (h ▸ h1 : G.f.SameCycle (G.e c) c) (fun h' => hbr c h'.symm)
      · exact absurd h hac
    · rcases h with h | h
      · exact absurd (h ▸ h1 : G.f.SameCycle (G.e c) c) (fun h' => hbr c h'.symm)
      · exact absurd (G.e.injective h).symm hac
  have hF : ∀ i j, i < 2 → j < 2 → G.f.SameCycle (x i) (x j) → i = j := by
    intro i j hi hj h
    interval_cases i <;> interval_cases j <;> simp only [x0, x1] at h <;> try rfl
    · exact absurd (h1.symm.trans h) (hbr c)
    · exact absurd (h1.symm.trans h.symm) (hbr c)
  have hR : ∀ i, i < 2 → G.f.SameCycle (G.e (x i)) (x ((i + 1) % 2)) := by
    intro i hi
    interval_cases i
    · exact h2
    · simp only [x1, (hp _).1, show (1 + 1) % 2 = 0 by rfl, x0]; exact h1.symm
  apply hnc
  apply ring_birkhoff hp le_rfl hX hF hR hP hb hmin (by omega)
  · -- the `K` side: the third face at the node of `a`
    have hw' : G.f (G.e a) = G.n.symm a := f_e' a
    apply whole_K hp le_rfl hX hF hR hP (i := 0) (by omega)
    · rintro ⟨l, hl, h⟩
      simp only [x0] at h ⊢
      interval_cases l <;> simp only [x0, x1, hw', (hp c).1] at h
      · rcases h with h | h
        · exact nopinch' hn a (by rw [h])
        · have : G.f a = G.n a := by
            calc G.f a = G.f (G.e (G.e a)) := by rw [(hp a).1]
            _ = G.n.symm (G.e a) := f_e' _
            _ = G.n.symm (G.n.symm a) := by rw [← h]
            _ = G.n a := ninv2 hc a
          exact hn a (by rw [← this]; exact sc_f a)
      · rcases h with h | h
        · have : G.f c = G.n a := by
            calc G.f c = G.f (G.e (G.e c)) := by rw [(hp c).1]
            _ = G.n.symm (G.e c) := f_e' _
            _ = G.n.symm (G.n.symm a) := by rw [← h]
            _ = G.n a := ninv2 hc a
          exact hn a (h1.trans (by rw [← this]; exact sc_f c))
        · exact nopinch' hn a (by rw [h]; exact h1)
    · intro j hj h
      have hfe : G.f (G.e (G.f (G.e a))) = G.n a := by rw [f_e', f_e', ninv2 hc]
      interval_cases j <;> simp only [x0, x1] at h
      · exact hn a (h.trans (by rw [← hfe]; exact sc_f _))
      · exact hbr _ (((sc_f (G.e a)).symm.trans h2).trans h)
  · -- the other side: the third face at the node of `e a`
    have hw' : G.f a = G.n.symm (G.e a) := by rw [← f_e', (hp a).1]
    have nn : ∀ y, G.n (G.n y) = G.n.symm y := fun y => by rw [← ninv2 hc]; simp [hc y]
    apply whole_Kc hp le_rfl hX hF hR hP (i := 0) (by omega)
    · rintro ⟨l, hl, h⟩
      simp only [x0] at h ⊢
      interval_cases l <;> simp only [x0, x1, (hp c).1] at h
      · rcases h with h | h
        · have h3 : G.e a = G.n a := by
            have := congrArg G.n (hw'.symm.trans h); simpa using this
          have h4 : G.f (G.e a) = G.n (G.e a) := by rw [f_e', h3, nn]
          exact hn _ (by rw [← h4]; exact sc_f (G.e a))
        · exact hbr a (by rw [← h]; exact sc_f a)
      · rcases h with h | h
        · exact hbr c (h1.symm.trans (by rw [← h]; exact sc_f a))
        · have h4 : G.f (G.e c) = G.n (G.e a) := by rw [f_e', ← h, hw', ninv2 hc]
          exact hn _ (h2.trans (by rw [← h4]; exact sc_f _))
    · intro j hj h
      have hfe : G.f (G.e (G.f a)) = G.n (G.e a) := by rw [f_e', hw', ninv2 hc]
      interval_cases j <;> simp only [x0, x1] at h
      · exact hbr (G.f a) ((sc_f a).symm.trans h)
      · exact hn _ (h2.trans (h.trans (by rw [← hfe]; exact sc_f _)))

end FCT.Map
