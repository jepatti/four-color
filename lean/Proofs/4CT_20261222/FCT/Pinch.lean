module

public import FCT.Adjacent

@[expose] public section

/-!
# The pinch lemma

If a face passes twice through a node, cutting the node there (`stepNF`) splits both the node and the
face, so by the Euler inequality the map falls apart into two pieces. Each piece has fewer faces, so
in a face-minimal setting both are colorable; permuting the colors of one piece makes the two halves
of the pinched face agree, which colors the map.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function Relation

universe u

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D}

/-- A nonempty plain bridgeless map has at least two faces. -/
theorem two_faces (hb : G.Bridgeless) (z : D) : 2 ≤ orbits G.f := by
  by_contra h
  push Not at h
  have hs : Subsingleton (Quotient (Perm.SameCycle.setoid G.f)) := by
    rw [← Finite.card_le_one_iff_subsingleton]; unfold orbits at h; omega
  exact hb z (Quotient.exact (hs.elim (Quotient.mk _ z) (Quotient.mk _ (G.e z))))

theorem plain_restrict {P : D → Prop} (hp : G.Plain) (h : G.Invariant P) : (G.restrict h).Plain := by
  intro z
  exact ⟨Subtype.ext (hp z.1).1, fun h' => (hp z.1).2 (congrArg Subtype.val h')⟩

/-- **Pinch lemma.** If two different darts of one node lie on one face, and every planar plain
bridgeless map with fewer faces is colorable, then the map is colorable. -/
theorem pinch (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow) {a b : D}
    (hab : a ≠ b) (hn : G.n.SameCycle a b) (hf : G.f.SameCycle a b) : G.FourColorable := by
  classical
  set M := G.stepNF a b with hM
  -- the cut disconnects
  have hd0 : G.defect = 0 := (planar_iff_defect G).1 hP
  have hsep : ¬ M.Conn a b := fun hc => by
    have := defect_stepNF_ss G a b hab hn hf hc; omega
  have hfM : orbits M.f = orbits G.f + 1 := by
    rw [hM, stepNF_f, orbits_eq, orbits_eq]; exact ncyc_swapL_split _ _ _ hab hf
  have hnM : orbits M.n = orbits G.n + 1 := by
    rw [hM, stepNF_n, orbits_eq, orbits_eq]
    have := ncyc_swapR_split G.n a b hab hn; unfold swapR at this; exact this
  have hcM := (comp_stepNF_le G a b (G.conn_of_sameCycle_f hf)).2
  have hdM : M.defect = 0 := by
    have d1 := G.defect_add; have d2 := M.defect_add
    rw [hM, stepNF_e] at d2; rw [← hM] at d2 hcM
    omega
  -- the two pieces
  set P : D → Prop := fun z => M.Conn z a with hPdef
  have hS : Equivalence M.Conn := EqvGen.is_equivalence _
  have hInv : M.Invariant P := by
    refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
    · have l : M.Conn z (M.e z) := EqvGen.rel _ _ (Or.inl rfl)
      exact ⟨fun h => hS.trans l h, fun h => hS.trans (hS.symm l) h⟩
    · have l : M.Conn z (M.n z) := EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      exact ⟨fun h => hS.trans l h, fun h => hS.trans (hS.symm l) h⟩
    · have l : M.Conn z (M.f z) := EqvGen.rel _ _ (Or.inr (Or.inr rfl))
      exact ⟨fun h => hS.trans l h, fun h => hS.trans (hS.symm l) h⟩
  have hds := M.defect_split hInv
  have hor := (M.orbits_split hInv).2.2
  have hpM : M.Plain := hp
  have hbM : M.Bridgeless := fun z h => hb z (by
    rw [hM, stepNF_f] at h; exact sameCycle_of_swapL_split _ _ _ hab hf h)
  have hbr : ∀ {Q : D → Prop} (hQ : M.Invariant Q), (M.restrict hQ).Bridgeless :=
    fun hQ z h => hbM z.1 ((Perm.sameCycle_subtypePerm (h := hQ.f)).1 h)
  have h1f := two_faces (hbr hInv) ⟨a, hS.refl a⟩
  have h2f := two_faces (hbr hInv.compl) ⟨b, fun h => hsep (hS.symm h)⟩
  obtain ⟨κ1, hκ1⟩ := hmin _ (M.restrict hInv) ((planar_iff_defect _).2 (by omega)) (plain_restrict hpM hInv)
    (hbr hInv) (by omega)
  obtain ⟨κ2, hκ2⟩ := hmin _ (M.restrict hInv.compl) ((planar_iff_defect _).2 (by omega)) (plain_restrict hpM hInv.compl)
    (hbr hInv.compl) (by omega)
  -- recolor the second piece so the two halves of the face agree
  set δ := κ1 ⟨a, hS.refl a⟩ ^^^ κ2 ⟨b, fun h => hsep (hS.symm h)⟩
  let c : D → Fin 4 := fun z => if h : P z then κ1 ⟨z, h⟩ else κ2 ⟨z, h⟩ ^^^ δ
  have cf : ∀ z, c (M.f z) = c z := by
    intro z
    by_cases h : P z
    · have h' : P (M.f z) := (hInv.f z).2 h
      simp only [c, dite_eq_left h, dite_eq_left h']
      exact (hκ1 ⟨z, h⟩).1
    · have h' : ¬ P (M.f z) := fun h2 => h ((hInv.f z).1 h2)
      simp only [c, dite_eq_right h, dite_eq_right h']
      rw [show (⟨M.f z, h'⟩ : {z // ¬ P z}) = (M.restrict hInv.compl).f ⟨z, h⟩ from rfl, (hκ2 ⟨z, h⟩).1]
  have ce : ∀ z, c (M.e z) ≠ c z := by
    intro z
    by_cases h : P z
    · have h' : P (M.e z) := (hInv.e z).2 h
      simp only [c, dite_eq_left h, dite_eq_left h']
      exact (hκ1 ⟨z, h⟩).2
    · have h' : ¬ P (M.e z) := fun h2 => h ((hInv.e z).1 h2)
      simp only [c, dite_eq_right h, dite_eq_right h']
      intro he
      have xc : ∀ p q r : Fin 4, p ^^^ r = q ^^^ r → p = q := by decide
      exact (hκ2 ⟨z, h⟩).2 (xc _ _ _ he)
  have cab : c a = c b := by
    have hb' : ¬ P b := fun h => hsep (hS.symm h)
    have xq : ∀ p q : Fin 4, p = q ^^^ (p ^^^ q) := by decide
    simp only [c, dite_eq_right hb']
    rw [dite_eq_left (hS.refl a)]
    exact xq _ _
  refine ⟨c, fun z => ⟨?_, ?_⟩⟩
  · -- `G.f = swap a b * M.f`
    have : G.f z = swap a b (M.f z) := by
      rw [hM, stepNF_f, Perm.mul_apply, swap_apply_self]
    rw [this, ← cf z]
    by_cases h1 : M.f z = a
    · rw [h1, swap_apply_left, cab]
    by_cases h2 : M.f z = b
    · rw [h2, swap_apply_right, cab]
    rw [swap_apply_of_ne_of_ne h1 h2]
  · exact ce z

end FCT.Map
