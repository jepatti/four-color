module

public import FranklinWheel.MergeKit
public import FCT.Cubic

@[expose] public section

/-!
# Merging faces lowers the face count

Delete edges whose two sides lie in an `f`-closed set `Q` of darts. If the kept darts of `Q` all
lie on one merged face, and `Q` meets at least two old faces, the merged map has fewer faces.
Faces away from `Q` are untouched, and all of `Q` becomes one face.
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function

universe u

namespace Map

variable {D : Type u} [DecidableEq D] [Finite D] {M : Map D}

section count

variable (hp : M.Plain) {K Q : D → Prop} (hK : M.EClosed K) (hQ : ∀ z, Q (M.f z) ↔ Q z)
  (hout : ∀ z, ¬ Q z → K z)
include hp hK hQ hout

/-- Away from `Q`, the merged face steps are the old face steps. -/
theorem merge_iter_away (z : {z // K z}) (hz : ¬ Q z.1) (k : ℕ) :
    ((⇑(M.merge K).f)^[k] z).1 = (⇑M.f)^[k] z.1 ∧ ¬ Q ((⇑M.f)^[k] z.1) := by
  induction k with
  | zero => exact ⟨rfl, hz⟩
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    have hq : ¬ Q (M.f ((⇑M.f)^[k] z.1)) := by rw [hQ]; exact ih.2
    refine ⟨?_, hq⟩
    rw [merge_f_keep hp hK _ (by rw [ih.1]; exact hout _ hq), ih.1]

theorem q_of_sameCycle {a b : D} (h : M.f.SameCycle a b) : Q a ↔ Q b := by
  obtain ⟨k, -, rfl⟩ := exists_iter_lt M.f h
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', hQ]; exact ih

theorem merge_sc_away {z z' : {z // K z}} (hz : ¬ Q z.1) (h : (M.merge K).f.SameCycle z z') :
    M.f.SameCycle z.1 z'.1 ∧ ¬ Q z'.1 := by
  obtain ⟨k, -, rfl⟩ := exists_iter_lt _ h
  have := merge_iter_away hp hK hQ hout z hz k
  rw [this.1]
  exact ⟨sameCycle_iter M.f k z.1, this.2⟩

/-- **Merging lowers the face count.** -/
theorem faces_merge_lt (w0 : {z // K z}) (hw0 : Q w0.1)
    (hone : ∀ z : {z // K z}, Q z.1 → (M.merge K).f.SameCycle z w0)
    {y : D} (hy : Q y) (hyw : ¬ M.f.SameCycle y w0.1) :
    orbits (M.merge K).f < orbits M.f := by
  classical
  let S' := Perm.SameCycle.setoid (M.merge K).f
  let S := Perm.SameCycle.setoid M.f
  let g : {z // K z} → Quotient S := fun z => if Q z.1 then ⟦w0.1⟧ else ⟦z.1⟧
  have gq : ∀ z z' : {z // K z}, (M.merge K).f.SameCycle z z' → g z = g z' := by
    intro z z' h
    by_cases hz : Q z.1
    · by_cases hz' : Q z'.1
      · simp [g, hz, hz']
      · exact absurd hz (merge_sc_away hp hK hQ hout hz' h.symm).2
    · obtain ⟨h1, h2⟩ := merge_sc_away hp hK hQ hout hz h
      simp only [g, hz, h2, ite_false]
      exact Quotient.sound h1
  let φ : Quotient S' → Quotient S := Quotient.lift g gq
  have hinj : Injective φ := by
    intro a b hab
    induction a using Quotient.inductionOn with | _ z => ?_
    induction b using Quotient.inductionOn with | _ z' => ?_
    change g z = g z' at hab
    apply Quotient.sound
    change (M.merge K).f.SameCycle z z'
    by_cases hz : Q z.1 <;> by_cases hz' : Q z'.1 <;> simp only [g, hz, hz', ite_true, ite_false] at hab
    · exact (hone z hz).trans (hone z' hz').symm
    · exact absurd ((q_of_sameCycle hp hK hQ hout (Quotient.exact hab)).1 hw0) hz'
    · exact absurd ((q_of_sameCycle hp hK hQ hout (Quotient.exact hab)).2 hw0) hz
    · obtain ⟨k, -, hk⟩ := exists_iter_lt M.f (Quotient.exact hab : M.f.SameCycle z.1 z'.1)
      have := (merge_iter_away hp hK hQ hout z hz k).1
      rw [hk] at this
      have e : (⇑(M.merge K).f)^[k] z = z' := Subtype.ext this
      rw [← e]; exact sameCycle_iter _ k z
  refine natCard_lt φ hinj ⟦y⟧ ?_
  intro a ha
  induction a using Quotient.inductionOn with | _ z => ?_
  change g z = ⟦y⟧ at ha
  by_cases hz : Q z.1 <;> simp only [g, hz, ite_true, ite_false] at ha
  · exact hyw (Quotient.exact ha).symm
  · exact hz ((q_of_sameCycle hp hK hQ hout (Quotient.exact ha)).2 hy)

end count

end Map

end FCT
