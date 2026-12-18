import FourColorGeometry.Sym.Perm

/-!
# Assembling one-step family lemmas into a Kempe co-closure

A *family* is a set of traces written in its own color names (`T`), the color renaming `g` from the original
names to its own, and a level. The single hypothesis `StepOK` says: every chromogram matching a trace of a family
is matched by a trace that is either good (`P`, read back in original names) or lies in a family of strictly
smaller level. Then every trace of every family lies in the Kempe co-closure of `P` (descent on the level).
With a cover lemma (every trace to be reduced is good or in some family) this is the coloring half of a
reducibility proof for a whole infinite family of configurations.
-/

namespace FourColor.Sym

open FourColor

structure Fam where
  /-- traces of the family, in the family's own color names -/
  T : List Color → Prop
  /-- renaming from original color names to the family's own -/
  g : EdgePerm
  lev : ℕ

/-- a trace (original names) lies in the family -/
def Fam.Has (F : Fam) (et : List Color) : Prop := F.T (et.map F.g)

/-- one Kempe step per family, landing in `P` or a family of smaller level -/
def StepOK (fams : List Fam) (P : List Color → Prop) : Prop :=
  ∀ F ∈ fams, ∀ et, F.T et → ∀ w, matchg [] et w → ∃ et', matchg [] et' w ∧
    (P (et'.map ⇑(F.g⁻¹)) ∨ ∃ F' ∈ fams, F'.lev < F.lev ∧ F'.Has (et'.map ⇑(F.g⁻¹)))

theorem map_inv_map (g : EdgePerm) (l : List Color) : (l.map ⇑(g⁻¹)).map g = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  congr 1
  funext c
  simp

theorem map_map_inv (g : EdgePerm) (l : List Color) : (l.map g).map ⇑(g⁻¹) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  congr 1
  funext c
  simp

open Classical in
/-- **Assembly.** Every trace of every family is in the Kempe co-closure of `P`. -/
theorem coclosure_of_families (fams : List Fam) (P : List Color → Prop)
    (hP : ∀ et (g : EdgePerm), P et → P (et.map g)) (hstep : StepOK fams P) :
    ∀ et, (∃ F ∈ fams, F.Has et) → KempeCoclosure P et := by
  let S : List Color → Prop := fun et => ∃ F ∈ fams, F.Has et
  have hex : ∀ et, S et → ∃ n, ∃ F ∈ fams, F.lev = n ∧ F.Has et := by
    rintro et ⟨F, hF, h⟩; exact ⟨F.lev, F, hF, rfl, h⟩
  let rank : List Color → ℕ := fun et => if h : S et then Nat.find (hex et h) else 0
  have rank_le : ∀ et F, F ∈ fams → F.Has et → rank et ≤ F.lev := by
    intro et F hF h
    have hS : S et := ⟨F, hF, h⟩
    simp only [rank, dite_cond_eq_true (eq_true hS)]
    exact Nat.find_min' (hex et hS) ⟨F, hF, rfl, h⟩
  have rank_spec : ∀ et, S et → ∃ F ∈ fams, F.lev = rank et ∧ F.Has et := by
    intro et hS
    simp only [rank, dite_cond_eq_true (eq_true hS)]
    exact Nat.find_spec (hex et hS)
  intro et hS
  refine kempeCoclosure_of_rank_perm (S := S) rank ?_ hS
  intro et hS
  obtain ⟨F, hF, hlev, hHas⟩ := rank_spec et hS
  refine ⟨F.g, fun w hw => ?_⟩
  obtain ⟨et', hm, hcase⟩ := hstep F hF _ hHas w hw
  refine ⟨et', hm, ?_⟩
  rcases hcase with hp | ⟨F', hF', hlt, hH'⟩
  · left
    have := hP _ F.g hp
    rwa [map_inv_map] at this
  · right
    refine ⟨(F.g)⁻¹, ⟨F', hF', hH'⟩, ?_⟩
    calc rank (et'.map ⇑(F.g⁻¹)) ≤ F'.lev := rank_le _ F' hF' hH'
      _ < F.lev := hlt
      _ = rank et := hlev

/-- **With a cover.** If every trace to reduce is good or in some family, all of them are in the co-closure. -/
theorem coclosure_of_cover (fams : List Fam) (P C : List Color → Prop)
    (hP : ∀ et (g : EdgePerm), P et → P (et.map g)) (hstep : StepOK fams P)
    (hcov : ∀ et, C et → P et ∨ ∃ F ∈ fams, F.Has et) :
    ∀ et, C et → KempeCoclosure P et := by
  intro et hC
  rcases hcov et hC with hp | hf
  · intro P' _ hP'
    exact ⟨et, hp, hP'⟩
  · exact coclosure_of_families fams P hP hstep et hf

end FourColor.Sym
