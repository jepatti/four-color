module

public import FCT.Reduce
public import FCT.DelMany

@[expose] public section

/-!
# Reduction with ring faces glued

`CRedF C mu R`: no set of ring vectors as in `RingSet` without a good vector contains one that comes from a coloring of
merged faces. `reduce_F_of`: a coloring of `G` that is constant on faces and proper across edges away from a set `Xd` of kernel darts,
and takes the colors of such a merged coloring on the ring, glues to a coloring of `G`.
-/

set_option linter.unusedSectionVars false

namespace FCT.Dred

/-- Ring vectors that come from a coloring of merged faces: `mu` sends each ring position to
its merged face, and the coloring is proper on the allowed face pairs `R`. -/
def CRedF (C : Conf) (mu : List ℕ) (R : List (ℕ × ℕ)) : Prop :=
  ∀ Λ : List ℕ → Prop, RingSet C.k Λ →
    (∀ v, Λ v → ¬ C.Good v) → ∀ v, Λ v →
      ¬ ∃ col : ℕ → ℕ, (∀ x, col x < 4) ∧ (∀ e ∈ R, col e.1 ≠ col e.2) ∧
        ∀ i < C.k, get v i = col (get mu i)

end FCT.Dred

namespace FCT.Map

open Equiv Function FCT.Dred

universe u

variable {D : Type u} [DecidableEq D] [Finite D]

/-- A coloring with colors `col` of the merged faces glues to a coloring of `G`. -/
theorem reduce_F_of (G : Map D) (C : Conf) (hv : C.valid = true) (hP : G.Planar) (hp : G.Plain)
    (o : Occ C G) {mu : List ℕ} {R : List (ℕ × ℕ)} (hd : CRedF C mu R)
    (Xd : D → Prop) (hXo : ∀ z, G.Outer o.K z → ¬ Xd z) (c : D → Fin 4)
    (hc_f : ∀ u w, ¬ Xd u → ¬ Xd w → G.f.SameCycle u w → c u = c w)
    (hc_e : ∀ z, ¬ Xd z → c (G.e z) ≠ c z) (col : ℕ → ℕ) (c4 : ∀ x, col x < 4)
    (cR : ∀ e ∈ R, col e.1 ≠ col e.2)
    (hmu : ∀ i < C.k, (c (o.φ (C.ring i))).val = col (get mu i)) : G.FourColorable := by
  classical
  have S := C.spec_of_valid hv
  apply reduce_of G C hv hP hp o
  intro Λ hR hall
  by_contra hno
  push Not at hno
  set Pd := G.Outer o.K with hPdef
  have hPe := G.outer_eclosed hp o.K
  let κO : {z // Pd z} → Fin 4 := fun z => c z.val
  have hκO : (G.shrink Pd).Coloring κO := by
    intro z
    refine ⟨?_, ?_⟩
    · have ef : (G.shrink Pd).f z = ⟨frPerm G.f Pd z.val, (frPerm_mem_iff G.f Pd z.val).2 z.2⟩ :=
        Subtype.ext (G.shrink_f Pd _)
      rw [ef]
      show c (frPerm G.f Pd z.val) = c z.val
      obtain ⟨j, -, hj, hPj, -⟩ := isFR_frPerm G.f Pd z.2
      refine hc_f _ _ (hXo _ (hj ▸ hPj)) (hXo _ z.2) ?_
      rw [hj]; exact (sameCycle_iter _ _ _).symm
    · have ee : (G.shrink Pd).e z = ⟨G.e z.val, (hPe z.val).2 z.2⟩ :=
        Subtype.ext (G.shrink_e hp hPe _)
      rw [ee]
      exact hc_e _ (hXo _ z.2)
  have hvO := hall κO hκO
  have ring_val : ∀ i < C.k, get (o.vecL κO) i = (c (o.φ (C.ring i))).val := by
    intro i hik
    have hcut := S.ring_cut i hik
    have hr := S.ring_lt i hik
    have hPr : Pd (o.φ (C.ring i)) := fun h => by
      obtain ⟨y', hy', hin', e⟩ := h.1
      rw [o.inj _ hy' _ hr e, hcut] at hin'
      exact absurd hin' (by simp)
    simp only [Occ.vecL, Dred.get_map_range _ hik]
    rw [liftCol_of κO hPr]
  exact hd Λ hR hno _ hvO ⟨col, c4, cR, fun i hi => by rw [ring_val i hi, hmu i hi]⟩

end FCT.Map
