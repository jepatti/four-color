module

public import FCT.Contract

@[expose] public section

/-!
# Gluing a remainder coloring with a kernel coloring

Let `K` be a set of darts closed under `n` (a set of nodes of a plain map `G`: the kernel of a
configuration). A dart is *inner* if its edge has both ends in `K`. The *remainder* `O` is `G`
with the inner edges removed (`shrink`): the kernel shrinks to one node per component, the other
faces just lose their inner darts.

`glue`: a coloring of `O` and a coloring `κK` of the inner darts (proper across inner edges,
constant along faces inside the kernel) that agree on the kernel ends of the cut edges give a
coloring of `G`. The proof is a case split on where a dart and the next dart of its face lie;
a face that enters the kernel leaves it again at a cut dart, and `κK` is constant on the way.
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function

universe u

namespace Map

variable {D : Type u} [DecidableEq D] [Finite D] (M : Map D)

/-- Darts whose edge has both ends in `K`. -/
def Inner (K : D → Prop) (z : D) : Prop := K z ∧ K (M.e z)

/-- Darts kept in the remainder. -/
def Outer (K : D → Prop) (z : D) : Prop := ¬ M.Inner K z

theorem outer_eclosed (hp : M.Plain) (K : D → Prop) : M.EClosed (M.Outer K) := by
  intro z; unfold Outer Inner; rw [(hp z).1]; tauto

/-- `n`-closed sets of darts (unions of nodes). -/
def NClosed (K : D → Prop) : Prop := ∀ z, K (M.n z) ↔ K z

theorem f_eq_n_inv_e (hp : M.Plain) (z : D) : M.f z = M.n.symm (M.e z) := by
  apply M.n.injective
  have := M.nfe (M.e z)
  rw [(hp z).1] at this
  rw [this]; simp

theorem nclosed_symm {K : D → Prop} (hK : M.NClosed K) (z : D) : K (M.n.symm z) ↔ K z := by
  rw [← hK]; simp

/-- The face step out of an inner dart stays in the kernel. -/
theorem mem_f_of_inner (hp : M.Plain) {K : D → Prop} (hK : M.NClosed K) {z : D}
    (hz : M.Inner K z) : K (M.f z) := by
  rw [M.f_eq_n_inv_e hp, M.nclosed_symm hK]; exact hz.2

/-- A coloring of the shrunk map, read on the original darts. -/
noncomputable def liftCol {P : D → Prop} (κ : {z // P z} → Fin 4) (z : D) : Fin 4 :=
  by classical exact if h : P z then κ ⟨z, h⟩ else 0

theorem liftCol_of {P : D → Prop} (κ : {z // P z} → Fin 4) {z : D} (h : P z) :
    liftCol κ z = κ ⟨z, h⟩ := by
  unfold liftCol; simp [h]

theorem coloring_shrink (hp : M.Plain) {P : D → Prop} (hP : M.EClosed P)
    {κ : {z // P z} → Fin 4} (hκ : (M.shrink P).Coloring κ) {z : D} (hz : P z) :
    liftCol κ (frPerm M.f P z) = liftCol κ z ∧ liftCol κ (M.e z) ≠ liftCol κ z := by
  have h1 := (hκ ⟨z, hz⟩).1
  have h2 := (hκ ⟨z, hz⟩).2
  have ef : (M.shrink P).f ⟨z, hz⟩ = ⟨frPerm M.f P z, (frPerm_mem_iff M.f P z).2 hz⟩ :=
    Subtype.ext (M.shrink_f P _)
  have ee : (M.shrink P).e ⟨z, hz⟩ = ⟨M.e z, (hP z).2 hz⟩ := Subtype.ext (M.shrink_e hp hP _)
  rw [ef] at h1; rw [ee] at h2
  rw [liftCol_of κ hz, liftCol_of κ ((frPerm_mem_iff M.f P z).2 hz), liftCol_of κ ((hP z).2 hz)]
  exact ⟨h1, h2⟩

/-- **Gluing.** -/
theorem glue (hp : M.Plain) {K : D → Prop} (hK : M.NClosed K)
    {κO : {z // M.Outer K z} → Fin 4} (hO : (M.shrink (M.Outer K)).Coloring κO)
    (κK : D → Fin 4)
    (hE : ∀ z, M.Inner K z → κK (M.e z) ≠ κK z)
    (hF : ∀ z, M.Inner K z → κK (M.f z) = κK z)
    (hA : ∀ s, K s → ¬ K (M.e s) → liftCol κO s = κK s) :
    M.FourColorable := by
  classical
  have hPc := M.outer_eclosed hp K
  set κ : D → Fin 4 := fun z => if M.Inner K z then κK z else liftCol κO z with hκdef
  have kin : ∀ z, M.Inner K z → κ z = κK z := fun z h => ite_eq_left h
  have kout : ∀ z, ¬ M.Inner K z → κ z = liftCol κO z := fun z h => ite_eq_right h
  -- agreement on all kept kernel darts
  have hA' : ∀ s, K s → ¬ M.Inner K s → liftCol κO s = κK s :=
    fun s hs hn => hA s hs (fun h => hn ⟨hs, h⟩)
  refine ⟨κ, fun z => ⟨?_, ?_⟩⟩
  · -- faces
    by_cases hz : M.Inner K z
    · have hfK := M.mem_f_of_inner hp hK hz
      by_cases hfz : M.Inner K (M.f z)
      · rw [kin _ hfz, kin _ hz, hF z hz]
      · rw [kout _ hfz, kin _ hz, hA' _ hfK hfz, hF z hz]
    · by_cases hfz : M.Inner K (M.f z)
      · -- the face enters the kernel at `f z` and leaves at the first return
        obtain ⟨j, hj, hjz, hkeep, hI⟩ := isFR_frPerm M.f (M.Outer K) (x := z) hz
        have hc := (M.coloring_shrink hp hPc hO hz).1
        rw [hjz] at hkeep
        rw [kin _ hfz, kout _ hz, ← hc, hjz]
        -- all darts strictly between are inner, and `κK` is constant along them
        have walk : ∀ i, 1 ≤ i → i < j → M.Inner K ((⇑M.f)^[i] z) ∧
            κK ((⇑M.f)^[i] z) = κK (M.f z) := by
          intro i h1 h2
          induction i with
          | zero => omega
          | succ i ih =>
            refine ⟨not_not.1 (hI (i + 1) (by omega) h2), ?_⟩
            rcases Nat.eq_zero_or_pos i with rfl | hi
            · rfl
            · obtain ⟨hin, hk⟩ := ih hi (by omega)
              rw [iterate_succ_apply', hF _ hin, hk]
        have hj2 : 2 ≤ j := by
          by_contra h
          have : j = 1 := by omega
          subst this; exact hkeep hfz
        obtain ⟨hin, hk⟩ := walk (j - 1) (by omega) (by omega)
        have e1 : (⇑M.f)^[j] z = M.f ((⇑M.f)^[j - 1] z) := by
          rw [← iterate_succ_apply' (f := M.f), show (j - 1).succ = j by omega]
        rw [e1, hA' _ (M.mem_f_of_inner hp hK hin) (by rw [← e1]; exact hkeep), hF _ hin, hk]
      · rw [kout _ hfz, kout _ hz]
        have := (M.coloring_shrink hp hPc hO hz).1
        rwa [frPerm_eq_of_mem M.f _ hz hfz] at this
  · -- edges
    by_cases hz : M.Inner K z
    · have hez : M.Inner K (M.e z) := ⟨hz.2, by rw [(hp z).1]; exact hz.1⟩
      rw [kin _ hz, kin _ hez]; exact hE z hz
    · have hez : ¬ M.Inner K (M.e z) := fun h =>
        hz ⟨by have := h.2; rwa [(hp z).1] at this, h.1⟩
      rw [kout _ hz, kout _ hez]
      exact (M.coloring_shrink hp hPc hO hz).2

end Map

end FCT
