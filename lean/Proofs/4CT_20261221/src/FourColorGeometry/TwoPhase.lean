import FourColor.Discharge
import FourColorGeometry.HallDischarge

/-!
# A second discharging phase via Hall's theorem, in the port's terms

After the port's rules (`dscore`), the faces of a planar plain cubic connected hypermap carry total charge 120
(`sum_dscore_transversal`). Phase 2: each face of charge `+1` hands its unit to one neighbouring face of negative
charge. If every positive face has charge exactly 1 and Hall's condition holds for the chosen option sets, the
units can be moved so that every face ends at charge `≤ 0`; that contradicts the total of 120.

Faces are the cycles of `G.face`, i.e. the type `Q = Quotient (SameCycle.setoid G.face)`.
-/

namespace FourColor.Hypermap

open Finset

variable {D : Type*} [Finite D] (G : Hypermap D)

/-- the faces of `G` -/
abbrev Face := Quotient (Equiv.Perm.SameCycle.setoid G.face)

/-- the phase-1 charge of a face -/
noncomputable def fscore : G.Face → ℤ :=
  Quotient.lift G.dscore fun _ _ h => G.dscore_cface (h : G.face.SameCycle _ _)

@[simp] theorem fscore_mk (x : D) : G.fscore (Quotient.mk _ x) = G.dscore x := rfl

/-- the total charge, summed over the faces, is 120 -/
theorem sum_fscore (hG : G.PlanarPlainCubicConnected) [Fintype G.Face] :
    ∑ q : G.Face, G.fscore q = 120 := by
  classical
  let r : List D := (Finset.univ : Finset G.Face).toList.map Quotient.out
  have hs : G.Simple r := by
    rw [G.simple_iff_nodup_map, List.map_map]
    simpa [r, Function.comp_def, Quotient.out_eq] using Finset.nodup_toList (Finset.univ : Finset G.Face)
  have hc : ∀ x : D, G.Fband r x := by
    intro x
    refine ⟨(Quotient.mk (Equiv.Perm.SameCycle.setoid G.face) x).out, ?_, ?_⟩
    · exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ _))
    · have h := Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid G.face) x))
      exact (h : G.face.SameCycle _ _).symm
  have h120 := G.sum_dscore_transversal hG hs hc
  rw [← h120]
  simp only [r, List.map_map]
  rw [Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

/-- moving units preserves the total -/
theorem sum_after {V : Type*} [Fintype V] [DecidableEq V] (c : V → ℤ) (S : Finset V) (f : V → V) :
    ∑ v, after c S f v = ∑ v, c v := by
  classical
  simp only [after, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ v : V, (if v ∈ S then (1 : ℤ) else 0) = S.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
  have h2 : ∑ v : V, ((S.filter fun s => f s = v).card : ℤ) = S.card := by
    rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [h1, h2]; ring

/-- **Two-phase unavoidability, abstract form.** If after the port's rules every positive face is exactly `+1`,
its options are negative faces, and Hall's condition holds, the hypermap is not planar plain cubic connected. -/
theorem false_of_hall (hG : G.PlanarPlainCubicConnected) [Fintype G.Face] [DecidableEq G.Face]
    (opt : G.Face → Finset G.Face)
    (hone : ∀ q, 0 < G.fscore q → G.fscore q = 1)
    (hneg : ∀ q, 0 < G.fscore q → ∀ r ∈ opt q, G.fscore r < 0)
    (hall : ∀ T ⊆ univ.filter (fun q => 0 < G.fscore q),
      T.card ≤ ∑ r ∈ T.biUnion opt, deficit G.fscore (fun _ => 0) r) : False := by
  classical
  let S := univ.filter fun q => 0 < G.fscore q
  obtain ⟨f, -, hf⟩ := hall_discharge G.fscore (fun _ => 0) S opt
    (fun s hs => by simp only [S, mem_filter] at hs; simp [hone s hs.2])
    (fun v hv => by simp only [S, mem_filter, not_and, not_lt] at hv; exact hv (mem_univ _))
    (fun s hs r hr hrS => by
      simp only [S, mem_filter] at hs hrS
      exact absurd (hneg s hs.2 r hr) (not_lt.2 hrS.2.le))
    hall
  have := sum_after G.fscore S f
  rw [G.sum_fscore hG] at this
  have hle : ∑ v, after G.fscore S f v ≤ ∑ _v : G.Face, (0 : ℤ) := Finset.sum_le_sum fun v _ => hf v
  simp at hle; omega

end FourColor.Hypermap
