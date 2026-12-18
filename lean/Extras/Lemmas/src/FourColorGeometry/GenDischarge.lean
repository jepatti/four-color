/-
General discharging on planar plain cubic connected hypermaps (the port's maps; dually,
planar triangulations).  No rule list, no configuration data: any transfer of charge
across edges that is antisymmetric (what one side gives the other receives) leaves some
face with positive charge.  This is the reusable engine behind every "light subgraph"
theorem (Wernicke 1904, Franklin 1922, Lebesgue 1940, Kotzig 1955, ...).
-/
import FourColor.Discharge

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm

variable {D : Type*} [Finite D] (G : Hypermap D)

/-- The charge of the face of `x` under a transfer `t` on darts: initial charge
`10 * (6 - arity)` plus what comes in across each of its edges. -/
noncomputable def gcharge (t : D → ℤ) (x : D) : ℤ :=
  60 - 10 * (G.arity x : ℤ) + ((orbitList G.face x).map t).sum

omit [Finite D] in
private theorem sum_map_gcharge (t : D → ℤ) (l : List D) :
    (l.map (G.gcharge t)).sum
      = 60 * (l.length : ℤ) - 10 * (((l.map fun x => orbitList G.face x).flatten).length : ℤ)
        + (((l.map fun x => orbitList G.face x).flatten).map t).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, gcharge, List.flatten_cons, List.length_append,
      List.map_append, List.sum_append, List.length_cons, length_orbitList_face]
    push_cast
    ring

/-- **Total charge is 120** for any transfer whose total over all darts is zero. -/
theorem sum_gcharge_transversal (hG : G.PlanarPlainCubicConnected) (t : D → ℤ)
    (ht : ∀ [Fintype D], ∑ x : D, t x = 0) {r : List D}
    (hs : G.Simple r) (hc : ∀ x : D, G.Fband r x) : (r.map (G.gcharge t)).sum = 120 := by
  classical
  have : Fintype D := Fintype.ofFinite D
  set L : List D := (r.map fun x => orbitList G.face x).flatten with hLdef
  have hnodup : L.Nodup := by
    rw [hLdef, List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl
      exact nodup_orbitList _ _
    · have hs' : r.Pairwise fun x y => ¬ G.CFace x y := hs
      have hdisj : ∀ {a b : D}, ¬ G.CFace a b →
          (orbitList G.face a).Disjoint (orbitList G.face b) := by
        intro a b hab c hc1 hc2
        exact hab ((mem_orbitList.mp hc1).trans (mem_orbitList.mp hc2).symm)
      rw [List.pairwise_map]
      exact hs'.imp hdisj
  have hmem : ∀ x : D, x ∈ L := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hc x
    exact List.mem_flatten.mpr ⟨orbitList G.face y, List.mem_map_of_mem hy,
      mem_orbitList.mpr hxy.symm⟩
  have htf : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (hmem x)
  have hlen : L.length = Nat.card D := by
    rw [← List.toFinset_card_of_nodup hnodup, htf, Finset.card_univ, Nat.card_eq_fintype_card]
  have hsum2 : (L.map t).sum = 0 := by
    rw [← List.sum_toFinset _ hnodup, htf]
    exact ht
  have hrlen : r.length = cycleCount G.face := by
    have : Fintype (Quotient (SameCycle.setoid G.face)) := Fintype.ofFinite _
    have hq : (r.map (Quotient.mk (SameCycle.setoid G.face))).Nodup :=
      G.simple_iff_nodup_map.mp hs
    have hall : ∀ c : Quotient (SameCycle.setoid G.face),
        c ∈ r.map (Quotient.mk (SameCycle.setoid G.face)) := by
      intro c
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      obtain ⟨y, hy, hxy⟩ := hc x
      exact List.mem_map.mpr ⟨y, hy, Quotient.sound hxy.symm⟩
    have : (r.map (Quotient.mk (SameCycle.setoid G.face))).length
        = Nat.card (Quotient (SameCycle.setoid G.face)) := by
      rw [← List.toFinset_card_of_nodup hq,
        Finset.eq_univ_of_forall fun c => List.mem_toFinset.mpr (hall c), Finset.card_univ,
        Nat.card_eq_fintype_card]
    simpa [cycleCount] using this
  have heuler : 6 * cycleCount G.face = Nat.card D + 12 :=
    (cubic_Euler hG.base.base.plain hG.base.base.cubic hG.base.connected).mp hG.planar
  rw [G.sum_map_gcharge t r, ← hLdef, hlen, hrlen, hsum2]
  omega

/-- **General discharging**: if what a dart receives across its edge is the negative of
what the opposite dart receives, some face ends with positive charge. -/
theorem exists_pos_gcharge (hG : G.PlanarPlainCubicConnected) (t : D → ℤ)
    (ht : ∀ x : D, t (G.edge x) = - t x) : ∃ x : D, 0 < G.gcharge t x := by
  classical
  have hz : ∀ [Fintype D], ∑ x : D, t x = 0 := by
    intro _
    have h1 : ∑ x : D, t (G.edge x) = ∑ x : D, t x := Equiv.sum_comp G.edge t
    have h2 : ∑ x : D, t (G.edge x) = - ∑ x : D, t x := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => ht x
    linarith
  refine Classical.byContradiction fun h => ?_
  have h' : ∀ x : D, G.gcharge t x ≤ 0 := fun x => not_lt.mp fun hx => h ⟨x, hx⟩
  obtain ⟨r, hs, hc⟩ := G.exists_face_transversal
  have hle : ∀ l : List D, (l.map (G.gcharge t)).sum ≤ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons]; linarith [h' a]
  have h120 := hle r
  rw [G.sum_gcharge_transversal hG t hz hs hc] at h120
  omega

/-- **General discharging, scaled**: the same with the initial charge multiplied by `k > 0`
(so that transfers such as 5/2 can be written as integers). -/
theorem exists_pos_gcharge_scaled (hG : G.PlanarPlainCubicConnected) (k : ℤ) (hk : 0 < k)
    (t : D → ℤ) (ht : ∀ x : D, t (G.edge x) = - t x) :
    ∃ x : D, 0 < k * (60 - 10 * (G.arity x : ℤ)) + ((orbitList G.face x).map t).sum := by
  classical
  have hz : ∀ (u : D → ℤ), (∀ x, u (G.edge x) = - u x) → ∀ [Fintype D], ∑ x : D, u x = 0 := by
    intro u hu _
    have h1 : ∑ x : D, u (G.edge x) = ∑ x : D, u x := Equiv.sum_comp G.edge u
    have h2 : ∑ x : D, u (G.edge x) = - ∑ x : D, u x := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => hu x
    linarith
  refine Classical.byContradiction fun h => ?_
  have h' : ∀ x : D, k * (60 - 10 * (G.arity x : ℤ)) + ((orbitList G.face x).map t).sum ≤ 0 :=
    fun x => not_lt.mp fun hx => h ⟨x, hx⟩
  obtain ⟨r, hs, hc⟩ := G.exists_face_transversal
  have e1 := G.sum_gcharge_transversal hG t (hz t ht) hs hc
  have e0 := G.sum_gcharge_transversal hG (fun _ => 0) (hz _ (by intro x; simp)) hs hc
  have hlin : ∀ l : List D, k * (l.map (G.gcharge fun _ => 0)).sum
      + ((l.map (G.gcharge t)).sum - (l.map (G.gcharge fun _ => 0)).sum) ≤ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := h' a
      have g0 : G.gcharge (fun _ => 0) a = 60 - 10 * (G.arity a : ℤ) := by simp [gcharge]
      have gt : G.gcharge t a = 60 - 10 * (G.arity a : ℤ) + ((orbitList G.face a).map t).sum := rfl
      rw [g0, gt]
      nlinarith [ih, ha]
  have := hlin r
  rw [e1, e0] at this
  nlinarith

end Hypermap
end FourColor

#print axioms FourColor.Hypermap.exists_pos_gcharge
#print axioms FourColor.Hypermap.exists_pos_gcharge_scaled
