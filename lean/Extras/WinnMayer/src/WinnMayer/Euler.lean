-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Birkhoff

/-!
# Euler's formula forces a pentagon when every degree is at most six

If every face of a minimal counter-example has arity at most six, some face has
arity exactly five: faces have arity at least five, and a planar cubic map whose
faces are all hexagons would have `6 F = |D|`, against Euler's `6 F = |D| + 12`.
Only Euler's formula and counting are used (no discharging rules).
-/

namespace FourColor.WinnMayer

open FourColor FourColor.Hypermap

variable {D : Type} [Finite D] (G : Hypermap D)

/-- Every finite hypermap has a transversal of its faces (as in the port's `Discharge`). -/
theorem exists_face_transversal' : ∃ r : List D, G.Simple r ∧ ∀ x : D, G.Fband r x := by
  classical
  have : Fintype (Quotient (Equiv.Perm.SameCycle.setoid G.face)) := Fintype.ofFinite _
  refine ⟨(Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid G.face))).toList.map
    Quotient.out, ?_, fun x => ?_⟩
  · rw [G.simple_iff_nodup_map, List.map_map]
    simpa [Function.comp_def, Quotient.out_eq] using Finset.nodup_toList
      (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid G.face)))
  · refine ⟨(Quotient.mk (Equiv.Perm.SameCycle.setoid G.face) x).out, ?_, ?_⟩
    · exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ _))
    · have h := Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid G.face) x))
      exact (h : G.face.SameCycle _ _).symm

/-- Counting darts face by face: for a transversal `r`, `|D|` is the sum of the arities
and `r` has one entry per face. -/
theorem card_eq_sum_arity {r : List D} (hs : G.Simple r) (hc : ∀ x : D, G.Fband r x) :
    (r.map G.arity).sum = Nat.card D ∧ r.length = cycleCount G.face := by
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
  have hsum : L.length = (r.map G.arity).sum := by
    rw [hLdef, List.length_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp [length_orbitList]
    rfl
  refine ⟨hsum ▸ hlen, ?_⟩
  have : Fintype (Quotient (Equiv.Perm.SameCycle.setoid G.face)) := Fintype.ofFinite _
  have hq : (r.map (Quotient.mk (Equiv.Perm.SameCycle.setoid G.face))).Nodup :=
    G.simple_iff_nodup_map.mp hs
  have hall : ∀ c : Quotient (Equiv.Perm.SameCycle.setoid G.face),
      c ∈ r.map (Quotient.mk (Equiv.Perm.SameCycle.setoid G.face)) := by
    intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨y, hy, hxy⟩ := hc x
    exact List.mem_map.mpr ⟨y, hy, Quotient.sound hxy.symm⟩
  have h2 : (r.map (Quotient.mk (Equiv.Perm.SameCycle.setoid G.face))).length
      = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.face)) := by
    rw [← List.toFinset_card_of_nodup hq,
      Finset.eq_univ_of_forall fun c => List.mem_toFinset.mpr (hall c), Finset.card_univ,
      Nat.card_eq_fintype_card]
  simpa [cycleCount] using h2

/-- **If every degree is at most six, a minimal counter-example has a pentagon.** -/
theorem exists_arity_five {G : Hypermap D} (hmin : G.MinimalCounterExample)
    (hmax : ∀ y, G.arity y ≤ 6) : ∃ x, G.arity x = 5 := by
  by_contra hno
  push Not at hno
  have h6 : ∀ y, G.arity y = 6 := fun y => by
    have := hmin.pentagonal y; have := hmax y; have := hno y; omega
  obtain ⟨r, hs, hc⟩ := exists_face_transversal' G
  obtain ⟨hsum, hlen⟩ := card_eq_sum_arity G hs hc
  have hmap : r.map G.arity = r.map fun _ => 6 := List.map_congr_left fun y _ => h6 y
  rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul, hlen] at hsum
  have heuler : 6 * cycleCount G.face = Nat.card D + 12 :=
    (cubic_Euler hmin.plain hmin.cubic hmin.connected).mp hmin.planar
  omega

end FourColor.WinnMayer
