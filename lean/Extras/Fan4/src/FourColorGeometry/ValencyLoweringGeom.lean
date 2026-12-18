import FourColor.Coloring
import FourColorGeometry.ValencyLowering

/-!
# Valency lowering: the coloring-restriction step ("Step 0") for hypermaps

General statement for any two hypermaps `G` (the patch `K`) and `G'` (the lowered
patch `K'`), linked by a dart map `σ : D' → D` sending each face of `G'` into one
face of `G` ("σ is a face section").  Ring of `K`: `x :: y :: z :: rest`, where `y`
lies in the deleted ring face.

* m1: the ring of `K'` corresponds to `x :: z :: rest`; every edge of `G'` comes from
  an edge of `G`, except the new edge between the faces of `x` and `z`.
* m2: the faces of `x` and `z` are merged; the ring of `K'` corresponds to `x :: rest`.

Under these hypotheses every coloring of `G` whose ring trace lies in the
domain (`Dom1` / `Dom2`) restricts to a coloring of `G'` with the projected trace.
Combined with `dreducible_lower1/2` this gives valency lowering for any pair of
hypermaps with such a σ.
-/

namespace FourColor
namespace ValencyLowering

open Color Hypermap

private theorem add_self' (c : Color) : c + c = 0 := by cases c <;> decide

variable {D D' : Type*} (G : Hypermap D) (G' : Hypermap D') (σ : D' → D)

private theorem map_of_forall₂ {k : D → Color} (hk : G.Coloring k) :
    ∀ {r' : List D'} {r : List D}, List.Forall₂ (fun u' u => G.CFace (σ u') u) r' r →
      r'.map (k ∘ σ) = r.map k
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h t => by
    simp only [List.map_cons, Function.comp_apply]
    rw [hk.cface h, map_of_forall₂ hk t]

/-- Trace identity behind m1: deleting the middle color sums two trace entries. -/
theorem trace_m1 (a b c : Color) (l : List Color) :
    trace (a :: c :: l) = proj1 (trace (a :: b :: c :: l)) := by
  simp only [trace, completeTrace, partialTrace, pairmap, proj1, List.cons_append,
    List.sum_cons]
  have h : a + b + (b + c) = a + c := by
    rw [add_assoc, ← add_assoc b, add_self', zero_add]
  rw [h, ← add_assoc, h]

/-- Trace identity behind m2: merging two equal colors around a deleted one removes
two equal trace entries. -/
theorem trace_m2 (a b : Color) (l : List Color) :
    trace (a :: l) = proj2 (trace (a :: b :: a :: l)) := by
  cases l with
  | nil => cases a <;> cases b <;> rfl
  | cons d l =>
    simp only [trace, completeTrace, partialTrace, pairmap, proj2, List.cons_append,
      List.sum_cons]
    rw [show a + b + (b + a + ((a + d) + (pairmap (· + ·) d l).sum))
        = (a + d) + (pairmap (· + ·) d l).sum by
      rw [← add_assoc, add_assoc a b, ← add_assoc b b, add_self', zero_add, add_self',
        zero_add]]

/-- **Step 0 for m1.** -/
theorem ringTrace_lower1 {x y z : D} {rest : List D} {r' : List D'}
    (hf : ∀ u', G.CFace (σ u') (σ (G'.face u')))
    (he : ∀ u', (∃ e, G.CFace (σ u') e ∧ G.CFace (G.edge e) (σ (G'.edge u'))) ∨
      (G.CFace (σ u') x ∧ G.CFace (σ (G'.edge u')) z) ∨
      (G.CFace (σ u') z ∧ G.CFace (σ (G'.edge u')) x))
    (hr : List.Forall₂ (fun u' u => G.CFace (σ u') u) r' (x :: z :: rest))
    (et : List Color) (hdom : Dom1 et) (htr : G.RingTrace (x :: y :: z :: rest) et) :
    G'.RingTrace r' (proj1 et) := by
  obtain ⟨k, hk, rfl⟩ := htr
  have hxz : k x ≠ k z := by
    obtain ⟨a, b, t, h, -, -, hab⟩ := hdom
    simp only [List.map_cons, trace, completeTrace, partialTrace, pairmap,
      List.cons_append, List.cons.injEq] at h
    intro hxz
    apply hab
    rw [← h.1, ← h.2.1, hxz, add_comm]
  refine ⟨k ∘ σ, ⟨fun u' => ?_, fun u' => ?_⟩, ?_⟩
  · simp only [Function.comp_apply]
    rcases he u' with ⟨e, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hk.cface h2, hk.cface h1]; exact hk.edge e
    · rw [hk.cface h1, hk.cface h2]; exact fun h => hxz h.symm
    · rw [hk.cface h1, hk.cface h2]; exact hxz
  · exact (hk.cface (hf u')).symm
  · rw [map_of_forall₂ G σ hk hr]
    simpa using (trace_m1 (k x) (k y) (k z) (rest.map k)).symm

/-- **Step 0 for m2.**  `Sm u w`: `u`, `w` in one face, or in the two merged faces. -/
theorem ringTrace_lower2 {x y z : D} {rest : List D} {r' : List D'}
    (hf : ∀ u', G.CFace (σ u') (σ (G'.face u')) ∨
      (G.CFace (σ u') x ∧ G.CFace (σ (G'.face u')) z) ∨
      (G.CFace (σ u') z ∧ G.CFace (σ (G'.face u')) x))
    (he : ∀ u', ∃ e, (G.CFace (σ u') e ∨ (G.CFace (σ u') x ∧ G.CFace e z) ∨
        (G.CFace (σ u') z ∧ G.CFace e x)) ∧
      (G.CFace (G.edge e) (σ (G'.edge u')) ∨ (G.CFace (G.edge e) x ∧ G.CFace (σ (G'.edge u')) z) ∨
        (G.CFace (G.edge e) z ∧ G.CFace (σ (G'.edge u')) x)))
    (hr : List.Forall₂ (fun u' u => G.CFace (σ u') u) r' (x :: rest))
    (et : List Color) (hdom : Dom2 et) (htr : G.RingTrace (x :: y :: z :: rest) et) :
    G'.RingTrace r' (proj2 et) := by
  obtain ⟨k, hk, rfl⟩ := htr
  have hxz : k x = k z := by
    obtain ⟨a, t, h, -⟩ := hdom
    simp only [List.map_cons, trace, completeTrace, partialTrace, pairmap,
      List.cons_append, List.cons.injEq] at h
    have h2 : k x + k y = k y + k z := h.1.trans h.2.1.symm
    have := congrArg (· + k y) h2
    simp only [add_assoc, add_self', add_zero, add_comm (k y) (k z)] at this
    exact this
  have sm : ∀ u w, (G.CFace u w ∨ (G.CFace u x ∧ G.CFace w z) ∨ (G.CFace u z ∧ G.CFace w x)) →
      k u = k w := by
    rintro u w (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hk.cface h
    · rw [hk.cface h1, hk.cface h2, hxz]
    · rw [hk.cface h1, hk.cface h2, hxz]
  refine ⟨k ∘ σ, ⟨fun u' => ?_, fun u' => ?_⟩, ?_⟩
  · simp only [Function.comp_apply]
    obtain ⟨e, h1, h2⟩ := he u'
    rw [sm _ _ h1, ← sm _ _ h2]; exact hk.edge e
  · exact (sm _ _ (hf u')).symm
  · rw [map_of_forall₂ G σ hk hr]
    simp only [List.map_cons]
    rw [← hxz]
    exact (trace_m2 (k x) (k y) (rest.map k)).symm

/-- **Valency lowering m1 for hypermaps.**  If `G` is D-reducible on its ring
`x :: y :: z :: rest` (every candidate trace in the Kempe co-closure of its ring traces)
and `σ` satisfies the m1 hypotheses, then `G'` is D-reducible on `r'`. -/
theorem dreducible_lower1_map {x y z : D} {rest : List D} {r' : List D'} {n : ℕ}
    (hf : ∀ u', G.CFace (σ u') (σ (G'.face u')))
    (he : ∀ u', (∃ e, G.CFace (σ u') e ∧ G.CFace (G.edge e) (σ (G'.edge u'))) ∨
      (G.CFace (σ u') x ∧ G.CFace (σ (G'.edge u')) z) ∨
      (G.CFace (σ u') z ∧ G.CFace (σ (G'.edge u')) x))
    (hr : List.Forall₂ (fun u' u => G.CFace (σ u') u) r' (x :: z :: rest))
    (hK : ∀ κ, AllTr (n + 1) κ → KempeCoclosure (G.RingTrace (x :: y :: z :: rest)) κ) :
    ∀ μ, AllTr n μ → 0 < n → KempeCoclosure (G'.RingTrace r') μ :=
  dreducible_lower1 (fun et hd ht => ringTrace_lower1 G G' σ hf he hr et hd ht) hK

/-- **Valency lowering m2 for hypermaps.** -/
theorem dreducible_lower2_map {x y z : D} {rest : List D} {r' : List D'} {n : ℕ}
    (hf : ∀ u', G.CFace (σ u') (σ (G'.face u')) ∨
      (G.CFace (σ u') x ∧ G.CFace (σ (G'.face u')) z) ∨
      (G.CFace (σ u') z ∧ G.CFace (σ (G'.face u')) x))
    (he : ∀ u', ∃ e, (G.CFace (σ u') e ∨ (G.CFace (σ u') x ∧ G.CFace e z) ∨
        (G.CFace (σ u') z ∧ G.CFace e x)) ∧
      (G.CFace (G.edge e) (σ (G'.edge u')) ∨ (G.CFace (G.edge e) x ∧ G.CFace (σ (G'.edge u')) z) ∨
        (G.CFace (G.edge e) z ∧ G.CFace (σ (G'.edge u')) x)))
    (hr : List.Forall₂ (fun u' u => G.CFace (σ u') u) r' (x :: rest))
    (hK : ∀ κ, AllTr (n + 2) κ → KempeCoclosure (G.RingTrace (x :: y :: z :: rest)) κ) :
    ∀ μ, AllTr n μ → KempeCoclosure (G'.RingTrace r') μ :=
  dreducible_lower2 (fun et hd ht => ringTrace_lower2 G G' σ hf he hr et hd ht) hK

end ValencyLowering
end FourColor
