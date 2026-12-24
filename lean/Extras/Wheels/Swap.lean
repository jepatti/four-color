module

public import Wheels.Auto

@[expose] public section

/-!
# Two hexagons can become two pentagons

If the ring words of a wheel with two neighboring hexagons lead to words that extend, then so do those of the wheel in which these two
hexagons are two pentagons (`leads_swap`). The two hexagons have two more ring faces; they are put in so that two neighboring color sums
agree, and `Traces.leads_cut` takes them out again.
-/

namespace Wheels

open Fam Fam.Color

theorem edges_append (a b : List ℕ) : edges (a ++ b) = edges a ++ edges b := List.map_append

/-- a coloring for two hexagons, with the same color at the first two ring faces of their own, is one for two pentagons -/
theorem fits_swap {h y w v q : Color} {db : List ℕ} {zb : List Color} : ∀ {da : List ℕ} {p c : Color} {za : List Color}, za.length = da.sum →
    Fits h (da ++ 2 :: 2 :: db) p c (za ++ y :: w :: y :: v :: zb) q → Fits h (da ++ 1 :: 1 :: db) p c (za ++ y :: v :: zb) q
  | [], p, c, za, hl, H => by
    obtain rfl := List.length_eq_zero_iff.1 hl
    obtain ⟨s, a1, a2, a3, a4, -, t, b1, b2, b3, b4, -, H⟩ := H
    change ∀ x ∈ [y, w], s ≠ x at a4
    change ∀ x ∈ [y, v], t ≠ x at b4
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at a4 b4
    exact ⟨s, a1, a2, a3, by simpa using a4.1, by simp, t, b1, b2, b4.1, by simpa using b4.2, by simp, H⟩
  | k :: da, p, c, za, hl, H => by
    obtain ⟨s, a1, a2, a3, a4, -, H⟩ := H
    have hk : k ≤ za.length := by simp at hl; omega
    have hl' : (za.drop k).length = da.sum := by simp at hl ⊢; omega
    rw [List.take_append_of_le_length hk] at a4
    refine ⟨s, a1, a2, a3, by rwa [List.take_append_of_le_length hk], by simp; omega, ?_⟩
    rw [List.append_eq, List.drop_append_of_le_length hk] at H ⊢
    obtain _ | k := k
    · obtain _ | ⟨x, za⟩ := za
      · exact fits_swap hl' (by simpa using H)
      · exact fits_swap hl' (by simpa using H)
    · have e : ∀ r, (za ++ r).getD k 0 = za.getD k 0 := fun r => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < za.length by omega)]
      simp only [Nat.add_sub_cancel, e] at H ⊢
      exact fits_swap hl' H

/-- renaming the colors -/
theorem Fits.map {h : Color} (g : Ren) : ∀ {ds : List ℕ} {p c : Color} {z : List Color} {q : Color}, Fits h ds p c z q →
    Fits (g h) ds (g p) (g c) (z.map g) (g q)
  | [], _, _, _, _, ⟨h1, h2⟩ => ⟨by rw [h1]; rfl, by rw [h2]⟩
  | k :: ds, p, c, z, q, ⟨s, a1, a2, a3, a4, a5, a6⟩ => by
    have inj : ∀ {x y : Color}, x ≠ y → g x ≠ g y := fun h e => h (Ren.apply_injective g e)
    refine ⟨g s, inj a1, inj a2, inj a3, fun x hx => ?_, by simpa using a5, ?_⟩
    · rw [← List.map_take] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact inj (a4 y hy)
    · have := Fits.map g a6
      rw [List.map_drop] at this
      convert this using 1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases z[k - 1]? <;> simp

theorem fits_length {h : Color} : ∀ {ds : List ℕ} {p c : Color} {z : List Color} {q : Color}, Fits h ds p c z q → z.length = ds.sum
  | [], _, _, _, _, ⟨h1, _⟩ => by simp [h1]
  | k :: ds, p, c, z, q, ⟨s, _, _, _, _, a5, a6⟩ => by have := fits_length a6; simp at this ⊢; omega

theorem steps_length (c : Color) (l : List Color) : (steps c l).length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => simp [steps, ih]

/-- **Two pentagons in place of two hexagons.** `y` is the color of the ring face between the two pentagons. -/
theorem leads_swap {a b : List ℕ} {c y : Color} {za zb : List Color} (ha : za.length = (edges a).sum) (hy : za.getLastD c ≠ y)
    (h : Leads (Traces (Ext (a ++ 6 :: 6 :: b))) (trace (c :: (za ++ y :: za.getLastD c :: y :: zb)))) :
    Leads (Traces (Ext (a ++ 5 :: 5 :: b))) (trace (c :: (za ++ y :: zb))) := by
  have split : ∀ (c : Color) (za : List Color) (y w : Color) (m : List Color), steps c (za ++ y :: w :: y :: m) =
      steps c (za ++ [y]) ++ (w + y) :: (w + y) :: steps y m := fun c za y w m => by
    rw [steps_append, steps, steps, add_comm y w]
  have hlen : ∀ c za y, za.length = (edges a).sum → (steps c (za ++ [y])).length = (edges a).sum + 1 := fun c za y h => by
    simp [h]
  generalize za.getLastD c = w at *
  simp only [trace_cons, List.append_assoc, List.cons_append] at h ⊢
  rw [split] at h
  rw [steps_append]
  rw [← Traces.leads_iff] at h ⊢
  refine Traces.leads_cut ?_ (fun e => hy (add_eq_zero_iff.1 e)) (hlen c za y ha) h
  rintro t ht ⟨g, l, hl, rfl⟩
  -- the word is long enough to have all three ring faces
  obtain ⟨h0, p, hp, hF⟩ := hl
  have hz := (fits_length hF)
  obtain ⟨xa, xr, rfl, hxa⟩ : ∃ xa xr, l = xa ++ xr ∧ xa.length = (edges a).sum :=
    ⟨_, _, (List.take_append_drop (edges a).sum l).symm, by simp [edges] at hz ⊢; omega⟩
  obtain _ | ⟨y1, _ | ⟨w1, _ | ⟨y3, xb⟩⟩⟩ := xr
  iterate 3 (exfalso; simp [edges] at hz hxa; omega)
  obtain rfl : y1 = y3 := by
    obtain ⟨a', e, b', h1, h2, -⟩ := ht
    rw [trace_cons, List.append_assoc, List.cons_append, List.cons_append, List.cons_append, steps_append, steps, steps, List.map_append] at h1
    obtain ⟨-, h3⟩ := List.append_inj h1 (by rw [List.length_map, hlen _ _ _ hxa, h2])
    simp only [List.map_cons, List.cons.injEq] at h3
    have := Ren.apply_injective g (h3.1.trans h3.2.1.symm)
    rw [add_comm y1] at this
    exact add_left_cancel this
  refine ⟨g, xa ++ y1 :: xb, ⟨h0, p, hp, ?_⟩, ?_⟩
  · rw [edges_append] at hF ⊢
    have := fits_swap (y := y1) (w := w1) (v := (xb ++ [c0]).head (by simp)) (zb := (xb ++ [c0]).tail) (da := edges a) (db := edges b) hxa
      (by rw [List.cons_head_tail]; simpa [edges] using hF)
    rw [List.cons_head_tail] at this
    simpa [edges] using this
  · simp only [trace_cons, List.append_assoc, List.cons_append]
    rw [split, steps_append c0 y1 xa (xb ++ [c0]), List.map_append, List.map_cons, List.map_cons, ← hlen c0 xa y1 hxa, ← List.length_map (f := g), Traces.cut2_twin,
      List.map_append]

end Wheels
