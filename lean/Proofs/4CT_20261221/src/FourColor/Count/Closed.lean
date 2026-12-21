-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Count.Step

/-!
# Count-closed trace sets

* `CountClosed P`: some `N : List Color → ℕ` has support exactly `P`, is invariant under edge
  permutations, and is a sum of indicator functions of chromogram match sets.
* `CountCoclosure P et`: every count-closed set containing `et` meets `P`.
* `Kempe_count`: the ring traces of a configuration-like map are count-closed (the counting
  strengthening of the port's `Kempe_map`), with `N` the number of colorings per trace.
* `CountClosed.kempeClosed`, `KempeCoclosure.countCoclosure`: the new notion sits between.
-/

namespace FourColor
namespace Count

open Color Hypermap

universe u

/-- A set of traces is count-closed. -/
def CountClosed (P : List Color → Prop) : Prop :=
  ∃ N : List Color → ℕ, (∀ et, P et ↔ 0 < N et) ∧ (∀ (g : EdgePerm) et, N (et.map g) = N et) ∧
    Rep N

/-- Every count-closed set containing `et` meets `P`. -/
def CountCoclosure (P : List Color → Prop) (et : List Color) : Prop :=
  ∀ P', CountClosed P' → P' et → ∃ et', P et' ∧ P' et'

theorem exists_of_sum_pos {α : Type*} (l : List α) (f : α → ℕ) (h : 0 < (l.map f).sum) :
    ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : 0 < f a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · simp only [List.map_cons, List.sum_cons] at h
      obtain ⟨x, hx, hfx⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem le_sum_of_mem' {α : Type*} {l : List α} (f : α → ℕ) {x : α} (hx : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hx; omega

theorem CountClosed.kempeClosed {P : List Color → Prop} (h : CountClosed P) : KempeClosed P := by
  obtain ⟨N, hP, hsym, ws, hws⟩ := h
  intro et het
  refine ⟨fun g => (hP _).mpr (by rw [hsym]; exact (hP _).mp het), ?_⟩
  have hpos := (hP et).mp het
  rw [hws] at hpos
  obtain ⟨w, hw, hwpos⟩ := exists_of_sum_pos _ _ hpos
  have hm : matchg [] et w = true := by
    cases h : matchg [] et w
    · simp [h, ind] at hwpos
    · rfl
  refine ⟨w, hm, fun et' het' => (hP et').mpr ?_⟩
  rw [hws]
  have := le_sum_of_mem' (fun w => ind (matchg [] et' w)) hw
  simp only [het', ind, if_true] at this
  unfold ind
  omega

theorem KempeCoclosure.countCoclosure {P : List Color → Prop} {et : List Color}
    (h : KempeCoclosure P et) : CountCoclosure P et :=
  fun P' hP' het => h P' hP'.kempeClosed het

theorem edgePerm_inv (g : EdgePerm) : ∃ h : EdgePerm, ∀ c, h (g c) = c ∧ g (h c) = c := by
  revert g; decide

section
variable {D : Type u} [Fintype D] [DecidableEq D]

theorem cntT_map (G : Hypermap D) (r : List D) (g : EdgePerm) (et : List Color) :
    cntT G r (et.map g) = cntT G r et := by
  obtain ⟨h, hh⟩ := edgePerm_inv g
  let e : (D → Color) ≃ (D → Color) :=
    ⟨fun k => (g : Color → Color) ∘ k, fun k => (h : Color → Color) ∘ k,
      fun k => funext fun x => (hh (k x)).1, fun k => funext fun x => (hh (k x)).2⟩
  unfold cntT
  rw [← Fintype.sum_equiv e (fun k => if G.Coloring ((g : Color → Color) ∘ k) ∧
      trace (r.map ((g : Color → Color) ∘ k)) = et.map g then 1 else 0) _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : G.Coloring ((g : Color → Color) ∘ k) ↔ G.Coloring k := by
    constructor
    · intro hk
      have := hk.comp (EdgePerm.apply_injective h)
      simpa [Function.comp_def, (hh _).1] using this
    · intro hk; exact hk.comp (EdgePerm.apply_injective g)
  have ht : trace (r.map ((g : Color → Color) ∘ k)) = et.map g ↔ trace (r.map k) = et := by
    rw [← List.map_map, trace_map]
    exact (List.map_injective_iff.mpr (EdgePerm.apply_injective g)).eq_iff
  simp only [hc, ht]

theorem ringTrace_iff_cntT_pos (G : Hypermap D) (r : List D) (et : List Color) :
    G.RingTrace r et ↔ 0 < cntT G r et := by
  unfold cntT RingTrace
  rw [Finset.sum_pos_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, Finset.mem_univ _, by simp [hk]⟩
  · rintro ⟨k, -, hpos⟩
    by_cases h : G.Coloring k ∧ trace (r.map k) = et
    · exact ⟨k, h.1, h.2.symm⟩
    · simp [h] at hpos

/-- **Kempe closure, counting form.**  The ring traces of a planar plain quasicubic hypermap
whose ring is a duplicate-free node cycle are count-closed: the number of colorings with a
given trace is invariant under edge permutations and is a sum of indicators of chromogram
match sets. -/
theorem Kempe_count (G : Hypermap D) (r : List D) (geo : G.UcyclePlanarPlainQuasicubic r) :
    CountClosed (G.RingTrace r) :=
  ⟨cntT G r, ringTrace_iff_cntT_pos G r, fun g et => cntT_map G r g et,
    rep_of_card_le (Nat.card D) D G r le_rfl geo⟩

end

end Count
end FourColor
