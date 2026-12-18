import FourColorGeometry.Fan.FaceColor

/-! # Trace helpers (copies of the Fan/FanColor ones, which import Lean632; namespaced to avoid clashes) -/

namespace FourColor.H6T

open _root_.List Hypermap FourColor

theorem pairmap_range' (φ : ℕ → Color) : ∀ n s,
    pairmap (· + ·) (φ s) ((range' (s + 1) n).map φ) = (range' s n).map fun i => φ i + φ (i + 1)
  | 0, s => rfl
  | n + 1, s => by
    simp only [range'_succ, map_cons, pairmap]
    rw [pairmap_range' φ n (s + 1)]

theorem sum_telescope (φ : ℕ → Color) : ∀ n s,
    ((range' s n).map fun i => φ i + φ (i + 1)).sum = φ s + φ (s + n)
  | 0, s => by simp
  | n + 1, s => by
    rw [range'_succ, map_cons, sum_cons, sum_telescope φ n (s + 1),
      show s + 1 + n = s + (n + 1) by omega]
    rw [add_assoc, ← add_assoc (φ (s + 1)), Color.add_self, zero_add]

/-- The trace of the ring coloring `φ 0, .., φ (R-1)` (with `φ R = φ 0`). -/
theorem trace_range (φ : ℕ → Color) (R : ℕ) (hR : 1 ≤ R) (hw : φ R = φ 0) :
    trace ((range R).map φ) = (range R).map fun i => φ i + φ (i + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  have hl : (range (n + 1)).map φ = φ 0 :: (range' (0 + 1) n).map φ := by
    simp [range_eq_range', range'_succ]
  rw [hl, trace, partialTrace, pairmap_range', completeTrace, sum_telescope, range_succ, map_append,
    range_eq_range', zero_add]
  simp [hw, add_comm]

theorem not_zero_of_matchg : ∀ (lb : List Bool) (et : List Color) (w : Chromogram),
    matchg lb et w = true → (0 : Color) ∉ et
  | lb, [], [], _ => by simp
  | lb, e :: et, s :: w, h => by
    rw [matchg_cons] at h
    cases hm : matchStep e s lb with
    | none => rw [hm] at h; simp at h
    | some lb' =>
      rw [hm] at h
      have := not_zero_of_matchg lb' et w h
      have he : e ≠ 0 := by
        rintro rfl; cases s <;> simp [matchStep] at hm
      simp only [mem_cons, not_or]; exact ⟨Ne.symm he, this⟩
  | _, [], _ :: _, h => by simp [matchg] at h
  | _, _ :: _, [], h => by simp [matchg] at h

theorem kempeClosed_zf {P : List Color → Prop} (hP : KempeClosed P) :
    KempeClosed (fun et => P et ∧ (0 : Color) ∉ et) := by
  intro et ⟨hp, hz⟩
  obtain ⟨hperm, w, hm, hw⟩ := hP et hp
  refine ⟨fun g => ⟨hperm g, ?_⟩, w, hm, fun et' h' => ⟨hw et' h', not_zero_of_matchg _ _ _ h'⟩⟩
  simp only [mem_map, not_exists, not_and]
  intro c hc hgc
  have : c = 0 := by cases g <;> cases c <;> simp_all [EdgePerm.apply] <;> contradiction
  exact hz (this ▸ hc)

/-! ### Fan facts -/

end FourColor.H6T
