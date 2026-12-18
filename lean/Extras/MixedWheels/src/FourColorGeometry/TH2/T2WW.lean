import FourColorGeometry.MW.MWCompat

/-! # Consecutive wheel faces are a kernel edge of the mixed-wheel program -/

namespace FourColor
namespace TH2

open _root_.List MW

theorem mem_cMid_ww (R : ℕ) : ∀ (m : List Bool) (q i k : ℕ), k < m.length →
    (R + (i + k), R + (i + k) + 1) ∈ cMid R q i m
  | [], _, _, _, h => absurd h (by simp)
  | true :: m, q, i, k, h => by
    simp only [cMid, mem_append, mem_cons, Prod.mk.injEq, not_mem_nil, or_false]
    rcases k with _ | k
    · left; simp
    · right
      have := mem_cMid_ww R m (q - 2) (i + 1) k (by simp at h; omega)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this
  | false :: m, q, i, k, h => by
    simp only [cMid, mem_append, mem_cons, Prod.mk.injEq, not_mem_nil, or_false]
    rcases k with _ | k
    · left; simp
    · right
      have := mem_cMid_ww R m (q - 1) (i + 1) k (by simp at h; omega)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem mem_mwC_ww {mid : List Bool} {last : Bool} {i : ℕ} (hi : i + 1 < mid.length + 2) :
    (rq mid last + 1 + i, rq mid last + 1 + i + 1) ∈ mwC mid last := by
  obtain ⟨R, hR⟩ : ∃ R, R = rq mid last + 1 := ⟨_, rfl⟩
  rw [← hR, mwC_R hR]
  rcases i with _ | i
  · apply mem_append_left; apply mem_append_left; apply mem_append_left; simp
  · apply mem_append_left; apply mem_append_left; apply mem_append_right
    have := mem_cMid_ww R mid (R - 1) 1 i (by omega)
    rwa [show 1 + i = i + 1 by omega] at this

end TH2
end FourColor
