module

public import FranklinWheel.Faces
public import FCT.Glue
public import FCT.KempeRing
public import FranklinWheel.Dual

@[expose] public section

/-!
# Extending a coloring over the wheel

Collapse the wheel (hub and wheel faces) to one node: `O = G.shrink (Outer KN)`. Its darts at
the new node are the spokes `rr q`, in ring order. Given a coloring of `O` and colors for the
hub and the wheel faces that differ across every wheel side, the colorings glue to a coloring
of `G` (`kernel_glue`).
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function

universe u

namespace Map

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D} {x : D} {n : ℕ}

namespace FranklinAt

variable (h : G.FranklinAt x n) (hp : G.Plain)
include h hp

/-- **Gluing over the wheel.** Colors `col` of the `3n - 1` regions that match the coloring
of the collapsed map on the spokes and differ across every wheel side give a coloring. -/
theorem kernel_glue {κO : {z // G.Outer (G.KN x n) z} → Fin 4}
    (hO : (G.shrink (G.Outer (G.KN x n))).Coloring κO) (col : ℕ → Fin 4)
    (hring : ∀ q < 2 * n - 2, col (1 + n + q) = liftCol κO (G.rr x n q))
    (hW : ∀ k < n, ∀ j < wsize n k, col (1 + k) ≠ col (sideReg n k j)) :
    G.FourColorable := by
  classical
  have h5 := h.hn5
  let κK : D → Fin 4 := fun z =>
    if hz : ∃ k, k < 3 * n - 1 ∧ G.SameFace (G.region x n k) z then col (Nat.find hz) else 0
  have kK : ∀ {k z}, k < 3 * n - 1 → G.SameFace (G.region x n k) z → κK z = col k := by
    intro k z hk hz
    have ex : ∃ k, k < 3 * n - 1 ∧ G.SameFace (G.region x n k) z := ⟨k, hk, hz⟩
    simp only [κK, dite_eq_left ex]
    have := Nat.find_spec ex
    rw [h.reg_inj this.1 hk this.2 hz]
  refine G.glue hp (K := G.KN x n) (fun z => G.nclosed_KN x n z) hO κK ?_ ?_ ?_
  · -- edges inside the wheel
    rintro z ⟨hz, hez⟩
    rcases h.kdart hp hz with ⟨k, hk, j, hj, rfl⟩ | ⟨k, hk, j, hj, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨sf, sl⟩ := h.side_face hp hk hj
      rw [kK (by omega) (h.w_face hk j)]
      show κK (G.side x k j) ≠ _
      rw [kK sl sf]; exact (hW k hk j hj).symm
    · obtain ⟨sf, sl⟩ := h.side_face hp hk hj
      rw [kK sl sf, h.e_side hp, kK (by omega) (h.w_face hk j)]; exact hW k hk j hj
    · exact absurd hez (h.not_kn_e_rr hp hq)
  · -- faces
    intro z _
    by_cases hz : ∃ k, k < 3 * n - 1 ∧ G.SameFace (G.region x n k) z
    · obtain ⟨k, hk, hs⟩ := hz
      rw [kK hk hs, kK hk (hs.trans (G.sameFace_f z))]
    · have hz' : ¬ ∃ k, k < 3 * n - 1 ∧ G.SameFace (G.region x n k) (G.f z) := by
        rintro ⟨k, hk, hs⟩
        exact hz ⟨k, hk, hs.trans (G.sameFace_f z).symm⟩
      simp only [κK, dite_eq_right hz, dite_eq_right hz']
  · -- agreement on the spokes
    intro s hs hes
    rcases h.kdart hp hs with ⟨k, hk, j, hj, rfl⟩ | ⟨k, hk, j, hj, rfl⟩ | ⟨q, hq, rfl⟩
    · exact absurd (h.kn_side hp hk hj) hes
    · rw [h.e_side hp] at hes; exact absurd (h.kn_w hk hj) hes
    · rw [kK (by omega) (h.rr_face q), hring q hq]

end FranklinAt

end Map

end FCT
