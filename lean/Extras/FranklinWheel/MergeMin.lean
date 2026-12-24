module

public import FranklinWheel.Merge
public import FranklinWheel.MergeFaces

@[expose] public section

/-!
# The merged map has fewer faces

All kept darts of the merged regions lie on one merged face (the one through the hub dart
`f^(n-1) x`), so merging lowers the face count, and a face-minimal counterexample colors the
merged map.
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function

universe u

namespace Map

variable {D : Type u} [Finite D] {G : Map D} {x : D} {n : ℕ}

namespace FranklinAt

variable (h : G.FranklinAt x n) (hp : G.Plain)
include h hp

/-- Kept darts of the merged regions share every face-constant label with `f^(n-1) x`. -/
theorem inM_const [DecidableEq D] {κs : {z // G.WheelKeep x n z} → Fin 4}
    (hκ : ∀ z, κs ((G.merge (G.WheelKeep x n)).f z) = κs z) {u : D} (ku : G.WheelKeep x n u)
    (hu : G.InM x n u) : liftCol κs u = liftCol κs ((⇑G.f)^[n - 1] x) := by
  have h5 := h.hn5
  obtain ⟨k, hk, hm, hs⟩ := hu
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [G.region_zero] at hs
    obtain ⟨m, hm', rfl⟩ := h.hub_iter_lt hs
    by_cases hmn : m = n - 1
    · rw [hmn]
    · have ho : ¬ (m + 2 ≤ n ∧ m % 2 = 0) := fun hd => h.del_hub hp hd.1 hd.2 ku
      exact h.hub_B hp hκ hm' (by omega)
  · by_cases hkn : k ≤ n
    · obtain ⟨i, rfl⟩ : ∃ i, k = 1 + i := ⟨k - 1, by omega⟩
      have hi : i < n := by omega
      rw [inM_w hi] at hm
      rw [G.region_w x hi] at hs
      obtain ⟨j, hj, rfl⟩ := h.wd_iter_lt hi hs
      rw [(h.chain hp hκ hm.1 hm.2).2.2.2 j hj ku, h.prv_B hp hκ hm.1 hm.2]
    · obtain ⟨q, rfl⟩ : ∃ q, k = 1 + n + q := ⟨k - 1 - n, by omega⟩
      have hq : q < 2 * n - 2 := by omega
      have ho : q % 2 = 1 := by rcases hm with h0 | ⟨-, h1, -⟩ | ⟨-, h2⟩ <;> omega
      rw [G.region_r] at hs
      have hr := h.rr_face q
      rw [G.region_r] at hr
      rw [h.ring_const hp hκ hq hs hr ku (h.keep_rr hp hq), h.corner_B hp hκ hq ho]

/-- **The merged map has fewer faces.** -/
theorem faces_merge [DecidableEq D] :
    orbits (G.merge (G.WheelKeep x n)).f < orbits G.f := by
  have h5 := h.hn5
  have hK := keep_eclosed hp x n
  have k0 : G.WheelKeep x n ((⇑G.f)^[n - 1] x) := h.keep_hub hp (by omega) (by omega)
  set w0 : {z // G.WheelKeep x n z} := ⟨_, k0⟩
  have hw0 : G.InM x n w0.1 := ⟨0, by omega, inM_zero, by rw [G.region_zero]; exact G.sameFace_iter x _⟩
  have hy : G.InM x n (G.wd x 0) :=
    ⟨1 + 0, by omega, (inM_w (by omega)).2 ⟨by omega, rfl⟩, by rw [G.region_w x (by omega)]; exact Perm.SameCycle.refl _ _⟩
  have hyw : ¬ G.f.SameCycle (G.wd x 0) w0.1 := by
    intro hsc
    have := h.reg_inj (k := 1 + 0) (l := 0) (by omega) (by omega)
      (by rw [G.region_w x (by omega)]; exact hsc) (by rw [G.region_zero]; exact G.sameFace_iter x _)
    omega
  classical
  refine faces_merge_lt hp hK (Q := G.InM x n) (fun z => inM_f x n z) (fun z hz hk => hz hk.1)
    w0 hw0 ?_ hy hyw
  intro z hz
  set κ0 : {z // G.WheelKeep x n z} → Fin 4 :=
    fun z => if (G.merge (G.WheelKeep x n)).f.SameCycle z w0 then 1 else 0
  have hκ : ∀ z, κ0 ((G.merge (G.WheelKeep x n)).f z) = κ0 z := by
    intro z; simp only [κ0, Perm.sameCycle_apply_left]
  have e := h.inM_const hp hκ z.2 hz
  rw [liftCol_of κ0 z.2, liftCol_of κ0 k0] at e
  have e1 : κ0 w0 = 1 := by simp only [κ0, ite_eq_left (Perm.SameCycle.refl _ _)]
  have : κ0 z = 1 := e.trans e1
  by_contra hc
  simp [κ0, hc] at this

/-- **A face-minimal counterexample colors the merged map.** -/
theorem merged_colorableF [DecidableEq D] (hM : G.Planar) (hb : G.Bridgeless)
    (hmin : G.MinBelow) : (G.merge (G.WheelKeep x n)).FourColorable := by
  have hK := keep_eclosed hp x n
  exact hmin _ _ (planar_merge G hp hK hM) (plain_merge G hp hK)
    (bridgeless_merge hp hK (Q := G.InM x n) (fun z => inM_f x n z)
      (fun z hz hk => hz hk.1) (fun z hk => hk) hb) (h.faces_merge hp)

end FranklinAt

end Map

end FCT
