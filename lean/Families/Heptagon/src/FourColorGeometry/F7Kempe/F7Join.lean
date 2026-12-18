import FourColorGeometry.F7.F7Band
import FourColorGeometry.F7.F7Reducible
import FourColorGeometry.F7Kempe.F7Coclosure

/-! # F7 with odd hub degree `2U + 9` does not embed in a minimal counter-example

Joins the ring-coloring link (`f7Odd_coclosure`, needing `F7Bands`) with the contract
`cfF7 U` (contract `f7CC U`), its band facts (`bandL_f7`, `bandL_f7CC`, `mask_f7CC`) and its
reducibility theorem `not_embed_f7_of_coclosure`. -/

namespace FourColor

open _root_.List Hypermap

/-- Each tree edge of reducer C is, up to orientation, the face pair of a contract edge of `f7CC U`. -/
theorem f7T_idx (U : ℕ) : ∀ e ∈ f7T (2 * U + 1) U, ∃ i ∈ f7CC U,
    (f7C (2 * U + 1)).getD i (0, 0) = e ∨ (f7C (2 * U + 1)).getD i (0, 0) = e.swap := by
  set j := 2 * U + 1 with hj
  have hpre : ∀ r, (f7C j).getD (9 + r) (0, 0) =
      (f7BC j (j + 12) 3 (j + 14) 0 (j + 13)).getD r (0, 0) := by
    intro r
    rw [f7C, gD_app_right _ _ _ _ (by simp)]
    simp
  obtain ⟨b, hb⟩ := getD_f7BC_tail (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13)
  have htl : ∀ r, (f7C j).getD (9 + (4 * j + r)) (0, 0) =
      (f7TailC b (3 + j) (j + 14 + j) 0 (j + 13)).getD r (0, 0) := fun r => by rw [hpre, hb]
  have mt : ∀ r, 8 * U + 13 + r ∈ f7CC U → (f7C j).getD (8 * U + 13 + r) (0, 0) =
      (f7TailC b (3 + j) (j + 14 + j) 0 (j + 13)).getD r (0, 0) := fun r _ => by
    rw [show 8 * U + 13 + r = 9 + (4 * j + r) by omega, htl]
  have m19 : 8 * U + 19 ∈ f7CC U := (mem_f7CC U _).mpr (by omega)
  have m20 : 8 * U + 20 ∈ f7CC U := (mem_f7CC U _).mpr (by omega)
  have m23 : 8 * U + 23 ∈ f7CC U := (mem_f7CC U _).mpr (by omega)
  have m26 : 8 * U + 26 ∈ f7CC U := (mem_f7CC U _).mpr (by omega)
  have m32 : 8 * U + 32 ∈ f7CC U := (mem_f7CC U _).mpr (by omega)
  have m34 : 8 * U + 34 ∈ f7CC U := (mem_f7CC U _).mpr (by omega)
  intro e he
  simp only [f7T, mem_append, mem_cons, not_mem_nil, or_false, mem_map, mem_range] at he
  rcases he with ((h|h|h|h|h|h|h|h) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
  · subst h; refine ⟨_, m23, Or.inl ?_⟩
    rw [show 8 * U + 23 = 8 * U + 13 + 10 from rfl, mt 10 m23]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff]; omega
  · subst h; refine ⟨_, m26, Or.inl ?_⟩
    rw [show 8 * U + 26 = 8 * U + 13 + 13 from rfl, mt 13 m26]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff]; omega
  · subst h; refine ⟨_, m32, Or.inl ?_⟩
    rw [show 8 * U + 32 = 8 * U + 13 + 19 from rfl, mt 19 m32]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff]; omega
  · subst h; refine ⟨_, m34, Or.inl ?_⟩
    rw [show 8 * U + 34 = 8 * U + 13 + 21 from rfl, mt 21 m34]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff]; omega
  · subst h; refine ⟨_, m19, Or.inl ?_⟩
    rw [show 8 * U + 19 = 8 * U + 13 + 6 from rfl, mt 6 m19]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff]; (try simp only [true_and, and_true]) <;> omega
  · subst h; refine ⟨_, m20, Or.inr ?_⟩
    rw [show 8 * U + 20 = 8 * U + 13 + 7 from rfl, mt 7 m20]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff, Prod.swap]; omega
  · subst h; refine ⟨6, (mem_f7CC U _).mpr (Or.inl (Or.inr rfl)), Or.inr ?_⟩
    simp [f7C]
  · subst h; refine ⟨0, (mem_f7CC U _).mpr (Or.inl (Or.inl rfl)), Or.inr ?_⟩
    simp [f7C]
  · refine ⟨12 + 8 * m, (mem_f7CC U _).mpr (Or.inr (Or.inr (Or.inl ⟨m, hm, rfl⟩))), Or.inl ?_⟩
    rw [show 12 + 8 * m = 9 + (4 * (2 * m) + 3) by omega, hpre,
      (getD_f7BC_blk (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13) (2 * m) (by omega)).2]
  · refine ⟨9 + 8 * m, (mem_f7CC U _).mpr (Or.inr (Or.inl ⟨m, hm, rfl⟩)), Or.inr ?_⟩
    rw [show 9 + 8 * m = 9 + 4 * (2 * m) by omega, hpre,
      (getD_f7BC_blk (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13) (2 * m) (by omega)).1]
    show _ = (2 * m + 3, j + 14 + 2 * m)
    simp only [Prod.mk.injEq]; (try simp only [true_and, and_true]) <;> omega

/-- Each contract edge of `f7CC U` (a `Sp7` pair) is a tree edge, up to orientation. -/
theorem f7T_of_sp7 (U : ℕ) {x y : ℕ} (h : Sp7 (2 * U + 1) x y) :
    ∃ e ∈ f7T (2 * U + 1) U, (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x) := by
  set j := 2 * U + 1 with hj
  unfold Sp7 at h
  have mem : ∀ e, e ∈ [(j + 5, 2 * j + 16), (2 * j + 16, 2 * j + 17), (2 * j + 17, j + 7), (2 * j + 17, j + 9),
      (j + 13, 2 * j + 15), (2 * j + 15, j + 4), (j + 13, j + 11), (j + 11, 1)] → e ∈ f7T j U :=
    fun e he => mem_append_left _ (mem_append_left _ he)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx1, hx2, hx3, rfl⟩ | ⟨rfl, hy1, hy2, hy3⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(j + 11, 1), mem _ (by simp), Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨(j + 13, j + 11), mem _ (by simp), Or.inr ⟨rfl, rfl⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m + 3 := ⟨(x - 3) / 2, by omega⟩
    refine ⟨(j + 14 + 2 * m, 2 * m + 3), mem_append_right _ (mem_map.mpr ⟨m, mem_range.mpr (by omega), rfl⟩),
      Or.inr ⟨by omega, rfl⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, y = j + 14 + 2 * m := ⟨(y - (j + 14)) / 2, by omega⟩
    exact ⟨(j + 13, j + 14 + 2 * m), mem_append_left _ (mem_append_right _
      (mem_map.mpr ⟨m, mem_range.mpr (by omega), rfl⟩)), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(j + 13, 2 * j + 15), mem _ (by simp), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(2 * j + 15, j + 4), mem _ (by simp), Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨(j + 5, 2 * j + 16), mem _ (by simp), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(2 * j + 16, 2 * j + 17), mem _ (by simp), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(2 * j + 17, j + 7), mem _ (by simp), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(2 * j + 17, j + 9), mem _ (by simp), Or.inl ⟨rfl, rfl⟩⟩

/-- **`F7Bands` for the contract `cfF7 U`, every `U`.** -/
theorem f7Bands_cfF7 (U : ℕ) : F7Bands (2 * U + 1) U (cfcontractMask (cfF7 U)) := by
  have hms := ctrmsize_f7 (2 * U + 1)
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, hie⟩ := f7T_idx U e he
    have hlt : i < 4 * (2 * U + 1) + 32 := by rw [mem_f7CC] at hi; omega
    refine ⟨i, by rw [hms]; exact hlt, (mask_f7CC U i).mpr hi, fun p hp hb => ?_⟩
    rw [bandL_f7 _ hlt hp] at hb
    rcases hie with h | h <;> rw [h] at hb
    · exact hb
    · exact hb.symm
  · intro i _ hbit
    have hiC := (mask_f7CC U i).mp hbit
    obtain ⟨x, y, hsp, hb⟩ := bandL_f7CC U hiC
    obtain ⟨e, he, hxy⟩ := f7T_of_sp7 U hsp
    refine ⟨e, he, fun p hp hbp => ?_⟩
    rcases (hb p hp).mp hbp with rfl | rfl <;> rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
    · exact Or.inr h2.symm
    · exact Or.inl h1.symm

/-- **The coclosure condition for `cfF7 U`, every `U`.** -/
theorem f7_hco (U : ℕ) : ∀ et : List Color,
    (cfmap (cfF7 U)).map.CcRingTrace (cfcontract (cfF7 U)) (cfring (cfF7 U)).reverse et →
    KempeCoclosure ((cfmap (cfF7 U)).map.RingTrace (cfring (cfF7 U)).reverse) et :=
  f7Odd_coclosure rfl false (f7CC U) (f7Bands_cfF7 U)

/-- **F7 with odd hub degree `2U + 9` (every `U`) does not embed in a minimal counter-example.** -/
theorem not_embed_f7 (U : ℕ)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfF7 U)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfF7 U)).map Gm h
      {z | (cfmap (cfF7 U)).map.Kernel (cfring (cfF7 U)) z}) : False :=
  not_embed_f7_of_coclosure U (f7_hco U) hmin hpre

end FourColor

