import FourColorGeometry.H6.H6Odd7
import FourColorGeometry.H6.H6Legal

/-! # H6 at hub 7 (O1, hexagon exempt) and hub 8 (E2, plain check): fixed-size legality

Together with `not_embed_h6_of_coclosure` (hub ≥ 9) this covers every hub degree ≥ 7. -/

namespace FourColor
open _root_.List Hypermap

/-- Hub 8 with contract E2 (port contract search, n = 8). -/
def cfH6e8 : Config := ⟨false, [0, 6, 10, 11, 15, 16, 28], h6Prog 1⟩

theorem h6e8_noLongLift : (cfmap cfH6e8).map.NoLongLiftB₅ (cfring cfH6e8) (cfcontract cfH6e8) :=
  noLongLiftB5_of_check (cf := cfH6e8) (h6Prog_isConfig 1)
    (rows := adjRows (h6Prog 1)) (M := nearMatrix5 10 18 (adjRows (h6Prog 1))) (by decide +kernel)

theorem h6e8_sparse :
    (cfmap cfH6e8).map.Sparse ((cfmap cfH6e8).map.insertE (cfcontract cfH6e8)) :=
  sparse_of_check (h6Prog_isConfig 1) rfl (by decide +kernel)

theorem h6o7_sparse :
    (cfmap cfH6o7).map.Sparse ((cfmap cfH6o7).map.insertE (cfcontract cfH6o7)) :=
  sparse_of_check (h6Prog_isConfig 0) rfl (by decide +kernel)

theorem h6_radius2_small (i : ℕ) (hi : i < 2) :
    cpradius2 (h6Prog i) (cpksize (h6Prog i)) = true := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide +kernel

theorem one_le_cc {cf : Config} (h1 : (cfcontractMask cf).getD 0 false = true) :
    1 ≤ (cfcontract cf).length := by
  rw [length_cfcontract]
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask cf)[0]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

theorem embeddable_h6_small {cf : Config} {i : ℕ} (hi : i < 2) (hp : cf.prog = h6Prog i) :
    (cfmap cf).map.Embeddable (cfring cf) := by
  have := embeddable_of_ringAr (h6Prog_isConfig i) (h6_ringAr i) (h6_radius2_small i hi)
  obtain ⟨s, c, p⟩ := cf
  dsimp only at hp
  subst hp
  exact this

theorem h6e8_cred
    (hco : ∀ et : List Color,
      (cfmap cfH6e8).map.CcRingTrace (cfcontract cfH6e8) (cfring cfH6e8).reverse et →
      KempeCoclosure ((cfmap cfH6e8).map.RingTrace (cfring cfH6e8).reverse) et) :
    (cfmap cfH6e8).map.CReducibleLiftB₅ (cfring cfH6e8) (cfcontract cfH6e8) := by
  have h1 : (cfcontractMask cfH6e8).getD 0 false = true := by decide +kernel
  exact ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract (h6Prog_isConfig 1) hx, h6e8_sparse,
    one_le_cc h1, h6e8_noLongLift, hco⟩

theorem h6o7_cred
    (hco : ∀ et : List Color,
      (cfmap cfH6o7).map.CcRingTrace (cfcontract cfH6o7) (cfring cfH6o7).reverse et →
      KempeCoclosure ((cfmap cfH6o7).map.RingTrace (cfring cfH6o7).reverse) et) :
    (cfmap cfH6o7).map.CReducibleLiftB₅X (cfring cfH6o7) (cfcontract cfH6o7)
      (exemptAt (h6Prog 0) [15]) := by
  have h1 : (cfcontractMask cfH6o7).getD 0 false = true := by decide +kernel
  exact ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract (h6Prog_isConfig 0) hx, h6o7_sparse,
    one_le_cc h1, h6o7_noLongLift, hco⟩

/-- **H6 at hub 8 does not embed in a minimal counter-example**, given coclosure for E2. -/
theorem not_embed_h6e8_of_coclosure
    (hco : ∀ et : List Color,
      (cfmap cfH6e8).map.CcRingTrace (cfcontract cfH6e8) (cfring cfH6e8).reverse et →
      KempeCoclosure ((cfmap cfH6e8).map.RingTrace (cfring cfH6e8).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfH6e8).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfH6e8).map Gm h
      {z | (cfmap cfH6e8).map.Kernel (cfring cfH6e8) z}) : False :=
  not_embed_reducible_liftB₅ (embeddable_h6_small (by omega) rfl) hmin hpre (h6e8_cred hco)

/-- **H6 at hub 7 does not embed in a minimal counter-example**, given coclosure for O1. -/
theorem not_embed_h6o7_of_coclosure
    (hco : ∀ et : List Color,
      (cfmap cfH6o7).map.CcRingTrace (cfcontract cfH6o7) (cfring cfH6o7).reverse et →
      KempeCoclosure ((cfmap cfH6o7).map.RingTrace (cfring cfH6o7).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfH6o7).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfH6o7).map Gm h
      {z | (cfmap cfH6o7).map.Kernel (cfring cfH6o7) z}) : False :=
  not_embed_reducible_liftB₅X (embeddable_h6_small (by omega) rfl) hmin hpre h6o7_exempt
    (h6o7_cred hco)

end FourColor

