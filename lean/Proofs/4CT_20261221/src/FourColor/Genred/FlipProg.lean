import FourColor.Genred.FlipStep
import FourColor.Genred.HIso

set_option autoImplicit false

/-!
# A flip at the seed runs through a construction program

Step A5 of the chord-reducer route (first half).  `FlipRel M Mf d`: the pointed map
`Mf` is isomorphic to `M` with the E-link `d` flipped, and `d` has neither end on the ring.
The relation is kept by the `U`, `N`, `Y`, `H` and `R` steps, hence by every configuration
program run on top of `M` and `Mf`.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

/-- `Mf` is `M` with the E-link `d` flipped, up to an isomorphism that respects the reference
darts; `d` and `edge d` are off the ring of `M`. -/
structure FlipRel (M Mf : PointedMap) (d : M.Dart) where
  iso : HIso Mf.map (M.map.flip d)
  point : iso.e Mf.point = M.point
  off1 : d ∉ M.cpring
  off2 : M.map.edge d ∉ M.cpring

namespace FlipRel
variable {M Mf : PointedMap} {d : M.Dart}

theorem c1 (r : FlipRel M Mf d) : ¬ M.map.CNode M.point d := fun h => r.off1 (mem_cpring.mpr h)
theorem c2 (r : FlipRel M Mf d) : ¬ M.map.CNode M.point (M.map.edge d) :=
  fun h => r.off2 (mem_cpring.mpr h)

/-- The `U` step keeps the relation. -/
noncomputable def ecpU (r : FlipRel M Mf d) : FlipRel M.ecpU Mf.ecpU (.icp d) where
  iso := (r.iso.ecpU r.point).trans (HIso.ofEq (ecpUMap_flip r.c1 r.c2))
  point := by
    exact HIso.ofEq_e _ _
  off1 := by
    intro h
    exact r.off1 ((mem_cpring_ecpU_icp (G := M.map) (x₀ := M.point)).mp h)
  off2 := by
    intro h
    exact r.off2 ((mem_cpring_ecpU_icp (G := M.map) (x₀ := M.point)).mp h)

private theorem mem_of_icp_mem_cpring_ecpN {D : Type*} [Finite D] [DecidableEq D]
    {G : Hypermap D} {x₀ z : D}
    (h : (.icp z : EcpDart D) ∈ (ecpNMap G x₀).cpring .X) : z ∈ G.cpring x₀ := by
  by_cases hl : G.LongCpring x₀
  · rw [cpring_ecpN_of_long G x₀ hl] at h
    simp only [List.mem_cons, EcpDart.icp.injEq, reduceCtorEq, List.mem_map, false_or] at h
    rcases h with rfl | ⟨a, ha, rfl⟩
    · exact mem_cpring.mpr (Perm.SameCycle.refl _ _).apply_right
    · exact List.mem_of_mem_drop ha
  · rw [cpring_ecpN_of_not_long G x₀ hl] at h
    simp at h

/-- The `N` step keeps the relation. -/
noncomputable def ecpN (r : FlipRel M Mf d) : FlipRel M.ecpN Mf.ecpN (.icp d) where
  iso := (r.iso.ecpN r.point).trans (HIso.ofEq (ecpNMap_flip r.c1 r.c2))
  point := by
    exact HIso.ofEq_e _ _
  off1 := fun h => r.off1 (mem_of_icp_mem_cpring_ecpN h)
  off2 := fun h => r.off2 (mem_of_icp_mem_cpring_ecpN h)

/-- The `Y` step keeps the relation. -/
noncomputable def ecpY (r : FlipRel M Mf d) : FlipRel M.ecpY Mf.ecpY (.icp (.icp d)) :=
  r.ecpU.ecpN

/-- The `H` step keeps the relation. -/
noncomputable def ecpH (r : FlipRel M Mf d) : FlipRel M.ecpH Mf.ecpH (.icp (.icp (.icp d))) :=
  r.ecpY.ecpN

/-- A rotation keeps the relation. -/
noncomputable def ecpR (r : FlipRel M Mf d) (n : ℕ) : FlipRel (M.ecpR n) (Mf.ecpR n) d where
  iso := r.iso
  point := by
    have hfix : ∀ z, M.map.CNode M.point z → M.map.flipSigma d z = z := fun z hz =>
      flipSigma_fix M.map d (fun hc => r.c1 (hz.trans hc.symm)) (fun hc => r.c2 (hz.trans hc.symm))
    change r.iso.e ((Mf.map.node⁻¹ ^ n) Mf.point) = (M.map.node⁻¹ ^ n) M.point
    induction n with
    | zero => simpa using r.point
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, r.iso.node_inv, ih, pow_succ', Perm.mul_apply]
      -- the flipped node agrees with the node on the ring
      rw [Perm.inv_eq_iff_eq, flip_node_apply]
      have hz : M.map.CNode M.point (M.map.node⁻¹ ((M.map.node⁻¹ ^ n) M.point)) := by
        rw [← Perm.mul_apply, ← pow_succ']
        exact Perm.sameCycle_inv.mp (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl _ _))
      rw [hfix _ hz]; simp
  off1 := by
    intro h; apply r.off1
    have : d ∈ (M.map.cpring M.point).rotate n := by
      rw [← cpring_ecpR]; exact h
    exact List.mem_rotate.mp this
  off2 := by
    intro h; apply r.off2
    have : M.map.edge d ∈ (M.map.cpring M.point).rotate n := by
      rw [← cpring_ecpR]; exact h
    exact List.mem_rotate.mp this


/-! ### Tracking old darts through the steps -/

@[simp] theorem ecpU_iso_icp (r : FlipRel M Mf d) (y : Mf.Dart) :
    r.ecpU.iso.e (.icp y) = .icp (r.iso.e y) := HIso.ofEq_e _ _

@[simp] theorem ecpN_iso_icp (r : FlipRel M Mf d) (y : Mf.Dart) :
    r.ecpN.iso.e (.icp y) = .icp (r.iso.e y) := HIso.ofEq_e _ _

@[simp] theorem ecpU_iso_X (r : FlipRel M Mf d) : r.ecpU.iso.e .X = .X := HIso.ofEq_e _ _
@[simp] theorem ecpU_iso_Xe (r : FlipRel M Mf d) : r.ecpU.iso.e .Xe = .Xe := HIso.ofEq_e _ _
@[simp] theorem ecpN_iso_X (r : FlipRel M Mf d) : r.ecpN.iso.e .X = .X := HIso.ofEq_e _ _
@[simp] theorem ecpN_iso_Xe (r : FlipRel M Mf d) : r.ecpN.iso.e .Xe = .Xe := HIso.ofEq_e _ _

end FlipRel

/-! ### Rings -/

section Orbit
variable {D D' : Type*} [Finite D] [Finite D']

theorem orbitList_congr {f g : Perm D} {x : D} (h : ∀ n : ℕ, (g ^ n) x = (f ^ n) x) :
    orbitList g x = orbitList f x := by
  have hp : Function.minimalPeriod g x = Function.minimalPeriod f x := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, Perm.iterate_eq_pow, h]
  simp only [orbitList, hp, h]

theorem orbitList_map {f : Perm D} {f' : Perm D'} (e : D → D') (he : Function.Injective e)
    (h : ∀ z, e (f z) = f' (e z)) (x : D) : (orbitList f x).map e = orbitList f' (e x) := by
  have hpow : ∀ n : ℕ, e ((f ^ n) x) = (f' ^ n) (e x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih, pow_succ', Perm.mul_apply]
  have hp : Function.minimalPeriod f' (e x) = Function.minimalPeriod f x := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, Perm.iterate_eq_pow, ← hpow]
    exact he.eq_iff
  simp only [orbitList, hp, List.map_map, Function.comp_def, hpow]

end Orbit

namespace FlipRel
variable {M Mf : PointedMap} {d : M.Dart}

/-- The flip does not change the ring. -/
theorem cpring_flip (r : FlipRel M Mf d) : (M.map.flip d).cpring M.point = M.cpring := by
  have hfix : ∀ z, M.map.CNode M.point z → M.map.flipSigma d z = z := fun z hz =>
    flipSigma_fix M.map d (fun hc => r.c1 (hz.trans hc.symm)) (fun hc => r.c2 (hz.trans hc.symm))
  have h0 : (M.map.flip d).node M.point = M.map.node M.point := by
    rw [flip_node_apply, hfix _ (Perm.SameCycle.refl _ _)]
  change orbitList (M.map.flip d).node⁻¹ ((M.map.flip d).node M.point)
    = orbitList M.map.node⁻¹ (M.map.node M.point)
  rw [h0]
  apply orbitList_congr
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply, Perm.inv_eq_iff_eq,
      flip_node_apply]
    have hz : M.map.CNode M.point (M.map.node⁻¹ ((M.map.node⁻¹ ^ n) (M.map.node M.point))) := by
      rw [← Perm.mul_apply, ← pow_succ']
      exact Perm.sameCycle_inv.mp (Perm.sameCycle_pow_right.mpr
        (Perm.sameCycle_inv.mpr (Perm.SameCycle.refl _ _).apply_right))
    rw [hfix _ hz]; simp

/-- The isomorphism carries the ring of `Mf` onto the ring of `M`. -/
theorem map_cpring (r : FlipRel M Mf d) : Mf.cpring.map r.iso.e = M.cpring := by
  rw [← r.cpring_flip]
  change (orbitList Mf.map.node⁻¹ (Mf.map.node Mf.point)).map r.iso.e = _
  rw [orbitList_map r.iso.e r.iso.e.injective (fun z => r.iso.node_inv z), r.iso.node, r.point]
  rfl

/-! ### Running a configuration program -/

/-- One configuration step keeps the relation. -/
noncomputable def step {cp cpf : CProg} {d : (cpmap cp).Dart} :
    (s : CpStep) → s.IsConfig → FlipRel (cpmap cp) (cpmap cpf) d →
      FlipRel (cpmap (s :: cp)) (cpmap (s :: cpf)) (injcpStep s cp d)
  | .R n, _, r => r.ecpR n
  | .Y, _, r => r.ecpY
  | .H, _, r => r.ecpH
  | .R', h, _ => absurd h (by simp [CpStep.IsConfig])
  | .U, h, _ => absurd h (by simp [CpStep.IsConfig])
  | .K, h, _ => absurd h (by simp [CpStep.IsConfig])
  | .A, h, _ => absurd h (by simp [CpStep.IsConfig])

theorem step_iso {cp cpf : CProg} {d : (cpmap cp).Dart} (s : CpStep) (hs : s.IsConfig)
    (r : FlipRel (cpmap cp) (cpmap cpf) d) (y : (cpmap cpf).Dart) :
    (r.step s hs).iso.e (injcpStep s cpf y) = injcpStep s cp (r.iso.e y) := by
  cases s with
  | R n => rfl
  | Y => exact (ecpN_iso_icp _ _).trans (congrArg _ (ecpU_iso_icp _ _))
  | H => exact (ecpN_iso_icp _ _).trans (congrArg _
      ((ecpN_iso_icp _ _).trans (congrArg _ (ecpU_iso_icp _ _))))
  | R' => exact absurd hs (by simp [CpStep.IsConfig])
  | U => exact absurd hs (by simp [CpStep.IsConfig])
  | K => exact absurd hs (by simp [CpStep.IsConfig])
  | A => exact absurd hs (by simp [CpStep.IsConfig])

/-- A configuration program (given in running order, as for `injcp`) keeps the relation. -/
noncomputable def run : (cp1 : CProg) → (∀ s ∈ cp1, s.IsConfig) → {cp cpf : CProg} →
    {d : (cpmap cp).Dart} → FlipRel (cpmap cp) (cpmap cpf) d →
      FlipRel (cpmap (cp1.reverseAux cp)) (cpmap (cp1.reverseAux cpf)) (injcp cp1 cp d)
  | [], _, _, _, _, r => r
  | s :: cp1, h, _, _, _, r =>
      run cp1 (fun t ht => h t (List.mem_cons_of_mem _ ht)) (r.step s (h s (List.mem_cons_self ..)))

theorem run_iso : ∀ (cp1 : CProg) (h : ∀ s ∈ cp1, s.IsConfig) {cp cpf : CProg}
    {d : (cpmap cp).Dart} (r : FlipRel (cpmap cp) (cpmap cpf) d) (y : (cpmap cpf).Dart),
    (r.run cp1 h).iso.e (injcp cp1 cpf y) = injcp cp1 cp (r.iso.e y)
  | [], _, _, _, _, _, _ => rfl
  | s :: cp1, h, _, _, _, r, y => by
      change ((r.step s _).run cp1 _).iso.e (injcp cp1 _ (injcpStep s _ y)) = _
      rw [run_iso cp1 _ (r.step s _), step_iso]
      rfl

end FlipRel
end FourColor
