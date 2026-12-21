import FourColor.Genred.FlipTwoSeed
import FourColor.Genred.FlipCtr

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Contract indices through a two-flip chain

`FlipRel.run_ctrenum` carries the edge transversal of a configuration program along one flip.
A two-flip chain (`FlipRel2.comp`) also passes through a change of presentation, so the same
has to hold for a pointed isomorphism.  For a `PIso` the proof is easier than for a `FlipRel`:
the isomorphism carries `point`, `node point` and `face point` to their counterparts with no
`flipSigma` correction at all.

The file ends with the two statements the per-configuration theorems consume:

* `FlipRel2.comp_ctrenum`: the composite isomorphism carries the transversal of the twice
  flipped program onto the transversal of the original one;
* `map_cfcontract_of_ctrenum`: **same index list, same contract** — once the transversals
  correspond and the two programs have the same transversal size, the contract selected by an
  index list is carried onto the contract selected by the SAME index list.  Stated for an
  arbitrary map, so it serves one flip, two flips and a plain change of presentation alike.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

namespace PIso
variable {M M' : PointedMap}

theorem node_point (i : PIso M M') : i.iso.e (M.map.node M.point) = M'.map.node M'.point := by
  rw [i.iso.node, i.point]

theorem face_point (i : PIso M M') : i.iso.e (M.map.face M.point) = M'.map.face M'.point := by
  rw [i.iso.face, i.point]

@[simp] theorem ecpU_iso_icp (i : PIso M M') (y : M.Dart) :
    i.ecpU.iso.e (.icp y) = .icp (i.iso.e y) := rfl

@[simp] theorem ecpN_iso_icp (i : PIso M M') (y : M.Dart) :
    i.ecpN.iso.e (.icp y) = .icp (i.iso.e y) := rfl

/-- One configuration step commutes with the dart injection. -/
theorem step_iso {cp cp' : CProg} (s : CpStep) (hs : s.IsConfig)
    (i : PIso (cpmap cp) (cpmap cp')) (y : (cpmap cp).Dart) :
    (i.step s hs).iso.e (injcpStep s cp y) = injcpStep s cp' (i.iso.e y) := by
  cases s with
  | R n => rfl
  | Y => rfl
  | H => rfl
  | R' => exact absurd hs (by simp [CpStep.IsConfig])
  | U => exact absurd hs (by simp [CpStep.IsConfig])
  | K => exact absurd hs (by simp [CpStep.IsConfig])
  | A => exact absurd hs (by simp [CpStep.IsConfig])

/-- **One step carries the edge transversal.** -/
theorem step_ctrenum {cp cp' : CProg} (s : CpStep) (hs : s.IsConfig)
    (i : PIso (cpmap cp) (cpmap cp')) (hne : cp ≠ []) (hne' : cp' ≠ [])
    (hc : (ctrenum cp).map i.iso.e = ctrenum cp') :
    (ctrenum (s :: cp)).map (i.step s hs).iso.e = ctrenum (s :: cp') := by
  obtain ⟨s1, t1, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨s2, t2, rfl⟩ := List.exists_cons_of_ne_nil hne'
  cases s with
  | R n => exact hc
  | Y =>
    rw [ctrenum_Y_cons, ctrenum_Y_cons, List.map_map]
    have he : (i.step .Y hs).iso.e ∘ injcpStep .Y (s1 :: t1)
        = injcpStep .Y (s2 :: t2) ∘ i.iso.e := funext fun y => i.step_iso .Y hs y
    rw [he, ← List.map_map, List.map_cons, hc, i.node_point]
  | H =>
    rw [ctrenum_H, ctrenum_H, List.map_cons, List.map_map]
    have he : (i.step .H hs).iso.e ∘ injcpStep .H (s1 :: t1)
        = injcpStep .H (s2 :: t2) ∘ i.iso.e := funext fun y => i.step_iso .H hs y
    rw [he, ← List.map_map]
    simp only [List.map_cons, hc, i.node_point, i.point]
    rw [(i.step .H hs).face_point]
  | R' => exact absurd hs (by simp [CpStep.IsConfig])
  | U => exact absurd hs (by simp [CpStep.IsConfig])
  | K => exact absurd hs (by simp [CpStep.IsConfig])
  | A => exact absurd hs (by simp [CpStep.IsConfig])

/-- **A configuration program carries the edge transversal along a pointed isomorphism.** -/
theorem run_ctrenum : ∀ (cp1 : CProg) (h1 : ∀ s ∈ cp1, s.IsConfig) {cp cp' : CProg}
    (i : PIso (cpmap cp) (cpmap cp')) (_ : cp ≠ []) (_ : cp' ≠ [])
    (_ : (ctrenum cp).map i.iso.e = ctrenum cp'),
    (ctrenum (cp1.reverseAux cp)).map (i.run cp1 h1).iso.e = ctrenum (cp1.reverseAux cp')
  | [], _, _, _, _, _, _, hc => hc
  | s :: cp1, h1, _, _, i, hne, hne', hc =>
      run_ctrenum cp1 (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
        (i.step s (h1 s (List.mem_cons_self ..))) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        (i.step_ctrenum s (h1 s (List.mem_cons_self ..)) hne hne' hc)

/-- The same statement read backwards, which is the direction a `FlipRel2` chain needs. -/
theorem run_ctrenum_symm (cp1 : CProg) (h1 : ∀ s ∈ cp1, s.IsConfig) {cp cp' : CProg}
    (i : PIso (cpmap cp) (cpmap cp')) (hne : cp ≠ []) (hne' : cp' ≠ [])
    (hc : (ctrenum cp).map i.iso.e = ctrenum cp') :
    (ctrenum (cp1.reverseAux cp')).map (i.run cp1 h1).iso.symm.e
      = ctrenum (cp1.reverseAux cp) := by
  rw [← run_ctrenum cp1 h1 i hne hne' hc, List.map_map]
  have : (i.run cp1 h1).iso.symm.e ∘ (i.run cp1 h1).iso.e = id :=
    funext fun y => (i.run cp1 h1).iso.symm_apply y
  rw [this, List.map_id]

end PIso

/-! ### The composite of a two-flip chain -/

namespace FlipRel2

/-- **The composite isomorphism carries the edge transversal.**  `h₁` and `h₂` come from
`FlipRel.run_ctrenum` for the two flips, `hp` from `PIso.run_ctrenum` for the change of
presentation. -/
theorem comp_ctrenum {cp cp₁ cp₁' cp₂ : CProg} {d₁ : (cpmap cp).Dart}
    (r₁ : FlipRel (cpmap cp) (cpmap cp₁) d₁) (p : PIso (cpmap cp₁) (cpmap cp₁'))
    {e₂ : (cpmap cp₁').Dart} (r₂ : FlipRel (cpmap cp₁') (cpmap cp₂) e₂)
    (h₁ : (ctrenum cp₁).map r₁.iso.e = ctrenum cp)
    (hp : (ctrenum cp₁').map p.iso.symm.e = ctrenum cp₁)
    (h₂ : (ctrenum cp₂).map r₂.iso.e = ctrenum cp₁') :
    (ctrenum cp₂).map (comp r₁ p r₂).iso.e = ctrenum cp := by
  have hcomp : (comp r₁ p r₂).iso.e
      = fun x => r₁.iso.e (p.iso.symm.e (r₂.iso.e x)) := rfl
  rw [hcomp]
  have hsplit : (ctrenum cp₂).map (fun x => r₁.iso.e (p.iso.symm.e (r₂.iso.e x)))
      = (((ctrenum cp₂).map r₂.iso.e).map p.iso.symm.e).map r₁.iso.e := by
    rw [List.map_map, List.map_map]; rfl
  rw [hsplit, h₂, hp, h₁]

end FlipRel2

/-! ### Same index list, same contract -/

/-- **Same indices, same contract**, for an arbitrary map of darts: if the map carries the edge
transversal of `cp'` onto that of `cp` and the two transversals have the same size, then it
carries the contract selected by an index list onto the contract selected by the same index
list.  One flip, two flips and a change of presentation are all instances. -/
theorem map_cfcontract_of_ctrenum {cp cp' : CProg} (f : (cpmap cp').Dart → (cpmap cp).Dart)
    (hc : (ctrenum cp').map f = ctrenum cp) (hsz : ctrmsize cp' = ctrmsize cp)
    (b b' : Bool) (idx : List ℕ) :
    (cfcontract ⟨b', idx, cp'⟩).map f = cfcontract ⟨b, idx, cp⟩ := by
  change (listMask (ctrmask _ idx) (ctrenum _)).map _ = listMask (ctrmask _ idx) (ctrenum _)
  rw [← listMask_map, hc, ctrmask, ctrmask, hsz]

end FourColor
