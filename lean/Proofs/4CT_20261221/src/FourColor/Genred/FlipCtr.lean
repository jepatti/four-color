import FourColor.Genred.FlipOKProg
import FourColor.CfContract

set_option autoImplicit false

/-!
# The contract of the flipped configuration is the contract of the configuration

`FlipRel.run` carries the port's edge transversal `ctrenum` of the flipped program onto that of
the program, entry by entry.  So a contract given by the SAME index list in both programs
corresponds under the isomorphism, and every configuration-side hypothesis of the chord
reduction step can be stated (and decided with the port's tools) for `cfcontract` of K itself.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

namespace Hypermap
variable {D : Type*} [Finite D] [DecidableEq D] {G : Hypermap D} {x₀ d : D}

private theorem ne_of_cnode' {a b z : D} (ha : G.CNode x₀ a) (hb : G.CNode b z)
    (hx : ¬ G.CNode x₀ b) : z ≠ a := by
  rintro rfl
  exact hx (ha.trans hb.symm)

/-- `flipSigma` after an `N` step, in closed form. -/
theorem flipSigma_ecpN (h1 : ¬ G.CNode x₀ d) (h2 : ¬ G.CNode x₀ (G.edge d)) :
    ∀ u, (ecpNMap G x₀).flipSigma (.icp d) u = match u with
      | .X => .X | .Xe => .Xe | .icp y => .icp (G.flipSigma d y) := by
  have r0 : G.CNode x₀ x₀ := Perm.SameCycle.refl _ _
  have r1 : G.CNode x₀ (G.node x₀) := r0.apply_right
  have rm : G.CNode x₀ (G.node⁻¹ x₀) := (Perm.sameCycle_apply_right (f := G.node)).mp (by simpa using r0)
  have c0 : G.CNode d d := Perm.SameCycle.refl _ _
  have c1 : G.CNode d (G.node d) := c0.apply_right
  have c2 : G.CNode d (G.node (G.node d)) := c1.apply_right
  have c3 : G.CNode d (G.node (G.node (G.node d))) := c2.apply_right
  have b0 : G.CNode (G.edge d) (G.edge d) := Perm.SameCycle.refl _ _
  have b1 : G.CNode (G.edge d) (G.node (G.edge d)) := b0.apply_right
  have b2 : G.CNode (G.edge d) (G.node (G.node (G.edge d))) := b1.apply_right
  have b3 : G.CNode (G.edge d) (G.node (G.node (G.node (G.edge d)))) := b2.apply_right
  have hfix : ∀ {z}, G.CNode x₀ z → G.flipSigma d z = z := fun {z} hz =>
    flipSigma_fix G d (fun hc => h1 (hz.trans hc.symm)) (fun hc => h2 (hz.trans hc.symm))
  have hfixi : ∀ {z}, G.CNode x₀ z → (G.flipSigma d)⁻¹ z = z := fun {z} hz => by
    rw [Perm.inv_eq_iff_eq, hfix hz]
  have n0 := ne_of_cnode' r0 c0 h1
  have n1 := ne_of_cnode' r0 c1 h1
  have n2 := ne_of_cnode' r0 c2 h1
  have n2' := ne_of_cnode' r0 c3 h1
  have n3 := ne_of_cnode' r0 b0 h2
  have n4 := ne_of_cnode' r0 b1 h2
  have n5 := ne_of_cnode' r0 b2 h2
  have n5' := ne_of_cnode' r0 b3 h2
  have q1 : (ecpNMap G x₀).fa1 (.icp d) = .icp (G.fa1 d) := by
    simp [fa1, ecpNNode, n0, n2]
  have q2 : (ecpNMap G x₀).fa2 (.icp d) = .icp (G.fa2 d) := by
    simp [fa2, ecpNNode, n0, n1, n2, n2']
  have q3 : (ecpNMap G x₀).fed (.icp d) = .icp (G.fed d) := by
    simp [fed, ecpEdge]
  have q4 : (ecpNMap G x₀).fb1 (.icp d) = .icp (G.fb1 d) := by
    simp [fb1, ecpNNode, ecpEdge, n3, n5]
  have q5 : (ecpNMap G x₀).fb2 (.icp d) = .icp (G.fb2 d) := by
    simp [fb2, ecpNNode, ecpEdge, n3, n4, n5, n5']
  intro u
  exact flipSigma_map (f := EcpDart.icp) (fun _ _ e => by simpa using e) q1 q2 q3 q4 q5 rfl u
    |>.elim (fun ⟨y, hy, e⟩ => by subst hy; simpa using e)
      (fun ⟨hu, e⟩ => by
        cases u with
        | X => simpa using e
        | Xe => simpa using e
        | icp y => exact absurd rfl (hu y))

end Hypermap

namespace FlipRel
variable {M Mf : PointedMap} {d : M.Dart}

theorem sigma_ring (r : FlipRel M Mf d) {z : M.Dart} (hz : z ∈ M.cpring) :
    M.map.flipSigma d z = z := by
  have hx := mem_cpring.mp hz
  exact flipSigma_fix M.map d (fun hc => r.c1 (hx.trans hc.symm)) (fun hc => r.c2 (hx.trans hc.symm))

/-- The isomorphism carries `node point` to `node point`. -/
theorem node_point (r : FlipRel M Mf d) :
    r.iso.e (Mf.map.node Mf.point) = M.map.node M.point := by
  rw [r.iso.node, r.point, flip_node_apply,
    r.sigma_ring (mem_cpring.mpr (Perm.SameCycle.refl _ _))]

/-- After an `H` step, the isomorphism carries `face point` to `face point`. -/
theorem face_point_ecpH (r : FlipRel M Mf d) :
    r.ecpH.iso.e (Mf.ecpH.map.face Mf.ecpH.point) = M.ecpH.map.face M.ecpH.point := by
  rw [r.ecpH.iso.face, r.ecpH.point]
  change (M.ecpH.map.flipSigma _)⁻¹ (M.ecpH.map.face M.ecpH.point) = _
  rw [Perm.inv_eq_iff_eq]
  -- `face X = icp X` in the `H` map, and `flipSigma` fixes it
  change _ = (ecpNMap M.ecpY.map M.ecpY.point).flipSigma (.icp (.icp (.icp d)))
    (.icp (.X : M.ecpY.Dart))
  rw [flipSigma_ecpN r.ecpY.c1 r.ecpY.c2]
  change _ = EcpDart.icp ((ecpNMap M.ecpU.map M.ecpU.point).flipSigma (.icp (.icp d)) .X)
  rw [flipSigma_ecpN r.ecpU.c1 r.ecpU.c2]
  rfl

/-- **One step carries the edge transversal.** -/
theorem step_ctrenum {cp cpf : CProg} {d : (cpmap cp).Dart} (s : CpStep) (hs : s.IsConfig)
    (r : FlipRel (cpmap cp) (cpmap cpf) d) (hne : cp ≠ []) (hnef : cpf ≠ [])
    (hc : (ctrenum cpf).map r.iso.e = ctrenum cp) :
    (ctrenum (s :: cpf)).map (r.step s hs).iso.e = ctrenum (s :: cp) := by
  obtain ⟨s1, t1, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨s2, t2, rfl⟩ := List.exists_cons_of_ne_nil hnef
  cases s with
  | R n => exact hc
  | Y =>
    rw [ctrenum_Y_cons, ctrenum_Y_cons, List.map_map]
    have : (r.step .Y hs).iso.e ∘ injcpStep .Y (s2 :: t2) = injcpStep .Y (s1 :: t1) ∘ r.iso.e :=
      funext fun y => r.step_iso .Y hs y
    rw [this, ← List.map_map, List.map_cons, hc, r.node_point]
  | H =>
    rw [ctrenum_H, ctrenum_H, List.map_cons, List.map_map]
    have : (r.step .H hs).iso.e ∘ injcpStep .H (s2 :: t2) = injcpStep .H (s1 :: t1) ∘ r.iso.e :=
      funext fun y => r.step_iso .H hs y
    rw [this, ← List.map_map]
    simp only [List.map_cons, hc, r.node_point, r.point]
    congr 1
    exact r.face_point_ecpH
  | R' => exact absurd hs (by simp [CpStep.IsConfig])
  | U => exact absurd hs (by simp [CpStep.IsConfig])
  | K => exact absurd hs (by simp [CpStep.IsConfig])
  | A => exact absurd hs (by simp [CpStep.IsConfig])

/-- **A configuration program carries the edge transversal.** -/
theorem run_ctrenum : ∀ (cp1 : CProg) (h1 : ∀ s ∈ cp1, s.IsConfig) {cp cpf : CProg}
    {d : (cpmap cp).Dart} (r : FlipRel (cpmap cp) (cpmap cpf) d) (_ : cp ≠ []) (_ : cpf ≠ [])
    (_ : (ctrenum cpf).map r.iso.e = ctrenum cp),
    (ctrenum (cp1.reverseAux cpf)).map (r.run cp1 h1).iso.e = ctrenum (cp1.reverseAux cp)
  | [], _, _, _, _, _, _, _, hc => hc
  | s :: cp1, h1, _, _, _, r, hne, hnef, hc =>
      run_ctrenum cp1 (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
        (r.step s (h1 s (List.mem_cons_self ..))) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        (r.step_ctrenum s (h1 s (List.mem_cons_self ..)) hne hnef hc)

end FlipRel

/-! ### Size of the transversal, and its last entry -/

theorem ctrmsize_cons_congr (s : CpStep) {cp cp' : CProg} (h : cp ≠ []) (h' : cp' ≠ [])
    (e : ctrmsize cp = ctrmsize cp') : ctrmsize (s :: cp) = ctrmsize (s :: cp') := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  obtain ⟨a', t', rfl⟩ := List.exists_cons_of_ne_nil h'
  cases s <;> simp [ctrmsize, e]

theorem ctrmsize_reverseAux_congr : ∀ (cp1 : CProg) {cp cp' : CProg}, cp ≠ [] → cp' ≠ [] →
    ctrmsize cp = ctrmsize cp' → ctrmsize (cp1.reverseAux cp) = ctrmsize (cp1.reverseAux cp')
  | [], _, _, _, _, e => e
  | s :: cp1, _, _, h, h', e =>
      ctrmsize_reverseAux_congr cp1 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        (ctrmsize_cons_congr s h h' e)

/-- The transversal of a longer program ends with the image of the transversal it started
from. -/
theorem ctrenum_reverseAux : ∀ (cp1 : CProg) (_ : ∀ s ∈ cp1, s.IsConfig) {cp : CProg}, cp ≠ [] →
    ∃ pre, ctrenum (cp1.reverseAux cp) = pre ++ (ctrenum cp).map (injcp cp1 cp)
  | [], _, cp, _ => ⟨[], by
      rw [List.nil_append]; exact (List.map_id _).symm⟩
  | s :: cp1, h1, cp, hne => by
      obtain ⟨pre, hpre⟩ := ctrenum_reverseAux cp1 (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
        (cp := s :: cp) (List.cons_ne_nil _ _)
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hs := h1 s (List.mem_cons_self ..)
      obtain ⟨pre2, hpre2⟩ : ∃ pre2, ctrenum (s :: a :: t)
          = pre2 ++ (ctrenum (a :: t)).map (injcpStep s (a :: t)) := by
        cases s with
        | R n => exact ⟨[], by rw [List.nil_append, ctrenum_R]; exact (List.map_id _).symm⟩
        | Y => exact ⟨[injcpStep .Y (a :: t) ((cpmap (a :: t)).map.node (cpmap (a :: t)).point)],
            by rw [ctrenum_Y_cons]; rfl⟩
        | H => exact ⟨[(cpmap (.H :: a :: t)).map.face (cpmap (.H :: a :: t)).point,
              injcpStep .H (a :: t) ((cpmap (a :: t)).map.node (cpmap (a :: t)).point),
              injcpStep .H (a :: t) (cpmap (a :: t)).point], by rw [ctrenum_H]; rfl⟩
        | R' => exact absurd hs (by simp [CpStep.IsConfig])
        | U => exact absurd hs (by simp [CpStep.IsConfig])
        | K => exact absurd hs (by simp [CpStep.IsConfig])
        | A => exact absurd hs (by simp [CpStep.IsConfig])
      refine ⟨pre ++ pre2.map (injcp cp1 (s :: a :: t)), ?_⟩
      change ctrenum (cp1.reverseAux (s :: a :: t)) = _
      rw [hpre, hpre2, List.map_append, List.map_map, ← List.append_assoc]
      rfl

theorem listMask_append_singleton_false {α : Type*} : ∀ (m : List Bool) (l : List α) (x : α),
    m.length = l.length + 1 → m.getLast? = some false → ∀ y ∈ listMask m (l ++ [x]), y ∈ l
  | [], _, _, h, _ => by simp at h
  | b :: m, [], x, h, hl => by
      have hm : m = [] := List.length_eq_zero_iff.mp (by simpa using h)
      subst hm
      have hb : b = false := by simpa using hl
      subst hb
      intro y hy; simp [listMask] at hy
  | b :: m, a :: l, x, h, hl => by
      have hm : m ≠ [] := by
        intro e; subst e; simp at h
      have hl' : m.getLast? = some false := by
        rwa [List.getLast?_cons_of_ne_nil hm] at hl
      have ih := listMask_append_singleton_false m l x (by simpa using h) hl'
      intro y hy
      cases b with
      | true =>
        rcases List.mem_cons.mp (by simpa [listMask] using hy) with e | hy'
        · exact e ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih y hy')
      | false => exact List.mem_cons_of_mem _ (ih y (by simpa [listMask] using hy))

theorem getLast?_ctrmaskRec (cci : List ℕ) : ∀ (n i : ℕ),
    (ctrmaskRec cci i (n + 1)).getLast? = some (decide (i + n ∈ cci))
  | 0, i => by simp [ctrmaskRec]
  | n + 1, i => by
      rw [ctrmaskRec, List.getLast?_cons_of_ne_nil (by simp [ctrmaskRec]),
        getLast?_ctrmaskRec cci n (i + 1)]
      congr 3; omega

namespace Seed

theorem ctrenum_seed : ctrenum [.Y, .Y] = [dedge dg] := by
  rw [ctrenum_Y_cons]
  change [EcpDart.icp (EcpDart.icp (GT.node .X))] = _
  rw [GT_node]; rfl

/-- At the seed the isomorphism carries the transversal of the rotated diamond onto that of
the diamond. -/
theorem seed_ctrenum : (ctrenum [.R 3, .Y, .Y]).map seedRel.iso.e = ctrenum [.Y, .Y] := by
  rw [ctrenum_R, ctrenum_seed]; rfl

variable (cp1 : CProg) (h : ∀ s ∈ cp1, s.IsConfig)
include h

/-- **The isomorphism of `progRel` carries the edge transversal of K^f onto that of K.** -/
theorem map_ctrenum : (ctrenum (cp1.reverseAux [.R 3, .Y, .Y])).map (progRel cp1 h).iso.e
    = ctrenum (cp1.reverseAux [.Y, .Y]) :=
  seedRel.run_ctrenum cp1 h (by simp) (by simp) seed_ctrenum

omit h in
theorem ctrmsize_flipped :
    ctrmsize (cp1.reverseAux [.R 3, .Y, .Y]) = ctrmsize (cp1.reverseAux [.Y, .Y]) :=
  ctrmsize_reverseAux_congr cp1 (by simp) (by simp) rfl

/-- **Same indices, same contract**: the contract of K^f with index list `idx` is carried onto
the contract of K with the same index list. -/
theorem map_cfcontract (b b' : Bool) (idx : List ℕ) :
    (cfcontract ⟨b', idx, cp1.reverseAux [.R 3, .Y, .Y]⟩).map (progRel cp1 h).iso.e
      = cfcontract ⟨b, idx, cp1.reverseAux [.Y, .Y]⟩ := by
  change (listMask (ctrmask _ idx) (ctrenum _)).map _ = listMask (ctrmask _ idx) (ctrenum _)
  rw [← listMask_map, map_ctrenum, ctrmask, ctrmask, ctrmsize_flipped]

/-- The edge mate of the flipped dart is the last entry of the transversal of K. -/
theorem ctrenum_last : ∃ pre, ctrenum (cp1.reverseAux [.Y, .Y])
    = pre ++ [(cpmap (cp1.reverseAux [.Y, .Y])).map.edge (injcp cp1 [.Y, .Y] dg)] := by
  obtain ⟨pre, hpre⟩ := ctrenum_reverseAux cp1 h (cp := [.Y, .Y]) (by simp)
  refine ⟨pre, ?_⟩
  have he : injcp cp1 [.Y, .Y] (dedge dg)
      = (cpmap (cp1.reverseAux [.Y, .Y])).map.edge (injcp cp1 [.Y, .Y] dg) :=
    edge_injcp cp1 (fun s hs => (h s hs).isCubic) [.Y, .Y] dg
  rw [hpre, ctrenum_seed]
  show pre ++ [injcp cp1 [.Y, .Y] (dedge dg)] = _
  rw [he]

omit h in
/-- If the transversal ends with the edge mate of `x` and the last index is not listed, `x` is
not in the edge closure of the contract. -/
theorem notMem_of_last {cp : CProg} (hcfg : ConfigProg cp) (x : (cpmap cp).Dart)
    (pre : List (cpmap cp).Dart) (hpre : ctrenum cp = pre ++ [(cpmap cp).map.edge x])
    (b : Bool) (idx : List ℕ) (hidx : ctrmsize cp - 1 ∉ idx) :
    x ∉ (cpmap cp).map.insertE (cfcontract ⟨b, idx, cp⟩) := by
  have hplain : (cpmap cp).map.Plain := cpmap_plain hcfg.cubicProg
  have hlen : ctrmsize cp = pre.length + 1 := by
    rw [← length_ctrenum, hpre]; simp
  have hsub : ∀ y ∈ cfcontract ⟨b, idx, cp⟩, y ∈ pre := by
    change ∀ y ∈ listMask (ctrmask cp idx) (ctrenum cp), y ∈ pre
    rw [hpre]
    refine listMask_append_singleton_false _ _ _ (by rw [length_ctrmask, hlen]) ?_
    rw [ctrmask, hlen, getLast?_ctrmaskRec]
    have : pre.length ∉ idx := by
      have := hidx; rw [hlen] at this; simpa using this
    simp [this]
  intro hm
  have hm1 : x ∈ (cpmap cp).map.insertE pre := insertE_mono _ hsub hm
  have hnd := uniq_ctrenum hcfg
  rw [hpre, insertE_append, insertE_append, List.nodup_append] at hnd
  have hx : x ∈ (cpmap cp).map.insertE [(cpmap cp).map.edge x] := by
    have e := (plain_iff.mp hplain).1 x
    simp [e]
  exact (List.nodup_append.mp hnd.2.1).2.2 x hm1 x hx rfl

/-- **`hd`**: the flipped E-link is not contracted when the last index is not in the list. -/
theorem dK_notMem_insertE (b : Bool) (idx : List ℕ)
    (hidx : ctrmsize (cp1.reverseAux [.Y, .Y]) - 1 ∉ idx) :
    injcp cp1 [.Y, .Y] dg ∉ (cpmap (cp1.reverseAux [.Y, .Y])).map.insertE
      (cfcontract ⟨b, idx, cp1.reverseAux [.Y, .Y]⟩) := by
  have hcfg : ConfigProg (cp1.reverseAux [.Y, .Y]) := by
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [List.reverseAux_eq, List.mem_append, List.mem_reverse] at hs
      rcases hs with hs | hs
      · exact h s hs
      · have : s = .Y := by simpa using hs
        subst this; trivial
    · rw [List.reverseAux_eq]; simp
  obtain ⟨pre, hpre⟩ := ctrenum_last cp1 h
  exact notMem_of_last hcfg _ pre hpre b idx hidx

end Seed
end FourColor
