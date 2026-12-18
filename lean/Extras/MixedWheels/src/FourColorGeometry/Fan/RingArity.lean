import FourColor.CfQuiz

/-!
# A ring-arity tracker for construction programs

`ringAr cp` computes, by a fold over the program, the arities of the faces met by the
ring of `cpmap cp`, in ring order.  `ringAr_sound`: for the empty program and every
configuration program it is exactly `(cpmap cp).cpring.map arity`.  Unlike the port's
quiz compiler it has no bound on the arity of kernel faces, so it gives the ring-arity
part of `Embeddable` for configurations whose hub has 12 or more sides.
-/

namespace FourColor

open private arity_icpY_of_node arity_icpY_of_point arity_icpY_of_not arity_ecpY_X
  arity_icpH_of_node arity_icpH_of_point arity_icpH_of_node_inv arity_icpH_of_not arity_ecpH_X
  arity_cpmap0 from FourColor.CfQuiz

/-- One step of the tracker. -/
def ringArStep : CpStep → List ℕ → List ℕ
  | .R n, l => l.rotate n
  | .Y, a :: b :: t => (a + 1) :: 2 :: (b + 1) :: t
  | .H, a :: b :: c :: t => (a + 1) :: 3 :: (c + 1) :: t
  | _, l => l

/-- The tracker: ring arities of `cpmap cp`. -/
def ringAr : CProg → List ℕ
  | [] => [1, 1]
  | s :: cp => ringArStep s (ringAr cp)


open private cpmap_simple' cpmap_proper' from FourColor.CfMap

theorem ringAr_sound : ∀ cp : CProg, (cp = [] ∨ ConfigProg cp) →
    (cpmap cp).cpring.map (cpmap cp).map.arity = ringAr cp := by
  intro cp
  induction cp with
  | nil =>
    intro _
    show (cpmap []).cpring.map (cpmap []).map.arity = [1, 1]
    have e : (cpmap []).cpring = ([false, true] : List Bool) := PointedMap.cpring_cpmap0
    rw [e]
    show [(cpmap []).map.arity false, (cpmap []).map.arity true] = [1, 1]
    rw [arity_cpmap0, arity_cpmap0]
  | cons s cp ih =>
    intro hcp
    have hcfg : ConfigProg (s :: cp) := hcp.resolve_left (List.cons_ne_nil _ _)
    have hcp' : cp = [] ∨ ConfigProg cp := by
      by_cases he : cp = []
      · exact Or.inl he
      · exact Or.inr (hcfg.of_cons he)
    have IH := ih hcp'
    set M := cpmap cp with hM
    have hp : M.Proper := cpmap_proper' cp hcp'
    have hsimp : M.map.Simple M.cpring :=
      (Hypermap.simple_append.mp (cpmap_simple' cp hcp')).1
    have hring : M.cpring = M.map.node M.point :: M.point :: M.cpring.drop 2 :=
      Hypermap.head_proper_cpring hp
    cases s with
    | R n =>
      show (M.ecpR n).cpring.map (M.ecpR n).map.arity = (ringAr cp).rotate n
      rw [← IH]
      show (M.map.cpring (M.map.ecpRPoint M.point n)).map M.map.arity = _
      rw [Hypermap.cpring_ecpR, List.map_rotate]
      rfl
    | Y =>
      show M.ecpY.cpring.map M.ecpY.map.arity = ringArStep .Y (ringAr cp)
      rw [← IH, PointedMap.cpring_ecpY']
      have hs := hsimp
      rw [hring] at hs ⊢
      simp only [Hypermap.Simple, List.pairwise_cons, List.mem_cons] at hs
      obtain ⟨hat, hbt, -⟩ := hs
      have hab' : ¬ M.map.CFace (M.map.node M.point) M.point := hat _ (Or.inl rfl)
      simp only [List.tail_cons, List.map_cons, List.map_map, ringArStep]
      refine congrArg₂ _ ?_ (congrArg₂ _ (arity_ecpY_X M hp) ?_)
      · rw [Hypermap.arity_cface _ (PointedMap.cface_node_ecpY' M)]
        exact arity_icpY_of_node M hp (Equiv.Perm.SameCycle.refl _ _) hab'
      rw [List.map_cons, List.map_map]
      refine congrArg₂ _ ?_ ?_
      · exact arity_icpY_of_point M hp (fun h => hab' h.symm) (Equiv.Perm.SameCycle.refl _ _)
      · refine List.map_congr_left fun x hx => ?_
        exact arity_icpY_of_not M hp (fun h => hat x (Or.inr hx) h.symm) (fun h => hbt x hx h.symm)
    | H =>
      have hne : cp ≠ [] := by
        rintro rfl; exact absurd hcfg.2 (by simp)
      have hlong : M.Long := cfmap_long (hcfg.of_cons hne)
      have hfe : M.map.face (M.map.edge M.point) = M.map.node⁻¹ M.point := by
        rw [Equiv.Perm.eq_inv_iff_eq]; exact M.map.edgeK _
      have hring3 : M.cpring = M.map.node M.point :: M.point :: M.map.node⁻¹ M.point ::
          M.cpring.drop 3 := by
        have := Hypermap.head_long_cpring hlong; rw [hfe] at this; exact this
      show M.ecpH.cpring.map M.ecpH.map.arity = ringArStep .H (ringAr cp)
      rw [← IH, PointedMap.cpring_ecpH' M hp]
      have hs := hsimp
      rw [hring3] at hs ⊢
      simp only [Hypermap.Simple, List.pairwise_cons, List.mem_cons] at hs
      obtain ⟨hat, hbt, hct, -⟩ := hs
      have hab : ¬ M.map.CFace (M.map.node M.point) M.point := hat _ (Or.inl rfl)
      have hac : ¬ M.map.CFace (M.map.node M.point) (M.map.node⁻¹ M.point) :=
        hat _ (Or.inr (Or.inl rfl))
      have hbc : ¬ M.map.CFace M.point (M.map.node⁻¹ M.point) := hbt _ (Or.inl rfl)
      simp only [List.drop_succ_cons, List.drop_zero, ringArStep]
      refine congrArg₂ _ ?_ (congrArg₂ _ (arity_ecpH_X M hp) ?_)
      · rw [Hypermap.arity_cface _ (PointedMap.cface_node_ecpH' M hp)]
        exact arity_icpH_of_node M hp (Equiv.Perm.SameCycle.refl _ _) hab hac
      erw [List.map_cons, List.map_map]
      refine congrArg₂ _ ?_ ?_
      · exact arity_icpH_of_node_inv M hp (fun h => hac h.symm) (fun h => hbc h.symm)
          (Equiv.Perm.SameCycle.refl _ _)
      · refine List.map_congr_left fun x hx => ?_
        exact arity_icpH_of_not M hp (fun h => hat x (Or.inr (Or.inr hx)) h.symm)
          (fun h => hbt x (Or.inr hx) h.symm) (fun h => hct x hx h.symm)
    | _ => exact absurd (hcfg.1 _ List.mem_cons_self) (by simp [CpStep.IsConfig])

end FourColor

namespace FourColor

/-- **Embeddability without the quiz.**  A configuration program whose tracked ring
arities lie in `3..6` and whose kernel passes the port's radius-2 mask check gives an
embeddable configuration map, whatever the arities of its kernel faces. -/
theorem embeddable_of_ringAr {cp : CProg} (hcp : ConfigProg cp)
    (har : ∀ a ∈ ringAr cp, 3 ≤ a ∧ a ≤ 6) (hr2 : cpradius2 cp (cpksize cp) = true) :
    (cpmap cp).map.Embeddable (cpmap cp).cpring.reverse := by
  have hcub : CubicProg cp := hcp.cubicProg
  have hUr : (cpmap cp).map.Simple (cpmap cp).cpring :=
    (Hypermap.simple_append.mp (cpmap_simple hcp)).1
  have hqc : (cpmap cp).map.CubicOn {x | x ∉ (cpmap cp).cpring} := cpmap_cubic hcub
  have hsound := ringAr_sound cp (Or.inr hcp)
  have hset : {x : (cpmap cp).Dart | (cpmap cp).map.Kernel (cpmap cp).cpring.reverse x}
      = {x | (cpmap cp).map.Kernel (cpmap cp).cpring x} := by
    ext x
    exact not_congr Hypermap.fband_reverse
  refine ⟨⟨⟨⟨⟨cpmap_plain hcub, ⟨?_, ?_⟩⟩,
    Hypermap.isCyclicChain_reverse_cpring, ?_⟩, cpmap_connected hcub⟩,
    Hypermap.simple_reverse.mpr hUr, cpmap_planar hcub, cpmap_bridgeless hcub⟩,
    ?_, ?_⟩
  · exact fun x hx => hqc.node_node_node x fun hc => hx (List.mem_reverse.mpr hc)
  · exact fun x hx => hqc.node_ne x fun hc => hx (List.mem_reverse.mpr hc)
  · exact List.nodup_reverse.mpr Hypermap.nodup_cpring
  · intro x hx
    have hx' := List.mem_reverse.mp hx
    have hm : (cpmap cp).map.arity x ∈ ringAr cp := by
      rw [← hsound]; exact List.mem_map_of_mem hx'
    exact ⟨(har _ hm).1, (har _ hm).2⟩
  · rw [hset]
    exact radius2_of_cpradius2 hcp _ le_rfl hr2

end FourColor
