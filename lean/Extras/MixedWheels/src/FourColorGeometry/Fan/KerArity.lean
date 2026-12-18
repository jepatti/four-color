import FourColorGeometry.Fan.RingArity
import Lean632.LiftCheckB5X

/-!
# A kernel-arity tracker for construction programs

`kerAr cp` lists the numbers of sides of the kernel faces of `cpmap cp`, in the order of the
port's transversal `cpker cp`.  A kernel face is born at an `H` step, from the second ring
face, with one more side than that ring face had; later steps do not touch it.
`kerAr_sound`: for every configuration program it is `(cpker cp).map arity`.

`exemptAt_ok` turns this into the side condition of `LemmaB5X`: the faces at kernel positions
whose tracked arity is not five are kernel faces that are not pentagons.
-/

namespace FourColor

open private arity_icpY_of_not arity_icpH_of_point arity_icpH_of_not from FourColor.CfQuiz
open private cpmap_simple' cpmap_proper' from FourColor.CfMap

/-- The tracker: arities of the kernel faces of `cpmap cp`, in `cpker` order. -/
def kerAr : CProg → List ℕ
  | [] => []
  | .R _ :: cp => kerAr cp
  | .Y :: cp => kerAr cp
  | .H :: cp => ((ringAr cp).getD 1 0 + 1) :: kerAr cp
  | _ :: _ => []

theorem kerAr_sound : ∀ cp : CProg, (cp = [] ∨ ConfigProg cp) →
    (cpker cp).map (cpmap cp).map.arity = kerAr cp := by
  intro cp
  induction cp with
  | nil => intro _; rfl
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
    have hsimpL := cpmap_simple' cp hcp'
    have hring : M.cpring = M.map.node M.point :: M.point :: M.cpring.drop 2 :=
      Hypermap.head_proper_cpring hp
    -- kernel darts are on no ring face
    have hoff : ∀ x ∈ cpker cp, ∀ z ∈ M.cpring, ¬ M.map.CFace x z := by
      intro x hx z hz hc
      have := (List.pairwise_append.mp hsimpL).2.2 z hz x hx
      exact this hc.symm
    cases s with
    | R n => exact IH
    | Y =>
      show ((cpker cp).map fun x => M.icpY x).map M.ecpY.map.arity = kerAr cp
      rw [← IH, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      exact arity_icpY_of_not M hp
        (hoff x hx _ (by rw [hring]; simp)) (hoff x hx _ (by rw [hring]; simp))
    | H =>
      have hne : cp ≠ [] := by
        rintro rfl; exact absurd hcfg.2 (by simp)
      have hlong : M.Long := cfmap_long (hcfg.of_cons hne)
      have hfe : M.map.face (M.map.edge M.point) = M.map.node⁻¹ M.point := by
        rw [Equiv.Perm.eq_inv_iff_eq]; exact M.map.edgeK _
      have hring3 : M.cpring = M.map.node M.point :: M.point :: M.map.node⁻¹ M.point ::
          M.cpring.drop 3 := by
        have := Hypermap.head_long_cpring hlong; rw [hfe] at this; exact this
      have hsimp : M.map.Simple M.cpring := (Hypermap.simple_append.mp hsimpL).1
      have hs := hsimp
      rw [hring3] at hs
      simp only [Hypermap.Simple, List.pairwise_cons, List.mem_cons] at hs
      obtain ⟨hat, hbt, -, -⟩ := hs
      have hab : ¬ M.map.CFace (M.map.node M.point) M.point := hat _ (Or.inl rfl)
      have hbc : ¬ M.map.CFace M.point (M.map.node⁻¹ M.point) := hbt _ (Or.inl rfl)
      have h1 : M.cpring[1]? = some M.point := by rw [hring3]; rfl
      have hker : cpker (.H :: cp) = (M.point :: cpker cp).map fun y => M.icpH y := by
        rw [cpker]
        split
        · next h => rw [h1] at h; cases h
        · next x h => rw [h1] at h; cases h; rfl
      have hra : (ringAr cp).getD 1 0 = M.map.arity M.point := by
        rw [← ringAr_sound cp hcp', hring3]; rfl
      show (cpker (.H :: cp)).map M.ecpH.map.arity = ((ringAr cp).getD 1 0 + 1) :: kerAr cp
      rw [hker, List.map_cons, List.map_cons, hra, ← IH, List.map_map]
      refine congrArg₂ _ ?_ ?_
      · exact arity_icpH_of_point M hp (fun h => hab h.symm) (Equiv.Perm.SameCycle.refl _ _) hbc
      · refine List.map_congr_left fun x hx => ?_
        exact arity_icpH_of_not M hp (hoff x hx _ (by rw [hring3]; simp))
          (hoff x hx _ (by rw [hring3]; simp)) (hoff x hx _ (by rw [hring3]; simp))
    | _ => exact absurd (hcfg.1 _ List.mem_cons_self) (by simp [CpStep.IsConfig])

/-- **The exempt faces are kernel faces that are not pentagons**, when each exempt position
is a kernel position whose tracked arity is not five. -/
theorem exemptAt_ok {cp : CProg} (hcfg : ConfigProg cp) {ex : List ℕ}
    (hex : ∀ s ∈ ex, cprsize cp ≤ s ∧ (kerAr cp).getD (s - cprsize cp) 5 ≠ 5) :
    ∀ a, exemptAt cp ex a →
      (cpmap cp).map.Kernel (cpmap cp).cpring.reverse a ∧ (cpmap cp).map.arity a ≠ 5 := by
  rintro a ⟨s, hs, z, hz, haz⟩
  obtain ⟨hRs, har⟩ := hex s hs
  have hlen : (cpmap cp).cpring.length = cprsize cp := size_ring_cpmap cp
  rw [List.getElem?_append_right (by omega), hlen] at hz
  have hzk : z ∈ cpker cp := List.mem_of_getElem? hz
  have hsimple := cpmap_simple hcfg
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, haw⟩
    exact (List.pairwise_append.mp hsimple).2.2 w (List.mem_reverse.mp hw) z hzk
      (haw.symm.trans haz)
  · rw [Hypermap.arity_cface _ haz]
    have hs' := kerAr_sound cp (Or.inr hcfg)
    have : (kerAr cp)[s - cprsize cp]? = some ((cpmap cp).map.arity z) := by
      rw [← hs', List.getElem?_map, hz]; rfl
    rw [List.getD_eq_getElem?_getD, this] at har
    exact har

end FourColor

