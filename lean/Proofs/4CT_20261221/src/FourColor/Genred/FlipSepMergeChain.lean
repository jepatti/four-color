import FourColor.Genred.Seed2
import FourColor.Genred.FlipSepMergeTrace
import FourColor.Genred.FlipTwoCtr
import FourColor.Genred.FlipOKProg

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# One separating flip and one merge, for every program built on the hexagon seed

The reducers G3, G4.  For a configuration program
`cp = cp1.reverseAux [.Y, .R 1, .Y, .R 2, .Y, .Y]` the two flipped E-links are
`mD = injcp cp1 _ d1S` (the MERGED one: flip it and contract the new E-link) and
`sD = injcp cp1 _ d2S` (the separating one).  The twice flipped map is presented by
`cp₂ = cp1.reverseAux [.R 4, .Y, .Y, .R 2, .R 3, .Y, .Y]`, and the contracted E-link is entry
`ctrmsize cp₂ - 3` of its edge transversal.

`not_embed_sepMerge`: such a configuration never embeds in a minimal counter-example, given
dart-level facts about `cp` and ONE ordinary contract check on `cp₂`.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

namespace PIso

/-- A program commutes with the dart injection. -/
theorem run_iso : ∀ (cp1 : CProg) (h : ∀ s ∈ cp1, s.IsConfig) {cp cp' : CProg}
    (i : PIso (cpmap cp) (cpmap cp')) (y : (cpmap cp).Dart),
    (i.run cp1 h).iso.e (injcp cp1 cp y) = injcp cp1 cp' (i.iso.e y)
  | [], _, _, _, _, _ => rfl
  | s :: cp1, h, _, _, i, y => by
      change ((i.step s _).run cp1 _).iso.e (injcp cp1 _ (injcpStep s _ y)) = _
      rw [run_iso cp1 _ (i.step s _), step_iso]
      rfl

end PIso

/-! ### A single index selects a single transversal entry -/

theorem listMask_ctrmaskRec_gt {α : Type*} (i : ℕ) : ∀ (n k : ℕ) (l : List α), i < k →
    listMask (ctrmaskRec [i] k n) l = []
  | 0, _, _, _ => by simp [ctrmaskRec, listMask]
  | n + 1, k, [], _ => by simp [ctrmaskRec, listMask]
  | n + 1, k, x :: l, hk => by
      have : decide (k ∈ [i]) = false := by simp; omega
      rw [ctrmaskRec, this]
      exact listMask_ctrmaskRec_gt i n (k + 1) l (by omega)

theorem listMask_ctrmaskRec_single {α : Type*} (x : α) (rest : List α) :
    ∀ (pre : List α) (i j n : ℕ), i = j + pre.length → n = pre.length + 1 + rest.length →
      listMask (ctrmaskRec [i] j n) (pre ++ x :: rest) = [x]
  | [], i, j, n, hi, hn => by
      obtain rfl : i = j := by simpa using hi
      obtain rfl : n = rest.length + 1 := by simp at hn; omega
      have : decide (i ∈ [i]) = true := by simp
      rw [ctrmaskRec, this]
      change x :: listMask _ rest = [x]
      rw [listMask_ctrmaskRec_gt i _ _ _ (by omega)]
  | a :: pre, i, j, n, hi, hn => by
      simp only [List.length_cons] at hi hn
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨pre.length + 1 + rest.length, by omega⟩
      have : decide (j ∈ [i]) = false := by simp; omega
      rw [ctrmaskRec, this]
      change listMask _ (pre ++ x :: rest) = [x]
      exact listMask_ctrmaskRec_single x rest pre i (j + 1) n' (by omega) (by omega)

namespace Seed2

/-! ### The two seed relations and the three seed facts -/

noncomputable abbrev MB₂ : PointedMap := cpmap [.R 4, .Y, .Y, .R 2, .R 3, .Y, .Y]

theorem cfgA : ∀ s ∈ [CpStep.R 2, .Y, .R 1, .Y], s.IsConfig := by
  intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl <;> trivial

theorem cfgB : ∀ s ∈ [CpStep.R 2, .Y, .Y, .R 4], s.IsConfig := by
  intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl <;> trivial

noncomputable abbrev q0 := Seed.seedRel.ecpR 2
noncomputable abbrev q1 := q0.ecpU.ecpN
noncomputable abbrev q2 := q1.ecpR 1

/-- The first flip: the hexagon `MS`, flipped at `d1S`, is `MA`. -/
noncomputable def rA : FlipRel MS MA d1S := q2.ecpU.ecpN

/-- The diagonal of the second presentation. -/
def e2B : T4 := .icp (.icp (.icp (.icp Seed.dg)))

/-- The second flip: `MB`, flipped at its seed diagonal, is `MB₂`. -/
noncomputable def rB : FlipRel MB MB₂ e2B := (q1.ecpU.ecpN).ecpR 4

theorem ecpR_iso {M Mf : PointedMap} {d : M.Dart} (r : FlipRel M Mf d) (n : ℕ) :
    (r.ecpR n).iso = r.iso := rfl

theorem flipOK_d1S : MS.map.FlipOK d1S :=
  Seed.flipOK_prog [.R 2, .Y, .R 1, .Y] cfgA

/-- **Seed fact 1**: seen in the hexagon, the second flipped E-link is `d2S`. -/
theorem second_eq : rA.iso.e (sPIso.iso.symm.e e2B) = d2S := by
  have h1 : sPIso.iso.symm.e e2B = (.icp (.icp .Xe) : T4) := by
    rw [← show sPIso.iso.e (.icp (.icp .Xe) : T4) = e2B from rfl]
    exact HIso.symm_apply _ _
  rw [h1]
  exact (FlipRel.ecpN_iso_icp q2.ecpU _).trans (congrArg EcpDart.icp
    ((FlipRel.ecpU_iso_icp q2 _).trans (congrArg EcpDart.icp (FlipRel.ecpN_iso_Xe q0.ecpU))))

/-- The first entry of the edge transversal of the twice flipped seed. -/
def c0 : T4 := .icp (.icp (.icp .Xe))

/-- **Seed fact 2**: the transversal of the twice flipped seed starts with `c0`. -/
theorem ctrenum_seed2 : ∃ (c : MB₂.Dart) (rest : List MB₂.Dart),
    ctrenum [.R 4, .Y, .Y, .R 2, .R 3, .Y, .Y] = c :: rest ∧ rest.length = 2 ∧ c = c0 := by
  have h : ctrenum [.R 4, .Y, .Y, .R 2, .R 3, .Y, .Y]
      = [EcpDart.icp (EcpDart.icp ((cpmap [.Y, .R 2, .R 3, .Y, .Y]).map.node (.X : T3))),
          EcpDart.icp (EcpDart.icp (EcpDart.icp (EcpDart.icp
            ((cpmap [.R 2, .R 3, .Y, .Y]).map.node (cpmap [.R 2, .R 3, .Y, .Y]).point)))),
          EcpDart.icp (EcpDart.icp (EcpDart.icp (EcpDart.icp (Seed.dedge Seed.dg))))] := by
    rw [ctrenum_R, ctrenum_Y_cons, ctrenum_Y_cons, ctrenum_R, ctrenum_R, Seed.ctrenum_seed]
    rfl
  rw [nodeA3] at h
  exact ⟨_, _, h, rfl, rfl⟩

/-- **Seed fact 3**: seen in the hexagon, `c0` is the first flipped E-link `d1S`. -/
theorem c0_eq : rA.iso.e (sPIso.iso.symm.e (rB.iso.e c0)) = d1S := by
  have h0 : rB.iso.e c0 = c0 := by
    exact (FlipRel.ecpN_iso_icp q1.ecpU _).trans (congrArg EcpDart.icp
      ((FlipRel.ecpU_iso_icp q1 _).trans (congrArg EcpDart.icp
        ((FlipRel.ecpN_iso_icp q0.ecpU _).trans (congrArg EcpDart.icp
          (FlipRel.ecpU_iso_Xe q0))))))
  have h1 : sPIso.iso.symm.e c0 = d1S := by
    rw [← show sPIso.iso.e d1S = c0 from rfl]
    exact HIso.symm_apply _ _
  rw [h0, h1]
  exact (FlipRel.ecpN_iso_icp q2.ecpU _).trans (congrArg EcpDart.icp
    ((FlipRel.ecpU_iso_icp q2 _).trans (congrArg EcpDart.icp
      ((FlipRel.ecpN_iso_icp q0.ecpU _).trans (congrArg EcpDart.icp
        ((FlipRel.ecpU_iso_icp q0 _).trans (congrArg EcpDart.icp
          (show Seed.seedRel.iso.e Seed.dg = Seed.dg from rfl))))))))

end Seed2

/-! ### The chain, for every program on the hexagon seed -/

namespace SepMerge
open Seed2

/-- The hexagon seed and its twice flipped presentation. -/
abbrev seedS : CProg := [.Y, .R 1, .Y, .R 2, .Y, .Y]
abbrev seedA : CProg := [.Y, .R 1, .Y, .R 2, .R 3, .Y, .Y]
abbrev seedB : CProg := [.R 4, .Y, .Y, .R 2, .Y, .Y]
abbrev seed2 : CProg := [.R 4, .Y, .Y, .R 2, .R 3, .Y, .Y]

variable (cp1 : CProg)

/-- The merged E-link of the configuration. -/
noncomputable def mD : (cpmap (cp1.reverseAux seedS)).Dart :=
  injcp cp1 seedS (show (cpmap seedS).Dart from d1S)

/-- The separating E-link of the configuration. -/
noncomputable def sD : (cpmap (cp1.reverseAux seedS)).Dart :=
  injcp cp1 seedS (show (cpmap seedS).Dart from d2S)

variable (h1 : ∀ s ∈ cp1, s.IsConfig)
include h1

theorem apart : (cpmap (cp1.reverseAux seedS)).map.FlipApart (mD cp1) (sD cp1) :=
  OffRing.apart_run cp1 h1 offRing_d1S offRing_d2S apartS

theorem flipOK_m : (cpmap (cp1.reverseAux seedS)).map.FlipOK (mD cp1) :=
  OffRing.flipOK_run cp1 h1 offRing_d1S flipOK_d1S

theorem flipOK_s : (cpmap (cp1.reverseAux seedS)).map.FlipOK (sD cp1) :=
  OffRing.flipOK_run cp1 h1 offRing_d2S flipOK_d2S

theorem off_m : OffRing (cpmap (cp1.reverseAux seedS)) (mD cp1) := OffRing.run cp1 h1 offRing_d1S
theorem off_s : OffRing (cpmap (cp1.reverseAux seedS)) (sD cp1) := OffRing.run cp1 h1 offRing_d2S

/-- **The twice flipped program presents the configuration flipped at `mD`, then at `sD`**, and
the isomorphism carries the transversal entry `ctrmsize - 3` onto `mD`. -/
theorem exists_iso (b : Bool) :
    ∃ j : HIso (cpmap (cp1.reverseAux seed2)).map
        (((cpmap (cp1.reverseAux seedS)).map.flip (mD cp1)).flip (sD cp1)),
      (cpmap (cp1.reverseAux seedS)).cpring = (cpmap (cp1.reverseAux seed2)).cpring.map j.e ∧
      (cfcontract ⟨b, [ctrmsize (cp1.reverseAux seed2) - 3], cp1.reverseAux seed2⟩).map j.e
        = [mD cp1] := by
  let r₁ : FlipRel (cpmap (cp1.reverseAux seedS)) (cpmap (cp1.reverseAux seedA)) (mD cp1) :=
    rA.run cp1 h1
  let p : PIso (cpmap (cp1.reverseAux seedA)) (cpmap (cp1.reverseAux seedB)) := sPIso.run cp1 h1
  let r₂ : FlipRel (cpmap (cp1.reverseAux seedB)) (cpmap (cp1.reverseAux seed2))
      (injcp cp1 seedB (show (cpmap seedB).Dart from e2B)) := rB.run cp1 h1
  let R := FlipRel2.comp r₁ p r₂
  have hRe : ∀ x, R.iso.e x = r₁.iso.e (p.iso.symm.e (r₂.iso.e x)) := fun _ => rfl
  have hr₁ : ∀ y, r₁.iso.e (injcp cp1 seedA y) = injcp cp1 seedS (rA.iso.e y) :=
    fun y => FlipRel.run_iso cp1 h1 rA y
  have hr₂ : ∀ y, r₂.iso.e (injcp cp1 seed2 y) = injcp cp1 seedB (rB.iso.e y) :=
    fun y => FlipRel.run_iso cp1 h1 rB y
  have hp : ∀ y, p.iso.e (injcp cp1 seedA y) = injcp cp1 seedB (sPIso.iso.e y) :=
    fun y => PIso.run_iso cp1 h1 sPIso y
  -- pulling an injected dart back along the change of presentation
  have hpull : ∀ (u : (cpmap seedA).Dart) (v : (cpmap seedB).Dart), sPIso.iso.symm.e v = u →
      p.iso.symm.e (injcp cp1 seedB v) = injcp cp1 seedA u := by
    intro u v huv
    have : p.iso.e (injcp cp1 seedA u) = injcp cp1 seedB v := by
      rw [hp, ← huv, HIso.apply_symm]
    rw [← this, HIso.symm_apply]
  have hs : (p.iso.symm.trans r₁.iso).e (injcp cp1 seedB (show (cpmap seedB).Dart from e2B))
      = sD cp1 := by
    change r₁.iso.e (p.iso.symm.e (injcp cp1 seedB (show (cpmap seedB).Dart from e2B))) = _
    rw [hpull _ _ rfl, hr₁]
    exact congrArg _ second_eq
  -- the contract
  obtain ⟨c, rest, hrest, hlen, hc0⟩ := ctrenum_seed2
  obtain ⟨pre, hpre⟩ := ctrenum_reverseAux cp1 h1 (cp := seed2) (by simp)
  rw [hrest, List.map_cons] at hpre
  have hsz : ctrmsize (cp1.reverseAux seed2)
      = pre.length + 1 + (rest.map (injcp cp1 seed2)).length := by
    rw [← length_ctrenum, hpre, List.length_append, List.length_cons]; omega
  have hc : cfcontract ⟨b, [ctrmsize (cp1.reverseAux seed2) - 3], cp1.reverseAux seed2⟩
      = [injcp cp1 seed2 c] := by
    change listMask (ctrmaskRec _ 0 (ctrmsize (cp1.reverseAux seed2))) (ctrenum _) = _
    rw [hpre]
    exact listMask_ctrmaskRec_single _ _ pre _ 0 _
      (by rw [hsz, List.length_map, hlen]; omega) hsz
  have h3 : rA.iso.e (sPIso.iso.symm.e (rB.iso.e c)) = d1S := hc0 ▸ c0_eq
  have hm : R.iso.e (injcp cp1 seed2 c) = mD cp1 := by
    rw [hRe, hr₂, hpull (sPIso.iso.symm.e (rB.iso.e c)) (rB.iso.e c) rfl, hr₁]
    exact congrArg _ h3
  have key : ∀ (s' : (cpmap (cp1.reverseAux seedS)).Dart), s' = sD cp1 →
      ∀ (j : HIso (cpmap (cp1.reverseAux seed2)).map
        (((cpmap (cp1.reverseAux seedS)).map.flip (mD cp1)).flip s')),
      (cpmap (cp1.reverseAux seedS)).cpring = (cpmap (cp1.reverseAux seed2)).cpring.map j.e →
      j.e (injcp cp1 seed2 c) = mD cp1 →
      ∃ j : HIso (cpmap (cp1.reverseAux seed2)).map
        (((cpmap (cp1.reverseAux seedS)).map.flip (mD cp1)).flip (sD cp1)),
      (cpmap (cp1.reverseAux seedS)).cpring = (cpmap (cp1.reverseAux seed2)).cpring.map j.e ∧
      (cfcontract ⟨b, [ctrmsize (cp1.reverseAux seed2) - 3], cp1.reverseAux seed2⟩).map j.e
        = [mD cp1] := by
    rintro s' rfl j hr hj
    exact ⟨j, hr, by rw [hc, List.map_singleton, hj]⟩
  exact key _ hs R.iso R.ring hm

/-- **A configuration on the hexagon seed with one separating flip and one merge does not
embed in a minimal counter-example.**  Hypotheses: facts about darts of the configuration
(`m = mD cp1`, `s = sD cp1`), and ONE ordinary contract check on the twice flipped program:
every contract ring trace of `cp₂` for the single transversal entry `ctrmsize cp₂ - 3` is in
the Kempe coclosure of the ring traces of the configuration. -/
theorem not_embed_sepMerge (b : Bool) (hcfg : ConfigProg (cp1.reverseAux seedS))
    {Dm : Type*} [Finite Dm] [DecidableEq Dm] {Gm : Hypermap Dm}
    {h : (cpmap (cp1.reverseAux seedS)).Dart → Dm}
    (hemb : (cpmap (cp1.reverseAux seedS)).map.Embeddable
      (cpmap (cp1.reverseAux seedS)).cpring.reverse)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cpmap (cp1.reverseAux seedS)).map Gm h
      {z | (cpmap (cp1.reverseAux seedS)).map.Kernel
        (cpmap (cp1.reverseAux seedS)).cpring.reverse z})
    (hoffs : ∀ x ∈ (cpmap (cp1.reverseAux seedS)).map.flipSupp (sD cp1),
      x ∉ (cpmap (cp1.reverseAux seedS)).cpring.reverse)
    (hoffm : ∀ x ∈ (cpmap (cp1.reverseAux seedS)).map.flipSupp (mD cp1),
      x ∉ (cpmap (cp1.reverseAux seedS)).cpring.reverse)
    (hsps : (cpmap (cp1.reverseAux seedS)).map.Sparse
      ((cpmap (cp1.reverseAux seedS)).map.insertE [sD cp1]))
    (hspm : (cpmap (cp1.reverseAux seedS)).map.Sparse
      ((cpmap (cp1.reverseAux seedS)).map.insertE [mD cp1]))
    (hkns : (cpmap (cp1.reverseAux seedS)).map.Kernel (cpmap (cp1.reverseAux seedS)).cpring.reverse
      ((cpmap (cp1.reverseAux seedS)).map.node (sD cp1)))
    (hcfs : ¬ (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node (sD cp1))
      ((cpmap (cp1.reverseAux seedS)).map.node ((cpmap (cp1.reverseAux seedS)).map.edge (sD cp1))))
    (hknm : (cpmap (cp1.reverseAux seedS)).map.Kernel (cpmap (cp1.reverseAux seedS)).cpring.reverse
      ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1)))
    (hcfm : ¬ (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1))
      ((cpmap (cp1.reverseAux seedS)).map.node ((cpmap (cp1.reverseAux seedS)).map.edge (mD cp1))))
    (hkA : (cpmap (cp1.reverseAux seedS)).map.Kernel (cpmap (cp1.reverseAux seedS)).cpring.reverse
      (mD cp1))
    (hoffZ : (cpmap (cp1.reverseAux seedS)).map.edge
        ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1))
      ∉ (cpmap (cp1.reverseAux seedS)).cpring.reverse)
    (hDZ : ¬ (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node ((cpmap (cp1.reverseAux seedS)).map.edge (mD cp1)))
      ((cpmap (cp1.reverseAux seedS)).map.node ((cpmap (cp1.reverseAux seedS)).map.edge
        ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1)))))
    (hC1 : ¬ (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1))
      ((cpmap (cp1.reverseAux seedS)).map.node (sD cp1)))
    (hC2 : ¬ (cpmap (cp1.reverseAux seedS)).map.CFace
      ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1))
      ((cpmap (cp1.reverseAux seedS)).map.node ((cpmap (cp1.reverseAux seedS)).map.edge (sD cp1))))
    (hchk : ∀ et : List Color,
      (cpmap (cp1.reverseAux seed2)).map.CcRingTrace
        (cfcontract ⟨b, [ctrmsize (cp1.reverseAux seed2) - 3], cp1.reverseAux seed2⟩)
        (cpmap (cp1.reverseAux seed2)).cpring et →
      KempeCoclosure ((cpmap (cp1.reverseAux seedS)).map.RingTrace
        (cpmap (cp1.reverseAux seedS)).cpring) et) : False := by
  obtain ⟨j, hring, hj⟩ := exists_iso cp1 h1 b
  have hplain : (cpmap (cp1.reverseAux seedS)).map.Plain := cpmap_plain hcfg.cubicProg
  refine not_embed_reducible_flip_sep_merge_K hemb hmin hpre hoffs hoffm hsps hspm
    (apart cp1 h1).symm hkns hcfs hknm hcfm hkA hoffZ hDZ hC1 hC2 (fun et het => ?_)
  rw [List.reverse_reverse] at het ⊢
  exact hchk et (ccRingTrace_of_sep_merge j hring (apart cp1 h1) (flipOK_m cp1 h1)
    (flipOK_s cp1 h1) hplain (off_m cp1 h1).off1 (off_m cp1 h1).off2 (off_s cp1 h1).off1
    (off_s cp1 h1).off2 (fun x => by rw [hj]) het)

omit h1 in
/-- The edge transversal of the hexagon seed: the edge mate of `d2S`, the middle E-link, the
edge mate of `d1S`. -/
theorem ctrenum_seedS : ∃ mid : (cpmap seedS).Dart,
    ctrenum seedS = [(cpmap seedS).map.edge d2S, mid, (cpmap seedS).map.edge d1S] := by
  have h : ctrenum seedS
      = [EcpDart.icp (EcpDart.icp ((cpmap [.Y, .R 2, .Y, .Y]).map.node
            (cpmap [.R 1, .Y, .R 2, .Y, .Y]).point)),
          EcpDart.icp (EcpDart.icp (EcpDart.icp (EcpDart.icp
            ((cpmap [.R 2, .Y, .Y]).map.node (cpmap [.R 2, .Y, .Y]).point)))),
          EcpDart.icp (EcpDart.icp (EcpDart.icp (EcpDart.icp (Seed.dedge Seed.dg))))] := by
    rw [ctrenum_Y_cons, ctrenum_R, ctrenum_Y_cons, ctrenum_R, Seed.ctrenum_seed]
    rfl
  rw [pointS, nodeB3] at h
  have hx : n3b ps = (.X : T3) := by decide
  rw [hx] at h
  have e1 : (cpmap seedS).map.edge d2S = (.icp (.icp .X) : T4) := (edgeS d2S).trans rfl
  have e2 : (cpmap seedS).map.edge d1S
      = (.icp (.icp (.icp (.icp (Seed.dedge Seed.dg)))) : T4) := (edgeS d1S).trans rfl
  exact ⟨EcpDart.icp (EcpDart.icp (EcpDart.icp (EcpDart.icp
    ((cpmap [.R 2, .Y, .Y]).map.node (cpmap [.R 2, .Y, .Y]).point)))), h.trans (by rw [e1, e2]; rfl)⟩

/-- **Where the two flipped E-links sit in the edge transversal of the configuration**: the
edge mate of `sD` is entry `ctrmsize - 3` and the edge mate of `mD` is the last entry. -/
theorem ctrenum_cfg : ∃ (pre : List (cpmap (cp1.reverseAux seedS)).Dart)
    (mid : (cpmap (cp1.reverseAux seedS)).Dart),
    ctrenum (cp1.reverseAux seedS)
      = pre ++ [(cpmap (cp1.reverseAux seedS)).map.edge (sD cp1), mid,
          (cpmap (cp1.reverseAux seedS)).map.edge (mD cp1)] := by
  obtain ⟨mid, hmid⟩ := ctrenum_seedS
  obtain ⟨pre, hpre⟩ := ctrenum_reverseAux cp1 h1 (cp := seedS) (by simp)
  have he := edge_injcp cp1 (fun s hs => (h1 s hs).isCubic) seedS
  have e1 := he (show (cpmap seedS).Dart from d2S)
  have e2 := he (show (cpmap seedS).Dart from d1S)
  refine ⟨pre, injcp cp1 seedS mid, ?_⟩
  rw [hpre, hmid]
  simp only [List.map_cons, List.map_nil]
  exact congrArg₂ (fun a c => pre ++ [a, injcp cp1 seedS mid, c]) e1 e2

end SepMerge
end FourColor
