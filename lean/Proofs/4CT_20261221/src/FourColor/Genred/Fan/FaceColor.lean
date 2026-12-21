import FourColor.Lean632.LiftCheckB

/-! # Colorings of a configuration map as colorings of its face list

For a configuration program `cp`, the faces of `cpmap cp` are listed (each exactly once) by
`L = cpring ++ cpker`; position `p < N` names a face.  The port's adjacency rows `adjRow`
decide face adjacency (`adj_iff_adjRow`).  So:

* `names_of_coloring`: a map coloring gives a proper coloring of positions;
* `coloring_of_names`: a proper coloring of positions gives a map coloring;
* `ringTrace_iff_names`: ring traces of `cpmap cp` = traces of proper position colorings;
* `ccColoring_link`: in a contract coloring, two adjacent faces of equal color are the two
  band faces of a selected contract edge;  `ccColoring_band`: each selected contract edge has
  two distinct band faces of equal color. -/

namespace FourColor

open Hypermap

section
variable {cp : CProg} (hcfg : ConfigProg cp)
include hcfg

theorem length_L : ((cpmap cp).cpring ++ cpker cp).length = cprsize cp + cpksize cp := by
  rw [List.length_append, size_ring_cpmap, size_cpker hcfg]

theorem exists_pos (u : (cpmap cp).Dart) : ∃ p, ∃ hp : p < ((cpmap cp).cpring ++ cpker cp).length,
    (cpmap cp).map.CFace u ((cpmap cp).cpring ++ cpker cp)[p] := by
  obtain ⟨y, hy, huy⟩ := cpmap_cover hcfg u
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hy
  exact ⟨p, hp, huy⟩

theorem pos_unique {u : (cpmap cp).Dart} {p p' : ℕ} (hp : p < ((cpmap cp).cpring ++ cpker cp).length)
    (hp' : p' < ((cpmap cp).cpring ++ cpker cp).length)
    (h1 : (cpmap cp).map.CFace u ((cpmap cp).cpring ++ cpker cp)[p])
    (h2 : (cpmap cp).map.CFace u ((cpmap cp).cpring ++ cpker cp)[p']) : p = p' := by
  have hpw := List.pairwise_iff_getElem.mp (cpmap_simple hcfg)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hpw p p' hp hp' hlt (h1.symm.trans h2)
  · exact hpw p' p hp' hp hlt (h2.symm.trans h1)

/-- **A map coloring is a proper coloring of face positions.** -/
theorem names_of_coloring {c : (cpmap cp).Dart → Color} (hc : (cpmap cp).map.Coloring c)
    {k p : ℕ} (hk : k < cprsize cp + cpksize cp) (hp : p < cprsize cp + cpksize cp)
    (hb : (adjRow cp k).getD p false = true) :
    c (((cpmap cp).cpring ++ cpker cp)[k]'(by rw [length_L hcfg]; exact hk)) ≠
      c (((cpmap cp).cpring ++ cpker cp)[p]'(by rw [length_L hcfg]; exact hp)) :=
  hc.ne_of_adj (adj_of_adjRow hcfg hk hp hb)

/-- **A proper coloring of face positions is a map coloring.** -/
theorem coloring_of_names (g : ℕ → Color)
    (hg : ∀ k p, k < cprsize cp + cpksize cp → p < cprsize cp + cpksize cp →
      (adjRow cp k).getD p false = true → g k ≠ g p) :
    ∃ c : (cpmap cp).Dart → Color, (cpmap cp).map.Coloring c ∧
      ∀ p (hp : p < ((cpmap cp).cpring ++ cpker cp).length),
        c ((cpmap cp).cpring ++ cpker cp)[p] = g p := by
  classical
  choose pos hpos hposf using exists_pos hcfg
  have hpos_eq : ∀ u p (hp : p < ((cpmap cp).cpring ++ cpker cp).length),
      (cpmap cp).map.CFace u ((cpmap cp).cpring ++ cpker cp)[p] → pos u = p :=
    fun u p hp h => pos_unique hcfg (hpos u) hp (hposf u) h
  refine ⟨fun u => g (pos u), ⟨fun u => ?_, fun u => ?_⟩, fun p hp => ?_⟩
  · have hadj : (cpmap cp).map.Adj (((cpmap cp).cpring ++ cpker cp)[pos u]'(hpos u))
        (((cpmap cp).cpring ++ cpker cp)[pos ((cpmap cp).map.edge u)]'(hpos _)) := by
      rw [← adj_congr_left (hposf u), ← adj_congr_right (hposf _)]
      exact ⟨u, Equiv.Perm.SameCycle.refl _ _, Equiv.Perm.SameCycle.refl _ _⟩
    have := adjRow_of_adj hcfg (by rw [← length_L hcfg]; exact hpos _)
      (by rw [← length_L hcfg]; exact hpos u) hadj
    exact hg _ _ (by rw [← length_L hcfg]; exact hpos _) (by rw [← length_L hcfg]; exact hpos u) this
  · show g (pos _) = g (pos u)
    rw [hpos_eq _ (pos u) (hpos u) (Equiv.Perm.sameCycle_apply_left.mpr (hposf u))]
  · show g (pos _) = g p
    rw [hpos_eq _ p hp (Equiv.Perm.SameCycle.refl _ _)]

/-- The band of contract edge `i` (as a position mask). -/
def bandL (cp : CProg) (i : ℕ) : List Bool :=
  (ctrband cp (singleMask (ctrmsize cp) i)).ring ++ (ctrband cp (singleMask (ctrmsize cp) i)).kernel

theorem band_of_face {i : ℕ} (hi : i < (ctrenum cp).length) {y : (cpmap cp).Dart}
    (hy : y = (ctrenum cp)[i] ∨ y = (cpmap cp).map.edge (ctrenum cp)[i])
    {q : ℕ} (hq : q < ((cpmap cp).cpring ++ cpker cp).length)
    (hyq : (cpmap cp).map.CFace y ((cpmap cp).cpring ++ cpker cp)[q]) :
    (bandL cp i).getD q false = true := by
  have hElen : (ctrenum cp).length = ctrmsize cp := length_ctrenum cp
  have hsl : (singleMask (ctrmsize cp) i).length = ctrmsize cp := length_singleMask _ _
  have hprop := properCfMask_ctrband hcfg hsl
  have hfb : (cpmap cp).map.Fband ((cpmap cp).map.insertE
      (listMask (singleMask (ctrmsize cp) i) (ctrenum cp))) y := by
    rw [listMask_singleMask (ctrmsize cp) i _ hi hElen.symm]
    refine ⟨y, ?_, Equiv.Perm.SameCycle.refl _ _⟩
    rcases hy with rfl | rfl <;> simp
  obtain ⟨z, hz, hyz⟩ := (ctrband_correct hcfg hsl y).mp hfb
  have hcm : cpmask (ctrband cp (singleMask (ctrmsize cp) i)) cp
      = listMask (bandL cp i) ((cpmap cp).cpring ++ cpker cp) := by
    rw [bandL, listMask_append _ _ (by rw [hprop.1, size_ring_cpmap])]
    rfl
  rw [hcm] at hz
  obtain ⟨p, hp, hbit, rfl⟩ := exists_of_mem_listMask _ _ hz
  rwa [pos_unique hcfg hq hp hyq hyz]

/-- **In a contract coloring, adjacent faces of equal color are the band of a contract edge.** -/
theorem ccColoring_link {mask : List Bool} {c : (cpmap cp).Dart → Color}
    (hc : (cpmap cp).map.CcColoring (listMask mask (ctrenum cp)) c)
    {k p : ℕ} (hk : k < cprsize cp + cpksize cp) (hp : p < cprsize cp + cpksize cp)
    (hb : (adjRow cp k).getD p false = true)
    (heq : c (((cpmap cp).cpring ++ cpker cp)[k]'(by rw [length_L hcfg]; exact hk)) =
      c (((cpmap cp).cpring ++ cpker cp)[p]'(by rw [length_L hcfg]; exact hp))) :
    ∃ i < ctrmsize cp, mask.getD i false = true ∧
      (bandL cp i).getD k false = true ∧ (bandL cp i).getD p false = true := by
  have hplain : (cpmap cp).map.Plain := cpmap_plain hcfg.cubicProg
  obtain ⟨z, hkz, hzp⟩ := adj_of_adjRow hcfg hk hp hb
  have e1 := hc.cface hkz
  have e2 := hc.cface hzp
  have hz : z ∈ (cpmap cp).map.insertE (listMask mask (ctrenum cp)) :=
    (hc.edge z).mp (by rw [e2, ← heq, e1])
  obtain ⟨x, hx, hzx⟩ := (mem_insertE_iff _ _ z).mp hz
  obtain ⟨i, hi, hbit, rfl⟩ := exists_of_mem_listMask _ _ hx
  refine ⟨i, by rw [← length_ctrenum cp]; exact hi, hbit,
    band_of_face hcfg hi hzx _ hkz.symm, band_of_face hcfg hi ?_ _ hzp⟩
  rcases hzx with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (hplain.edge_edge _)

/-- **Each selected contract edge joins two distinct band faces of equal color.** -/
theorem ccColoring_band {mask : List Bool} {c : (cpmap cp).Dart → Color}
    (hc : (cpmap cp).map.CcColoring (listMask mask (ctrenum cp)) c)
    {i : ℕ} (hi : i < ctrmsize cp) (hbit : mask.getD i false = true) :
    ∃ a b, ∃ (ha : a < ((cpmap cp).cpring ++ cpker cp).length)
      (hb : b < ((cpmap cp).cpring ++ cpker cp).length), a ≠ b ∧
      (bandL cp i).getD a false = true ∧ (bandL cp i).getD b false = true ∧
      c ((cpmap cp).cpring ++ cpker cp)[a] = c ((cpmap cp).cpring ++ cpker cp)[b] := by
  have hbridge : (cpmap cp).map.Bridgeless := cpmap_bridgeless hcfg.cubicProg
  have hi' : i < (ctrenum cp).length := by rw [length_ctrenum]; exact hi
  set y := (ctrenum cp)[i]
  obtain ⟨a, ha, hya⟩ := exists_pos hcfg y
  obtain ⟨b, hb, hyb⟩ := exists_pos hcfg ((cpmap cp).map.edge y)
  have hy : y ∈ (cpmap cp).map.insertE (listMask mask (ctrenum cp)) :=
    (mem_insertE_iff _ _ y).mpr ⟨y, mem_listMask_of_getD _ _ _ hi' hbit, Or.inl rfl⟩
  refine ⟨a, b, ha, hb, ?_, band_of_face hcfg hi' (Or.inl rfl) ha hya,
    band_of_face hcfg hi' (Or.inr rfl) hb hyb, ?_⟩
  · rintro rfl; exact hbridge y (hya.trans hyb.symm)
  · rw [← hc.cface hya, ← hc.cface hyb, (hc.edge y).mpr hy]

end

end FourColor
