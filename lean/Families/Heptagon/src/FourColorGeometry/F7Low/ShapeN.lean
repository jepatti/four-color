import FourColorGeometry.F7Low.ShapeB
import FourColorGeometry.F7Low.Members

/-! # The heptagon family F7 has the drawn shape at every hub degree (kernel-checked, all `n`)

`F7Low.Shape` checks the shape by `decide` for hubs 5..20 only. Here it is proved for every hub degree, as a
`Shape.HubLink` (the hub's neighbours, in order round it, form an induced cycle with the drawn labels), on the
map of the program itself (`Shape.faceEdges`, `Shape.label`, tied to the map by `Shape.adj_sound`,
`Shape.label_sound`):

* `f7Prog j` (hub degree `j + 8`): ring `j + 11`, kernel `j + 8`; the hub `j + 13` has, going round, three ring
  faces, the heptagon `2j + 17`, then `j + 4` pentagons; the heptagon has three ring faces, the hub, three
  pentagons (`hub_link`, `hep_link`, all `j`, by the edge list `f7E j` of `F7Edges`/`F7Adj`/`F7Nbr`);
* the written-out members `f7Low5/6/7` (hub degree 5, 6, 7): the same links, by `decide` (`Shape.hubLinkB`,
  proved sound).

`F7Low.ShapeAt.f7At_shape_allN` puts these together for the family's `f7At n`, every `n ≥ 5`.
Split in three light modules: `ShapeA` (arities, graph), `ShapeB` (adjacency facts), this file (links). -/

namespace FourColor.F7ShapeN

open _root_.List Shape

theorem of_cyc {n : ℕ} {f : ℕ → ℕ} {P : ℕ → ℕ → Prop}
    (hnext : ∀ i, i < n → P (f i) (f ((i + 1) % n)) ∨ P (f ((i + 1) % n)) (f i))
    (i k : ℕ) (hi : i < n) (hk : k < n) (h : CycNbr n i k) : P (f i) (f k) ∨ P (f k) (f i) := by
  unfold CycNbr at h
  rcases h with rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have := hnext i hi; rwa [Nat.mod_eq_of_lt hk] at this
  · have := hnext k hk; rw [Nat.mod_eq_of_lt hi] at this; exact this.symm
  · have := hnext k hk; rw [show k + 1 = n by omega, Nat.mod_self] at this; exact this.symm
  · have := hnext i hi; rwa [show i + 1 = n by omega, Nat.mod_self] at this

theorem getD_map_range (f : ℕ → ℕ) (n i : ℕ) (hi : i < n) : ((range n).map f).getD i 0 = f i := by
  simp [getD_eq_getElem?_getD, hi]

theorem lab_ring {j x : ℕ} (h : x < j + 11) : label (f7Prog j) x = 0 := by rw [label_f7, if_pos h]
theorem lab_H (j : ℕ) : label (f7Prog j) (j + 13) = j + 8 := by rw [label_f7, if_neg (by omega), if_pos rfl]
theorem lab_S (j : ℕ) : label (f7Prog j) (2 * j + 17) = 7 := by
  rw [label_f7, if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem lab_five {j x : ℕ} (h1 : j + 11 ≤ x) (h2 : x < 2 * j + 19) (h3 : x ≠ j + 13) (h4 : x ≠ 2 * j + 17) :
    label (f7Prog j) x = 5 := by
  rw [label_f7, if_neg (by omega), if_neg h3, if_neg h4, if_pos h2]

/-- **The hub link of F7, hub degree `j + 8`, every `j`.** -/
theorem hub_link (j : ℕ) :
    HubLink (f7Prog j) (j + 13) (j + 8) (hubL j) ([0, 0, 0, 7] ++ replicate (j + 4) 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cpr]; omega
  · rw [cpr, cpk]; omega
  · exact lab_H j
  · simp [hubL]
  · rw [hubL, nodup_map_iff_inj_on nodup_range]
    intro a ha b hb hab
    simp only [mem_range] at ha hb
    have := nbh_spec j a ha; have := nbh_spec j b hb; omega
  · intro x
    rw [adjf_iff, hubL, mem_map]
    simp only [mem_range]
    constructor
    · intro h
      have hx := nH h
      by_cases e0 : x = 0
      · exact ⟨0, by omega, by have := nbh_spec j 0 (by omega); omega⟩
      by_cases e1 : x = j + 10
      · exact ⟨1, by omega, by have := nbh_spec j 1 (by omega); omega⟩
      by_cases e2 : x = j + 9
      · exact ⟨2, by omega, by have := nbh_spec j 2 (by omega); omega⟩
      by_cases e3 : x = 2 * j + 17
      · exact ⟨3, by omega, by have := nbh_spec j 3 (by omega); omega⟩
      by_cases e4 : x = 2 * j + 15
      · exact ⟨4, by omega, by have := nbh_spec j 4 (by omega); omega⟩
      by_cases e5 : x = 2 * j + 14
      · exact ⟨5, by omega, by have := nbh_spec j 5 (by omega); omega⟩
      by_cases e6 : x = j + 12
      · exact ⟨j + 6, by omega, by have := nbh_spec j (j + 6) (by omega); omega⟩
      by_cases e7 : x = j + 11
      · exact ⟨j + 7, by omega, by have := nbh_spec j (j + 7) (by omega); omega⟩
      · exact ⟨2 * j + 19 - x, by omega, by have := nbh_spec j (2 * j + 19 - x) (by omega); omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact hub_adj j i hi
  · intro i k hi hk
    rw [hubL, getD_map_range _ _ _ hi, getD_map_range _ _ _ hk, adjf_iff]
    refine ⟨cyc_of_h j i k hi hk, fun hc => ?_⟩
    rcases of_cyc (P := Adj7 j) (fun i hi => Or.inl (next_h j i hi)) i k hi hk hc with h | h
    · exact h
    · exact adj7_symm h
  · have hr : range (j + 8) = [0, 1, 2, 3] ++ range' 4 (j + 4) := by
      rw [range_eq_range', show j + 8 = 4 + (j + 4) by omega, ← range'_append_1]; rfl
    have h5 : ∀ i ∈ range' 4 (j + 4), (label (f7Prog j) ∘ nbh j) i = 5 := by
      intro i hi
      rw [mem_range'_1] at hi
      have hv := nbh_spec j i (by omega)
      exact lab_five (by omega) (by omega) (by omega) (by omega)
    have e0 : label (f7Prog j) (nbh j 0) = 0 := lab_ring (by have := nbh_spec j 0 (by omega); omega)
    have e1 : label (f7Prog j) (nbh j 1) = 0 := lab_ring (by have := nbh_spec j 1 (by omega); omega)
    have e2 : label (f7Prog j) (nbh j 2) = 0 := lab_ring (by have := nbh_spec j 2 (by omega); omega)
    have e3 : label (f7Prog j) (nbh j 3) = 7 := by rw [show nbh j 3 = 2 * j + 17 from rfl, lab_S]
    rw [hubL, map_map, hr, map_append, map_congr_left h5]
    simp only [map_cons, map_nil, Function.comp_apply, e0, e1, e2, e3, map_const', length_range']

/-- **The heptagon link of F7, hub degree `j + 8`, every `j`.** -/
theorem hep_link (j : ℕ) :
    HubLink (f7Prog j) (2 * j + 17) 7 (hepL j) [0, 0, 0, j + 8, 5, 5, 5] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cpr]; omega
  · rw [cpr, cpk]; omega
  · exact lab_S j
  · simp [hepL]
  · rw [hepL, nodup_map_iff_inj_on nodup_range]
    intro a ha b hb hab
    simp only [mem_range] at ha hb
    have := nbs_spec j a ha; have := nbs_spec j b hb; omega
  · intro x
    rw [adjf_iff, hepL, mem_map]
    simp only [mem_range]
    constructor
    · intro h
      rcases nS h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨4, by omega, rfl⟩
      · exact ⟨5, by omega, rfl⟩
      · exact ⟨6, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hep_adj j i hi
  · intro i k hi hk
    rw [hepL, getD_map_range _ _ _ hi, getD_map_range _ _ _ hk, adjf_iff]
    refine ⟨cyc_of_s j i k hi hk, fun hc => ?_⟩
    rcases of_cyc (P := Adj7 j) (fun i hi => Or.inl (next_s j i hi)) i k hi hk hc with h | h
    · exact h
    · exact adj7_symm h
  · show [label (f7Prog j) (j + 7), label (f7Prog j) (j + 8), label (f7Prog j) (j + 9),
      label (f7Prog j) (j + 13), label (f7Prog j) (2 * j + 15), label (f7Prog j) (2 * j + 16),
      label (f7Prog j) (2 * j + 18)] = _
    rw [lab_ring (x := j + 7) (by omega), lab_ring (x := j + 8) (by omega), lab_ring (x := j + 9) (by omega),
      lab_H, lab_five (x := 2 * j + 15) (by omega) (by omega) (by omega) (by omega),
      lab_five (x := 2 * j + 16) (by omega) (by omega) (by omega) (by omega),
      lab_five (x := 2 * j + 18) (by omega) (by omega) (by omega) (by omega)]

/-- **F7 with hub degree `j + 8` has the drawn shape, every `j`.** -/
theorem f7Prog_shape (j : ℕ) :
    cprsize (f7Prog j) = j + 11 ∧ cpksize (f7Prog j) = j + 8 ∧
      HubLink (f7Prog j) (j + 13) (j + 8) (hubL j) ([0, 0, 0, 7] ++ replicate (j + 4) 5) ∧
      HubLink (f7Prog j) (2 * j + 17) 7 (hepL j) [0, 0, 0, j + 8, 5, 5, 5] :=
  ⟨cpr j, cpk j, hub_link j, hep_link j⟩

/-! ### Hubs 5, 6, 7 (`decide`) -/

theorem small5 : HubLink F7Low.f7Low5.prog 9 5 [6, 7, 0, 8, 12] ([0, 0, 0, 7] ++ replicate 1 5) ∧
    HubLink F7Low.f7Low5.prog 8 7 [2, 1, 0, 9, 12, 11, 10] [0, 0, 0, 5, 5, 5, 5] :=
  ⟨hubLink_of_B (by decide +kernel), hubLink_of_B (by decide +kernel)⟩

theorem small6 : HubLink F7Low.f7Low6.prog 10 6 [7, 8, 0, 9, 14, 12] ([0, 0, 0, 7] ++ replicate 2 5) ∧
    HubLink F7Low.f7Low6.prog 9 7 [2, 1, 0, 10, 14, 13, 11] [0, 0, 0, 6, 5, 5, 5] :=
  ⟨hubLink_of_B (by decide +kernel), hubLink_of_B (by decide +kernel)⟩

theorem small7 : HubLink F7Low.f7Low7.prog 10 7 [0, 1, 2, 11, 16, 14, 12] ([0, 0, 0, 7] ++ replicate 3 5) ∧
    HubLink F7Low.f7Low7.prog 11 7 [4, 3, 2, 10, 16, 15, 13] [0, 0, 0, 7, 5, 5, 5] :=
  ⟨hubLink_of_B (by decide +kernel), hubLink_of_B (by decide +kernel)⟩

theorem small_sizes : cprsize F7Low.f7Low5.prog = 8 ∧ cpksize F7Low.f7Low5.prog = 5 ∧ cprsize F7Low.f7Low6.prog = 9 ∧
    cpksize F7Low.f7Low6.prog = 6 ∧ cprsize F7Low.f7Low7.prog = 10 ∧ cpksize F7Low.f7Low7.prog = 7 := by decide

/-! ### Negative controls -/

/-- Control: the hub run with the heptagon replaced by a pentagon is refuted. -/
theorem ctl_run (j : ℕ) :
    ¬ HubLink (f7Prog j) (j + 13) (j + 8) (hubL j) ([0, 0, 0, 5] ++ replicate (j + 4) 5) := by
  intro h
  have e := congrArg (·[3]?) (h.2.2.2.2.2.2.2.symm.trans (hub_link j).2.2.2.2.2.2.2)
  simp at e

/-- Control: the heptagon run with a wrong hub degree is refuted. -/
theorem ctl_hep (j : ℕ) : ¬ HubLink (f7Prog j) (2 * j + 17) 7 (hepL j) [0, 0, 0, j + 9, 5, 5, 5] := by
  intro h
  have e := congrArg (·[3]?) (h.2.2.2.2.2.2.2.symm.trans (hep_link j).2.2.2.2.2.2.2)
  simp at e

/-- Control: positions 0 and 3 round the hub (ring face `0` and the heptagon) are not adjacent: no chord. -/
theorem ctl_chord (j : ℕ) :
    Shape.adj (faceEdges (f7Prog j)) ((hubL j).getD 0 0) ((hubL j).getD 3 0) = false := by
  have := ((hub_link j).2.2.2.2.2.2.1 0 3 (by omega) (by omega)).not
  unfold CycNbr at this
  simpa using this.mpr (by omega)

end FourColor.F7ShapeN

