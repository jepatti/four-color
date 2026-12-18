import FourColorGeometry.H6.H6ShapeB

/-! # The hexagon tail has the drawn shape at every hub size (kernel-checked, all n)

`h6_shape_allN`: for every `n ≥ 6`, the map of the family program `h6U n` has ring size `n + 2`, `n` kernel faces,
a hub with `n` sides whose neighbours going round are three ring faces, a hexagon, then `n − 4` pentagons, and that
hexagon, whose neighbours going round are three ring faces, another hexagon, a pentagon and the hub; no chord in
either link (`Shape.HubLink`). For `n ≥ 9` (`h6U n = h6Prog (n − 7)`) the proof is in closed form in `j = n − 9`, from
the edge list `h6E j` (`adjE_h6`, `adj6_lin`) and the kernel arities (`karity_h6` below); `n = 6, 7, 8` are checked by
`decide` (`Shape.hubLinkB`, proved sound). Split in three light modules: `H6ShapeA` (arities, graph), `H6ShapeB` (adjacency facts), this file (links). (`adj` is a tactic keyword after `H6Nbr`, so the graph test is written
`Shape.adj` here.) -/

set_option maxHeartbeats 1000000

namespace FourColor.H6ShapeN

open _root_.List Shape

/-- **The hub link of the hexagon tail, hub degree `j + 9`.** -/
theorem hub_link (j : ℕ) :
    HubLink (h6Prog (j + 2)) (2 * j + 14) (j + 9) (hubL j) ([0, 0, 0, 6] ++ replicate (j + 5) 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cpr]; omega
  · rw [cpr, cpk]; omega
  · rw [label_h6, if_neg (by omega), if_neg (by omega), Nat.sub_self]; rfl
  · simp [hubL]
  · rw [hubL, nodup_map_iff_inj_on nodup_range]
    intro a ha b hb hab
    simp only [mem_range] at ha hb
    have := nbh_spec j a ha; have := nbh_spec j b hb; omega
  · intro x
    rw [adjh_iff, hubL, mem_map]
    simp only [mem_range]
    constructor
    · intro h
      have hx := hub_nbr6 (adj6_symm h)
      rcases hx with rfl | rfl | rfl | ⟨hx1, hx2, hx3⟩
      · exact ⟨0, by omega, by simp [nbh]⟩
      · exact ⟨1, by omega, by simp [nbh]⟩
      · exact ⟨2, by omega, by simp [nbh]⟩
      · by_cases e3 : x = 2 * j + 16
        · exact ⟨3, by omega, by simp [nbh, e3]⟩
        by_cases e4 : x = 2 * j + 17
        · exact ⟨4, by omega, by simp [nbh, e4]⟩
        by_cases e5 : x = 2 * j + 15
        · exact ⟨5, by omega, by simp [nbh, e5]⟩
        by_cases e6 : x = 2 * j + 13
        · exact ⟨6, by omega, by simp [nbh, e6]⟩
        · exact ⟨2 * j + 19 - x, by omega, by have := nbh_spec j (2 * j + 19 - x) (by omega); omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact hub_adj j i hi
  · intro i k hi hk
    rw [hubL, getD_map_range _ _ _ hi, getD_map_range _ _ _ hk, adjh_iff]
    exact ⟨cyc_of_h j i k hi hk, fun hc =>
      (of_cyc (P := Adj6 j) (fun i hi => Or.inl (next_h j i hi)) i k hi hk hc).elim id adj6_symm⟩
  · have hr : range (j + 9) = [0, 1, 2, 3] ++ range' 4 (j + 5) := by
      rw [range_eq_range', show j + 9 = 4 + (j + 5) by omega, ← range'_append_1]; rfl
    rw [hubL, map_map, hr, map_append, map_congr_left (l := range' 4 (j + 5)) (g := fun _ => 5)
        (fun i hi => by
          rw [mem_range'_1] at hi
          rw [Function.comp_apply, label_h6]
          rcases nbh_spec j i (by omega) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;>
            try (exfalso; omega)
          · rw [h, if_neg (by omega), if_neg (by omega), show 2 * j + 17 - (2 * j + 14) = 3 by omega]; rfl
          · rw [h, if_neg (by omega), if_neg (by omega), show 2 * j + 15 - (2 * j + 14) = 1 by omega]; rfl
          · rw [h, if_neg (by omega), if_pos (by omega)]
          · rw [if_neg (by omega), if_pos (by omega)]),
      map_const', length_range']
    simp only [map_cons, map_nil, Function.comp_apply, label_h6]
    simp [nbh, show 2 * j + 16 - (2 * j + 14) = 2 by omega]
    omega

/-- **The hexagon link of the hexagon tail, hub degree `j + 9`.** -/
theorem hex_link (j : ℕ) :
    HubLink (h6Prog (j + 2)) (2 * j + 16) 6 (hexL j) [0, 0, 0, 6, 5, j + 9] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cpr]; omega
  · rw [cpr, cpk]; omega
  · rw [label_h6, if_neg (by omega), if_neg (by omega), show 2 * j + 16 - (2 * j + 14) = 2 by omega]; rfl
  · simp [hexL]
  · rw [hexL, nodup_map_iff_inj_on nodup_range]
    intro a ha b hb hab
    simp only [mem_range] at ha hb
    have := nbq_spec j a ha; have := nbq_spec j b hb; omega
  · intro x
    rw [adjh_iff, hexL, mem_map]
    simp only [mem_range]
    constructor
    · intro h
      rcases q0_nbr6 (adj6_symm h) with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, by simp [nbq]⟩
      · exact ⟨1, by omega, by simp [nbq]⟩
      · exact ⟨2, by omega, by simp [nbq]⟩
      · exact ⟨5, by omega, by simp [nbq]⟩
      · exact ⟨4, by omega, by simp [nbq]⟩
      · exact ⟨3, by omega, by simp [nbq]⟩
    · rintro ⟨i, hi, rfl⟩
      exact hex_adj j i hi
  · intro i k hi hk
    rw [hexL, getD_map_range _ _ _ hi, getD_map_range _ _ _ hk, adjh_iff]
    exact ⟨cyc_of_q j i k hi hk, fun hc =>
      (of_cyc (P := Adj6 j) (fun i hi => Or.inl (next_q j i hi)) i k hi hk hc).elim id adj6_symm⟩
  · simp only [hexL, range_succ, range_zero, map_append, map_cons, map_nil, nil_append, label_h6]
    simp [nbq, show 2 * j + 16 - (2 * j + 14) = 2 by omega, show 2 * j + 19 - (2 * j + 14) = 5 by omega,
      show 2 * j + 17 - (2 * j + 14) = 3 by omega] <;> omega

/-! ### Hubs 6, 7, 8 (`decide`) and the family -/

theorem small6 : HubLink (h6U 6) 8 6 [0, 1, 2, 10, 11, 9] ([0, 0, 0, 6] ++ replicate 2 5) ∧
    HubLink (h6U 6) 10 6 [2, 3, 4, 13, 11, 8] [0, 0, 0, 6, 5, 6] :=
  ⟨hubLink_of_B (by decide +kernel), hubLink_of_B (by decide +kernel)⟩

theorem small7 : HubLink (h6U 7) 10 7 [2, 3, 4, 12, 13, 11, 9] ([0, 0, 0, 6] ++ replicate 3 5) ∧
    HubLink (h6U 7) 12 6 [4, 5, 6, 15, 13, 10] [0, 0, 0, 6, 5, 7] :=
  ⟨hubLink_of_B (by decide +kernel), hubLink_of_B (by decide +kernel)⟩

theorem small8 : HubLink (h6U 8) 12 8 [2, 3, 4, 14, 15, 13, 11, 10] ([0, 0, 0, 6] ++ replicate 4 5) ∧
    HubLink (h6U 8) 14 6 [4, 5, 6, 17, 15, 12] [0, 0, 0, 6, 5, 8] :=
  ⟨hubLink_of_B (by decide +kernel), hubLink_of_B (by decide +kernel)⟩

/-- **Every member of the hexagon tail has the drawn shape** (`n ≥ 6`): ring size `n + 2`, `n` kernel faces, the
hub link (hub with `n` sides; round it three ring faces, a hexagon, `n − 4` pentagons) and the hexagon's link
(three ring faces, another hexagon, a pentagon, the hub). -/
theorem h6_shape_allN (n : ℕ) (hn : 6 ≤ n) :
    cprsize (h6U n) = n + 2 ∧ cpksize (h6U n) = n ∧
      (∃ h L, HubLink (h6U n) h n L ([0, 0, 0, 6] ++ replicate (n - 4) 5)) ∧
      (∃ q L, HubLink (h6U n) q 6 L [0, 0, 0, 6, 5, n]) := by
  obtain h | h | h | h : n = 6 ∨ n = 7 ∨ n = 8 ∨ 9 ≤ n := by omega
  · subst h; exact ⟨by decide, by decide, ⟨_, _, small6.1⟩, ⟨_, _, small6.2⟩⟩
  · subst h; exact ⟨by decide, by decide, ⟨_, _, small7.1⟩, ⟨_, _, small7.2⟩⟩
  · subst h; exact ⟨by decide, by decide, ⟨_, _, small8.1⟩, ⟨_, _, small8.2⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 9 := ⟨n - 9, by omega⟩
    have e : h6U (j + 9) = h6Prog (j + 2) := h6U_eq (j + 2)
    rw [e, show j + 9 - 4 = j + 5 by omega]
    exact ⟨by rw [cpr], by rw [cpk], ⟨_, _, hub_link j⟩, ⟨_, _, hex_link j⟩⟩

/-! ### Negative controls -/

theorem ctl_run (j : ℕ) :
    ¬ HubLink (h6Prog (j + 2)) (2 * j + 14) (j + 9) (hubL j) ([0, 0, 0, 5] ++ replicate (j + 5) 5) := by
  intro h
  have e := congrArg (·[3]?) (h.2.2.2.2.2.2.2.symm.trans (hub_link j).2.2.2.2.2.2.2)
  simp at e

theorem ctl_hex (j : ℕ) :
    ¬ HubLink (h6Prog (j + 2)) (2 * j + 16) 6 (hexL j) [0, 0, 0, 6, 5, j + 8] := by
  intro h
  have e := congrArg (·[5]?) (h.2.2.2.2.2.2.2.symm.trans (hex_link j).2.2.2.2.2.2.2)
  simp at e

theorem ctl_chord (j : ℕ) :
    Shape.adj (faceEdges (h6Prog (j + 2))) ((hubL j).getD 0 0) ((hubL j).getD 3 0) = false := by
  have := ((hub_link j).2.2.2.2.2.2.1 0 3 (by omega) (by omega)).not
  unfold CycNbr at this
  simpa using this.mpr (by omega)

end FourColor.H6ShapeN

