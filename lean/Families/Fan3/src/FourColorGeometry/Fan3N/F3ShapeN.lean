import FourColorGeometry.Fan.FanShapeN
import FourColorGeometry.Fan3N.F3Adj
import FourColorGeometry.Fan3.Prog

/-! # The n − 3 fan has the drawn shape at every hub size (kernel-checked, all n)

`fan3_shape_allN`: for every `n ≥ 6`, the map of `fan3N n` (the program of `not_embed_fan3_allN`; it is
`fan3Prog n`, `fan3N_eq_prog`) has ring size `n + 1`, `n − 2` kernel faces, and a kernel face with `n` sides (the hub,
face `m + 7`, `m = n − 6`) whose neighbours going round are three ring faces then `n − 3` pentagons, with no chord
(`Shape.HubLink`). Proved in closed form in `m` from the edge list `fan3E m` (`adjE_fan3`, `adj3_iff_fep`) and the
kernel arities (from `FanShapeN.karity_fan`, since `fanProg n = H :: R 1 :: fan3N n`). `Fan3Shape.shape` checks the
same shape by `decide` at hubs 6..20. -/

namespace FourColor.F3ShapeN

open _root_.List Shape FanShapeN

theorem fan3N_eq_prog (n : ℕ) : fan3N n = fan3Prog n := rfl

theorem karity_fan3 (m : ℕ) : karity (fan3N (m + 6)) = (m + 6) :: replicate (m + 3) 5 := by
  have h := karity_fan m
  rw [fanProg_split, karity_H, karity_R] at h
  simpa using congrArg List.tail h

theorem label_fan3 (m x : ℕ) :
    label (fan3N (m + 6)) x = if x < m + 7 then 0 else if x = m + 7 then m + 6 else
      (if x < 2 * m + 11 then 5 else 0) := by
  unfold label
  rw [cprsize_fan3, karity_fan3]
  split_ifs with h1 h2 h3
  · rfl
  · subst h2; simp
  · obtain ⟨k, hk⟩ : ∃ k, x - (m + 7) = k + 1 := ⟨x - (m + 8), by omega⟩
    rw [hk]
    simp only [getD_eq_getElem?_getD, getElem?_cons_succ, getElem?_replicate]
    split <;> simp <;> omega
  · obtain ⟨k, hk⟩ : ∃ k, x - (m + 7) = k + 1 := ⟨x - (m + 8), by omega⟩
    rw [hk]
    simp only [getD_eq_getElem?_getD, getElem?_cons_succ, getElem?_replicate]
    split <;> simp <;> omega

theorem faceEdges_fan3 (m : ℕ) : faceEdges (fan3N (m + 6)) = fan3E m := by
  rw [faceEdges, cprsize_fan3, cpksize_fan3, adjE_fan3]

theorem adj_fan3_iff {m x y : ℕ} :
    adj (faceEdges (fan3N (m + 6))) x y = true ↔ FEP3 m x y ∨ FEP3 m y x := by
  rw [faceEdges_fan3, ← adj3_iff_fep, adj3_iff]
  simp only [adj, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor <;> rintro ⟨e, he, h⟩ <;> exact ⟨e, he, by tauto⟩

/-- The `i`-th neighbour of the hub going round: rings `2, 1, 0`, then the pentagons `m + 8, 2m + 10, …, m + 9`. -/
def nb3 (m i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 0 else if i = 3 then m + 8 else 2 * m + 14 - i

theorem nb3_spec (m i : ℕ) (hi : i < m + 6) :
    (i = 0 ∧ nb3 m i = 2) ∨ (i = 1 ∧ nb3 m i = 1) ∨ (i = 2 ∧ nb3 m i = 0) ∨ (i = 3 ∧ nb3 m i = m + 8) ∨
      (4 ≤ i ∧ i ≤ m + 5 ∧ nb3 m i + i = 2 * m + 14) := by
  unfold nb3; split_ifs <;> omega

/-- The hub's neighbours going round. -/
def fan3L (m : ℕ) : List ℕ := (range (m + 6)).map (nb3 m)

theorem fan3L_getD (m i : ℕ) (hi : i < m + 6) : (fan3L m).getD i 0 = nb3 m i := by
  simp [fan3L, getD_eq_getElem?_getD, hi]

theorem hub_adj_nb3 (m i : ℕ) (hi : i < m + 6) : FEP3 m (m + 7) (nb3 m i) ∨ FEP3 m (nb3 m i) (m + 7) := by
  unfold FEP3
  rcases nb3_spec m i hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
  all_goals first
    | (rw [h]; orpick)
    | (obtain ⟨y, hy⟩ : ∃ y, nb3 m i = y := ⟨_, rfl⟩; rw [hy] at h ⊢; orpick)

theorem cyc_of_fep3 (m i j : ℕ) (hi : i < m + 6) (hj : j < m + 6)
    (hh : FEP3 m (nb3 m i) (nb3 m j) ∨ FEP3 m (nb3 m j) (nb3 m i)) : CycNbr (m + 6) i j := by
  unfold CycNbr
  generalize hx : nb3 m i = x at hh
  generalize hy : nb3 m j = y at hh
  have h1 := nb3_spec m i hi; have h2 := nb3_spec m j hj
  rw [hx] at h1; rw [hy] at h2
  unfold FEP3 at hh
  omega

theorem fep3_next (m i : ℕ) (hi : i < m + 6) :
    FEP3 m (nb3 m i) (nb3 m ((i + 1) % (m + 6))) ∨ FEP3 m (nb3 m ((i + 1) % (m + 6))) (nb3 m i) := by
  have hmod : (i + 1) % (m + 6) = if i = m + 5 then 0 else i + 1 := by
    split_ifs with h
    · subst h; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  have h2 := nb3_spec m ((i + 1) % (m + 6)) (Nat.mod_lt _ (by omega))
  have h1 := nb3_spec m i hi
  rw [hmod] at h2 ⊢
  generalize nb3 m i = x at *
  generalize nb3 m (if i = m + 5 then 0 else i + 1) = y at *
  unfold FEP3
  by_cases hl : i = m + 5
  · simp only [hl, ite_true] at h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> try (exfalso; omega)
    rcases h2 with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> try (exfalso; omega)
    obtain rfl : x = m + 9 := by omega
    subst h'; orpick
  · simp only [hl, ite_false] at h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> try (exfalso; omega)
    all_goals rcases h2 with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> try (exfalso; omega)
    all_goals first
      | (subst h; subst h'; orpick)
      | (subst h'; orpick)
      | (subst h; orpick)
      | orpick

theorem fep3_of_cyc (m i j : ℕ) (hi : i < m + 6) (hj : j < m + 6) (h : CycNbr (m + 6) i j) :
    FEP3 m (nb3 m i) (nb3 m j) ∨ FEP3 m (nb3 m j) (nb3 m i) := by
  unfold CycNbr at h
  rcases h with rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have := fep3_next m i hi; rwa [Nat.mod_eq_of_lt hj] at this
  · have := fep3_next m j hj; rw [Nat.mod_eq_of_lt hi] at this; exact this.symm
  · have := fep3_next m j hj; rw [show j + 1 = m + 6 by omega, Nat.mod_self] at this; exact this.symm
  · have := fep3_next m i hi; rwa [show i + 1 = m + 6 by omega, Nat.mod_self] at this

theorem label_nb3 (m i : ℕ) (hi : i < m + 6) :
    label (fan3N (m + 6)) (nb3 m i) = if i < 3 then 0 else 5 := by
  rw [label_fan3]
  rcases nb3_spec m i hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
  · rw [h]; split_ifs <;> omega
  · rw [h]; split_ifs <;> omega
  · rw [h]; split_ifs <;> omega
  · rw [h]; split_ifs <;> omega
  · split_ifs <;> omega

/-- **The hub link of the n − 3 fan, every `n = m + 6`.** -/
theorem fan3_link (m : ℕ) :
    HubLink (fan3N (m + 6)) (m + 7) (m + 6) (fan3L m) ([0, 0, 0] ++ replicate (m + 3) 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cprsize_fan3]
  · rw [cprsize_fan3, cpksize_fan3]; omega
  · rw [label_fan3]; simp
  · simp [fan3L]
  · rw [fan3L, nodup_map_iff_inj_on nodup_range]
    intro a ha b hb hab
    simp only [mem_range] at ha hb
    have := nb3_spec m a ha; have := nb3_spec m b hb; omega
  · intro x
    rw [adj_fan3_iff, fan3L, mem_map]
    simp only [mem_range]
    constructor
    · intro h
      unfold FEP3 at h
      have hx : x = 2 ∨ x = 1 ∨ x = 0 ∨ x = m + 8 ∨ (m + 9 ≤ x ∧ x ≤ 2 * m + 10) := by omega
      rcases hx with rfl | rfl | rfl | rfl | hx
      · exact ⟨0, by omega, by simp [nb3]⟩
      · exact ⟨1, by omega, by simp [nb3]⟩
      · exact ⟨2, by omega, by simp [nb3]⟩
      · exact ⟨3, by omega, by simp [nb3]⟩
      · exact ⟨2 * m + 14 - x, by omega, by have := nb3_spec m (2 * m + 14 - x) (by omega); omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact hub_adj_nb3 m i hi
  · intro i j hi hj
    rw [fan3L_getD m i hi, fan3L_getD m j hj, adj_fan3_iff]
    exact ⟨cyc_of_fep3 m i j hi hj, fep3_of_cyc m i j hi hj⟩
  · have hr : range (m + 6) = [0, 1, 2] ++ range' 3 (m + 3) := by
      rw [range_eq_range', show m + 6 = 3 + (m + 3) by omega, ← range'_append_1]; rfl
    rw [fan3L, map_map, hr, map_append, map_congr_left (l := range' 3 (m + 3)) (g := fun _ => 5)
        (fun i hi => by
          rw [mem_range'_1] at hi
          rw [Function.comp_apply, label_nb3 m i (by omega), if_neg (by omega)]),
      map_const', length_range']
    simp only [map_cons, map_nil, Function.comp_apply, label_nb3 m 0 (by omega), label_nb3 m 1 (by omega),
      label_nb3 m 2 (by omega)]
    rfl

/-- **Every member of the n − 3 fan has the drawn shape** (`n ≥ 6`): ring size `n + 1`, `n − 2` kernel faces, and
the hub link `HubLink` (hub with `n` sides; neighbours going round: three ring faces, then `n − 3` pentagons). -/
theorem fan3_shape_allN (n : ℕ) (hn : 6 ≤ n) :
    cprsize (fan3N n) = n + 1 ∧ cpksize (fan3N n) = n - 2 ∧
      ∃ h L, HubLink (fan3N n) h n L ([0, 0, 0] ++ replicate (n - 3) 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  refine ⟨by rw [cprsize_fan3], by rw [cpksize_fan3]; omega, m + 7, fan3L m, ?_⟩
  rw [show m + 6 - 3 = m + 3 by omega]
  exact fan3_link m

/-! ### Negative controls -/

theorem ctl_run (m : ℕ) :
    ¬ HubLink (fan3N (m + 6)) (m + 7) (m + 6) (fan3L m) ([0, 0] ++ replicate (m + 4) 5) := by
  intro h
  have e := congrArg (·[2]?) (h.2.2.2.2.2.2.2.symm.trans (fan3_link m).2.2.2.2.2.2.2)
  simp at e

theorem ctl_deg (m : ℕ) :
    ¬ HubLink (fan3N (m + 6)) (m + 7) (m + 7) (fan3L m) ([0, 0, 0] ++ replicate (m + 4) 5) := by
  intro h
  have e := h.2.2.1.symm.trans (fan3_link m).2.2.1
  omega

theorem ctl_chord (m : ℕ) :
    adj (faceEdges (fan3N (m + 6))) ((fan3L m).getD 0 0) ((fan3L m).getD 3 0) = false := by
  have := ((fan3_link m).2.2.2.2.2.2.1 0 3 (by omega) (by omega)).not
  unfold CycNbr at this
  simpa using this.mpr (by omega)

end FourColor.F3ShapeN

