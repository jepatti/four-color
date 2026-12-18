import FourColorGeometry.Shape.LinkIso
import FourColorGeometry.F7Low.NestedIso
import FourColorGeometry.F7Low.ShapeN
import FourColorGeometry.F7.F7Rows

/-! # The nested heptagon program `f7G n` has the drawn shape at every hub degree `n ≥ 5`

`F7Low.Nested.f7G_shape` decides the shape of `f7G n` for hubs 5..20 only. Here it holds for every `n ≥ 5`, in the
form of `F7Low.ShapeAt.f7At_shape_allN` (`Shape.HubLink`, read off the map):

* hubs `n ≥ 8`: `f7G n` and `f7Prog (n - 8)` build pointed-isomorphic maps (`f7G_iso`), and a hub link passes
  along a pointed isomorphism (`Shape.hubLink_iso`), so the links of `F7ShapeN.f7Prog_shape` give those of `f7G n`;
* hubs 5, 6, 7: the links by `decide` (`Shape.hubLinkB`, proved sound).

The ring and kernel sizes are counted on the program. -/

namespace FourColor.F7Low

open _root_.List Shape F7ShapeN

theorem cpksize_f7GB (k : ℕ) : cpksize (f7GB k) = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [f7GB, List.cons_append, List.nil_append, cpksize, ih]

theorem cprsize_f7G (n : ℕ) (hn : 5 ≤ n) : cprsize (f7G n) = n + 3 := by
  simp only [f7G, List.cons_append, List.nil_append, cprsize, cprsize_f7GB]; omega

theorem cpksize_f7G (n : ℕ) (hn : 5 ≤ n) : cpksize (f7G n) = n := by
  simp only [f7G, List.cons_append, List.nil_append, cpksize, cpksize_f7GB]; omega

theorem f7GB_all (k : ℕ) : (f7GB k).all isCfgStep = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [f7GB, ih, isCfgStep]

theorem f7GB_last (k : ℕ) : (f7GB k).getLast? = some .Y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [f7GB, List.getLast?_append, ih]; rfl

theorem f7G_all (n : ℕ) : (f7G n).all isCfgStep = true := by simp [f7G, f7GB_all, isCfgStep]

theorem configProg_f7G (n : ℕ) : ConfigProg (f7G n) :=
  configProg_of_bool (f7G_all n) (by rw [f7G, List.getLast?_append, f7GB_last]; rfl)

theorem ryh_f7G (n : ℕ) : RYH (f7G n) := fun s hs => by
  have := List.all_eq_true.1 (f7G_all n) s hs
  cases s <;> simp_all [isCfgStep]

/-- **The nested heptagon program has the drawn shape at every hub degree `n ≥ 5`**: ring size `n + 3`, `n`
kernel faces; a hub with `n` sides whose neighbours going round (an induced cycle) are three ring faces, a
heptagon, `n − 4` pentagons; a heptagon whose neighbours going round are three ring faces, the hub, three
pentagons. -/
theorem f7G_shape_allN (n : ℕ) (hn : 5 ≤ n) :
    cprsize (f7G n) = n + 3 ∧ cpksize (f7G n) = n ∧
      (∃ h L, HubLink (f7G n) h n L ([0, 0, 0, 7] ++ replicate (n - 4) 5)) ∧
      (∃ s L, HubLink (f7G n) s 7 L [0, 0, 0, n, 5, 5, 5]) := by
  refine ⟨cprsize_f7G n hn, cpksize_f7G n hn, ?_⟩
  obtain h | h | h | h : n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n := by omega
  · subst h
    exact ⟨⟨_, _, hubLink_of_B (cp := f7G 5) (h := 8) (L := [0, 7, 6, 9, 10]) (by decide +kernel)⟩,
      ⟨_, _, hubLink_of_B (cp := f7G 5) (h := 9) (L := [4, 5, 6, 8, 10, 11, 12]) (by decide +kernel)⟩⟩
  · subst h
    exact ⟨⟨_, _, hubLink_of_B (cp := f7G 6) (h := 9) (L := [0, 8, 7, 10, 12, 11]) (by decide +kernel)⟩,
      ⟨_, _, hubLink_of_B (cp := f7G 6) (h := 10) (L := [5, 6, 7, 9, 12, 13, 14]) (by decide +kernel)⟩⟩
  · subst h
    exact ⟨⟨_, _, hubLink_of_B (cp := f7G 7) (h := 10) (L := [0, 9, 8, 11, 14, 13, 12]) (by decide +kernel)⟩,
      ⟨_, _, hubLink_of_B (cp := f7G 7) (h := 11) (L := [6, 7, 8, 10, 14, 15, 16]) (by decide +kernel)⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
    obtain ⟨-, -, h3, h4⟩ := f7Prog_shape j
    have φ := (f7G_iso j).symm
    have hc := configProg_f7G (j + 8)
    have hr := ryh_f7G (j + 8)
    rw [show j + 8 - 4 = j + 4 by omega]
    exact ⟨hubLink_iso φ (f7Prog_isConfig j) hc (RYH_f7Prog j) hr h3,
      hubLink_iso φ (f7Prog_isConfig j) hc (RYH_f7Prog j) hr h4⟩

/-! ### Negative control -/

theorem label_f7_ne (j x : ℕ) : label (f7Prog j) x ≠ j + 9 := by
  rw [label_f7]; split_ifs <;> omega

/-- Control: no heptagon of `f7G (j + 8)` has a neighbour with `j + 9` sides. The same transfer
(`hubLink_iso`, now from `f7G` to `f7Prog`) refutes it, since no face of `f7Prog j` has `j + 9` sides. -/
theorem ctl_f7G_hep (j : ℕ) : ¬ ∃ s L, HubLink (f7G (j + 8)) s 7 L [0, 0, 0, j + 9, 5, 5, 5] := by
  rintro ⟨s, L, H⟩
  obtain ⟨s', L', H'⟩ := hubLink_iso (f7G_iso j) (configProg_f7G _) (f7Prog_isConfig j) (ryh_f7G _)
    (RYH_f7Prog j) H
  have hm : j + 9 ∈ L'.map (label (f7Prog j)) := by rw [H'.2.2.2.2.2.2.2]; simp
  obtain ⟨x, -, hx⟩ := List.mem_map.mp hm
  exact label_f7_ne j x hx

end FourColor.F7Low
