import FourColorGeometry.F7.F7Near
import FourColorGeometry.Fan.FanDarts

/-! # The contract of F7(n), odd n, and its lifted darts

Reducer C as a plain contract: a spider at the hub (feet `r₁, r₃, …, r_(j+2), r_(j+4)`) and the
tree `r_(j+5) – v1 – S – {r_(j+7), r_(j+9)}`.  Hub degree `n = j + 8`, `j = 2U + 1`. -/

namespace FourColor

open _root_.List

/-- Contract edge indices (into `f7C (2U+1)`, the port's `ctrenum` order). -/
def f7CC (U : ℕ) : List ℕ :=
  [0, 6] ++ (range (U + 1)).map (fun u => 9 + 8 * u) ++ (range (U + 1)).map (fun u => 12 + 8 * u) ++
    [8 * U + 19, 8 * U + 20, 8 * U + 23, 8 * U + 26, 8 * U + 32, 8 * U + 34]

theorem mem_f7CC (U x : ℕ) : x ∈ f7CC U ↔ (x = 0 ∨ x = 6) ∨ (∃ u, u < U + 1 ∧ 9 + 8 * u = x) ∨
    (∃ u, u < U + 1 ∧ 12 + 8 * u = x) ∨ (x = 8 * U + 19 ∨ x = 8 * U + 20 ∨ x = 8 * U + 23 ∨
      x = 8 * U + 26 ∨ x = 8 * U + 32 ∨ x = 8 * U + 34) := by
  simp [f7CC, or_assoc]

/-- The configuration F7 with hub degree `2U + 9` and reducer C as contract. -/
def cfF7 (U : ℕ) : Config := ⟨false, f7CC U, f7Prog (2 * U + 1)⟩

theorem cfF7_prog (U : ℕ) : (cfF7 U).prog = f7Prog (2 * U + 1) := rfl

theorem ctrmsize_f7B (j : ℕ) : ctrmsize (f7B j) = 4 * j + 23 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [f7B]
    show ctrmsize (.H :: .R 1 :: .Y :: .R (j + 10) :: f7B j) = _
    simp only [ctrmsize, ih]; omega

theorem ctrmsize_f7 (j : ℕ) : ctrmsize (f7Prog j) = 4 * j + 32 := by
  rw [f7Prog]
  show ctrmsize (.H :: .R (j + 10) :: .H :: .R 1 :: .H :: .R (j + 9) :: f7B j) = _
  simp only [ctrmsize, ctrmsize_f7B]

theorem length_f7BC : ∀ i b0 s kn a z, (f7BC i b0 s kn a z).length = 4 * i + 23 := by
  intro i
  induction i with
  | zero => intro b0 s kn a z; rfl
  | succ i ih => intro b0 s kn a z; simp only [f7BC, length_cons, ih]; omega

theorem length_f7C (j : ℕ) : (f7C j).length = 4 * j + 32 := by
  simp only [f7C, length_append, length_cons, length_nil, length_f7BC]; omega

theorem getD_f7BC_blk (d : ℕ × ℕ) : ∀ i b0 s kn a z t, t < i →
    (f7BC i b0 s kn a z).getD (4 * t) d = (s + t, kn + t) ∧
    (f7BC i b0 s kn a z).getD (4 * t + 3) d = (z, kn + t) := by
  intro i
  induction i with
  | zero => intro b0 s kn a z t h; omega
  | succ i ih =>
    intro b0 s kn a z t h
    cases t with
    | zero => simp [f7BC]
    | succ t =>
      obtain ⟨h1, h2⟩ := ih kn (s + 1) (kn + 1) a z t (by omega)
      rw [f7BC, show 4 * (t + 1) = 4 * t + 1 + 1 + 1 + 1 by omega,
        show 4 * t + 1 + 1 + 1 + 1 + 3 = (4 * t + 3) + 1 + 1 + 1 + 1 by omega]
      simp only [getD_cons_succ]
      rw [h1, h2, show s + 1 + t = s + (t + 1) by omega, show kn + 1 + t = kn + (t + 1) by omega]
      exact ⟨rfl, rfl⟩

theorem getD_f7BC_tail (d : ℕ × ℕ) : ∀ i b0 s kn a z, ∃ b, ∀ r,
    (f7BC i b0 s kn a z).getD (4 * i + r) d = (f7TailC b (s + i) (kn + i) a z).getD r d := by
  intro i
  induction i with
  | zero => intro b0 s kn a z; exact ⟨b0, fun r => by simp [f7BC]⟩
  | succ i ih =>
    intro b0 s kn a z
    obtain ⟨b, hb⟩ := ih kn (s + 1) (kn + 1) a z
    refine ⟨b, fun r => ?_⟩
    rw [f7BC, show 4 * (i + 1) + r = (4 * i + r) + 1 + 1 + 1 + 1 by omega]
    simp only [getD_cons_succ]
    rw [hb r, show s + 1 + i = s + (i + 1) by omega, show kn + 1 + i = kn + (i + 1) by omega]

/-- The contract edges, as a relation on face names (`j = 2U + 1`). -/
def Sp7 (j x y : ℕ) : Prop :=
  (x = 1 ∧ y = j + 11) ∨ (x = j + 11 ∧ y = j + 13) ∨
  (x % 2 = 1 ∧ 3 ≤ x ∧ x ≤ j + 2 ∧ y = x + j + 11) ∨
  (x = j + 13 ∧ j + 14 ≤ y ∧ y ≤ 2 * j + 13 ∧ (y + j) % 2 = 0) ∨
  (x = j + 13 ∧ y = 2 * j + 15) ∨ (x = j + 4 ∧ y = 2 * j + 15) ∨
  (x = j + 5 ∧ y = 2 * j + 16) ∨ (x = 2 * j + 16 ∧ y = 2 * j + 17) ∨
  (x = 2 * j + 17 ∧ y = j + 7) ∨ (x = 2 * j + 17 ∧ y = j + 9)

def SpS7 (j x y : ℕ) : Prop := Sp7 j x y ∨ Sp7 j y x

theorem SpS7.symm {j x y : ℕ} (h : SpS7 j x y) : SpS7 j y x := Or.symm h

theorem sp_of_f7CC {U i : ℕ} (hi : i ∈ f7CC U) :
    Sp7 (2 * U + 1) ((f7C (2 * U + 1)).getD i (0, 0)).1 ((f7C (2 * U + 1)).getD i (0, 0)).2 := by
  set j := 2 * U + 1 with hj
  have hpre : ∀ r, (f7C j).getD (9 + r) (0, 0) =
      (f7BC j (j + 12) 3 (j + 14) 0 (j + 13)).getD r (0, 0) := by
    intro r
    rw [f7C, gD_app_right _ _ _ _ (by simp)]
    simp
  obtain ⟨b, hb⟩ := getD_f7BC_tail (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13)
  have htl : ∀ r, (f7C j).getD (9 + (4 * j + r)) (0, 0) =
      (f7TailC b (3 + j) (j + 14 + j) 0 (j + 13)).getD r (0, 0) := fun r => by rw [hpre, hb]
  rw [mem_f7CC] at hi
  rcases hi with (rfl | rfl) | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl)
  · simp [f7C, Sp7]
  · simp [f7C, Sp7]
  · rw [show 9 + 8 * u = 9 + 4 * (2 * u) by omega, hpre,
      (getD_f7BC_blk (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13) (2 * u) (by omega)).1]
    unfold Sp7; dsimp only; omega
  · rw [show 12 + 8 * u = 9 + (4 * (2 * u) + 3) by omega, hpre,
      (getD_f7BC_blk (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13) (2 * u) (by omega)).2]
    unfold Sp7; omega
  · rw [show 8 * U + 19 = 9 + (4 * j + 6) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega
  · rw [show 8 * U + 20 = 9 + (4 * j + 7) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega
  · rw [show 8 * U + 23 = 9 + (4 * j + 10) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega
  · rw [show 8 * U + 26 = 9 + (4 * j + 13) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega
  · rw [show 8 * U + 32 = 9 + (4 * j + 19) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega
  · rw [show 8 * U + 34 = 9 + (4 * j + 21) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega

/-- **Every lifted dart of the F7 contract runs along a contract edge.** -/
theorem f7_dart {U : ℕ} {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfF7 U)) :
    SpS7 (2 * U + 1) d.2.1 d.2.2 := by
  obtain ⟨i, hi, hm, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  set j := 2 * U + 1
  have hL : ctrmsize (cfF7 U).prog = (f7C j).length := by
    rw [length_f7C, cfF7_prog, ctrmsize_f7]
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add] at hm
  have hcp := cfF7_prog U
  have hb := ctrband_eq_band (f7Prog j) (range (j + 11)) (range' (j + 11) (j + 8))
    (singleMask (ctrmsize (cfF7 U).prog) i) (RYH_f7Prog _) (f7Prog_isConfig j).2
    (by rw [range_append_range']; exact nodup_range) (by simp [cprsize_f7])
    (by simp [cpksize_f7]) (by rw [length_singleMask, hcp])
  rw [ctrE_f7, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, range_append_range', length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  have hsp := sp_of_f7CC hm.2
  rcases hbt with h | h <;> rcases hbh with h' | h'
  · exact absurd (h.symm.trans h') hne
  · rw [← h, ← h']; exact Or.inl hsp
  · rw [← h, ← h']; exact Or.inr hsp
  · exact absurd (h.symm.trans h') hne

end FourColor
