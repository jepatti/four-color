import FourColorGeometry.Fan.Even.EvenContract

/-! # The contract lists of Franklin's even merge and their masks -/

namespace FourColor

open _root_.List

local notation:max "F" k:max => replicate k false

/-- Franklin's even merge (hub `2W + 6`) with optional edges: `b` = hub edge of kf 2 (index 9),
`d` = the flip edge v(m+4) kf 2 (index `6W + 17`), `l` = hub edge of v(m+4) (index `8W + 18`). -/
def fccP (b d l : Bool) (W : ℕ) : List ℕ :=
  [0, 5, 6] ++ (if b then [9] else []) ++ (range (W + 1)).map (fun i => 14 + 6 * i) ++
    (if d then [6 * W + 17] else []) ++ (range W).map (fun t => 6 * W + 18 + 2 * t) ++
    (if l then [8 * W + 18] else [])

theorem mem_fccP (b d l : Bool) (W x : ℕ) : x ∈ fccP b d l W ↔ (x = 0 ∨ x = 5 ∨ x = 6) ∨
    (b = true ∧ x = 9) ∨ (∃ i, i < W + 1 ∧ 14 + 6 * i = x) ∨ (d = true ∧ x = 6 * W + 17) ∨
    (∃ t, t < W ∧ 6 * W + 18 + 2 * t = x) ∨ (l = true ∧ x = 8 * W + 18) := by
  cases b <;> cases d <;> cases l <;> simp [fccP, or_assoc, eq_comm]

theorem not_mem_fccP {b d l : Bool} {W x : ℕ} (h0 : x ≠ 0 ∧ x ≠ 5 ∧ x ≠ 6) (h9 : b = true → x ≠ 9)
    (h1 : ∀ i, i < W + 1 → 14 + 6 * i ≠ x) (h2 : d = true → x ≠ 6 * W + 17)
    (h3 : ∀ t, t < W → 6 * W + 18 + 2 * t ≠ x) (h4 : l = true → x ≠ 8 * W + 18) :
    decide (x ∈ fccP b d l W) = false := by
  rw [decide_eq_false_iff_not, mem_fccP]
  rintro ((h | h | h) | ⟨hb, h⟩ | ⟨i, hi, h⟩ | ⟨hd, h⟩ | ⟨t, ht, h⟩ | ⟨hl, h⟩)
  all_goals first | omega | exact h1 i hi h | exact h3 t ht h | exact h9 hb h | exact h2 hd h |
    exact h4 hl h

theorem fccP_blk {b d l : Bool} {W i : ℕ} (hi : i < W + 1) : decide (14 + 6 * i ∈ fccP b d l W) = true := by
  rw [decide_eq_true_iff, mem_fccP]; exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))

theorem fccP_tl {b d l : Bool} {W t : ℕ} (ht : t < W) :
    decide (6 * W + 18 + 2 * t ∈ fccP b d l W) = true := by
  rw [decide_eq_true_iff, mem_fccP]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩))))

theorem fccP_d {b d l : Bool} {W : ℕ} : decide (6 * W + 17 ∈ fccP b d l W) = d := by
  cases d
  · exact not_mem_fccP (by omega) (fun _ => by omega) (fun i _ => by omega) (by simp)
      (fun t _ => by omega) (fun _ => by omega)
  · rw [decide_eq_true_iff, mem_fccP]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem ctrmsize_fanE (W : ℕ) : ctrmsize (fanProg (2 * W + 6)) = 14 + 3 * (2 * W + 1) + (2 * W + 2) := by
  rw [fanProg_eq]
  simp only [ctrmsize, ctrmsize_blocks, fanRest]
  rw [show 2 * W + 2 = (2 * W + 1) + 1 by omega, ctrmsize_Ys]
  omega


theorem seg6E (b d l : Bool) (W k : ℕ) (hk : k < W) :
    ctrmaskRec (fccP b d l W) (14 + 6 * k) 6 = [true, false, false, false, false, false] := by
  rw [ctrmaskRec_six, fccP_blk (by omega)]
  simp only [cons.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact not_mem_fccP (by omega) (fun _ => by omega) (fun i _ => by omega) (fun _ => by omega)
      (fun t _ => by omega) (fun _ => by omega)

theorem maskBlocksE (b d l : Bool) (W : ℕ) : ∀ k, k ≤ W →
    ctrmaskRec (fccP b d l W) 14 (6 * k) = (tf k).flatMap (fun c => [c, false, false]) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [show 6 * (k + 1) = 6 * k + 6 by ring, ctrmaskRec_add, ih (by omega), seg6E b d l W k (by omega),
      tf_succ', flatMap_append]
    rfl

theorem maskPairsE (b d l : Bool) (W : ℕ) : ∀ k, k ≤ W →
    ctrmaskRec (fccP b d l W) (6 * W + 18) (2 * k) = tf k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, ctrmaskRec_add, ih (by omega), ctrmaskRec_two,
      show 6 * W + 18 + 2 * k = 6 * W + 18 + 2 * k from rfl, fccP_tl (by omega), tf_succ',
      not_mem_fccP (by omega) (fun _ => by omega) (fun i _ => by omega) (fun _ => by omega)
        (fun t _ => by omega) (fun _ => by omega)]

theorem fccP_l {b d l : Bool} {W : ℕ} : decide (8 * W + 18 ∈ fccP b d l W) = l := by
  cases l
  · exact not_mem_fccP (by omega) (fun _ => by omega) (fun i _ => by omega) (fun _ => by omega)
      (fun t _ => by omega) (by simp)
  · rw [decide_eq_true_iff, mem_fccP]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

/-- **The mask of `fccP b d l W`.** -/
theorem fanP_ctrmask (b d l : Bool) (W : ℕ) :
    ctrmask (fanProg (2 * W + 6)) (fccP b d l W) = maskP b d l W := by
  rw [ctrmask, ctrmsize_fanE, ctrmaskRec_add, ctrmaskRec_add, maskP]
  have hhead : ctrmaskRec (fccP b d l W) 0 14 =
      [true, false, false, false, false, true, true, false, false, b, false, false, false, false] := by
    rw [ctrmaskRec_congr (fccP b d l W) ([0, 5, 6] ++ if b then [9] else []) 0 14 (fun x _ hx => by
      rw [mem_fccP]
      have e : x ∈ ([0, 5, 6] ++ if b then [9] else []) ↔ (x = 0 ∨ x = 5 ∨ x = 6) ∨ (b = true ∧ x = 9) := by
        cases b <;> simp [or_assoc]
      rw [e]
      constructor
      · rintro ((h | h | h) | ⟨hb, h⟩ | ⟨i, hi, h⟩ | ⟨hd, h⟩ | ⟨t, ht, h⟩ | ⟨hl, h⟩) <;>
          first | omega | exact Or.inl (by omega) | exact Or.inr ⟨hb, h⟩
      · rintro ((h | h | h) | ⟨hb, h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl ⟨hb, h⟩))]
    cases b <;> rfl
  rw [hhead]
  have hblk : ctrmaskRec (fccP b d l W) (0 + 14) (3 * (2 * W + 1)) =
      (tf W ++ [true]).flatMap (fun c => [c, false, false]) := by
    rw [show 3 * (2 * W + 1) = 6 * W + 3 by ring, ctrmaskRec_add, show 0 + 14 = 14 from rfl,
      maskBlocksE b d l W W le_rfl, flatMap_append]
    congr 1
    show [decide (14 + 6 * W ∈ fccP b d l W), decide (14 + 6 * W + 1 ∈ fccP b d l W),
      decide (14 + 6 * W + 1 + 1 ∈ fccP b d l W)] = _
    rw [fccP_blk (by omega)]
    simp only [flatMap_cons, flatMap_nil, append_nil, cons.injEq, true_and, and_true]
    constructor <;>
    exact not_mem_fccP (by omega) (fun _ => by omega) (fun i _ => by omega) (fun _ => by omega)
      (fun t _ => by omega) (fun _ => by omega)
  rw [hblk]
  have htl : ctrmaskRec (fccP b d l W) (0 + 14 + 3 * (2 * W + 1)) (2 * W + 2) = d :: (tf W ++ [l]) := by
    rw [show 2 * W + 2 = 1 + (2 * W + 1) by omega, ctrmaskRec_add, ctrmaskRec_add,
      show 0 + 14 + 3 * (2 * W + 1) + 1 = 6 * W + 18 by ring, maskPairsE b d l W W le_rfl,
      show 6 * W + 18 + 2 * W = 8 * W + 18 by ring]
    show [decide (0 + 14 + 3 * (2 * W + 1) ∈ fccP b d l W)] ++ (tf W ++ [decide (8 * W + 18 ∈ fccP b d l W)]) = _
    rw [show 0 + 14 + 3 * (2 * W + 1) = 6 * W + 17 by ring, fccP_d, fccP_l]
    rfl
  rw [show 0 + (14 + 3 * (2 * W + 1)) = 0 + 14 + 3 * (2 * W + 1) by ring, htl]

end FourColor

namespace FourColor

/-- The even fan (hub `2W + 6`) with the contract `fccP b d l W`. -/
def cfFanP (b d l : Bool) (W : ℕ) : Config := ⟨false, fccP b d l W, fanProg (2 * W + 6)⟩

/-- Flip-route sub-contracts of Franklin's merge. -/
def cfFanA (W : ℕ) : Config := cfFanP true false false W
def cfFanB (W : ℕ) : Config := cfFanP false false true W
def cfFanC (W : ℕ) : Config := cfFanP false true false W

/-- **`cfctr` succeeds on every sparse choice, every even hub `2W + 6`.** -/
theorem cfctr_fanP {b d l : Bool} (hs : notSparse l d b = false) (W : ℕ) :
    ∃ cpc, cfctr (cfFanP b d l W).prog
      (List.replicate (cprsize (cfFanP b d l W).prog) false) (cfcontractMask (cfFanP b d l W)) = some cpc := by
  have h := fanP_ctr W b d l hs
  simp only [cfFanP, cfcontractMask, fanP_ctrmask, cprsize_fan] at h ⊢
  rw [show 2 * W + 6 + 1 = 2 * W + 7 by omega]
  exact Option.isSome_iff_exists.mp h

theorem cfctr_fanA (W : ℕ) : ∃ cpc, cfctr (cfFanA W).prog
    (List.replicate (cprsize (cfFanA W).prog) false) (cfcontractMask (cfFanA W)) = some cpc :=
  cfctr_fanP (b := true) (d := false) (l := false) rfl W
theorem cfctr_fanB (W : ℕ) : ∃ cpc, cfctr (cfFanB W).prog
    (List.replicate (cprsize (cfFanB W).prog) false) (cfcontractMask (cfFanB W)) = some cpc :=
  cfctr_fanP (b := false) (d := false) (l := true) rfl W
theorem cfctr_fanC (W : ℕ) : ∃ cpc, cfctr (cfFanC W).prog
    (List.replicate (cprsize (cfFanC W).prog) false) (cfcontractMask (cfFanC W)) = some cpc :=
  cfctr_fanP (b := false) (d := true) (l := false) rfl W

example : (cfFanA 0).contract = [0, 5, 6, 9, 14] := rfl
example : (cfFanB 0).contract = [0, 5, 6, 14, 18] := rfl
example : (cfFanC 0).contract = [0, 5, 6, 14, 17] := rfl
example : (cfFanA 2).contract = [0, 5, 6, 9, 14, 20, 26, 30, 32] := rfl

end FourColor

