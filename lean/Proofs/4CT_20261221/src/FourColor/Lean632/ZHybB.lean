import FourColor.Lean632.ZHybQ

/-!
# Configuration 1: the table, the entries and the contract

-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor
namespace Bulk
namespace ZHyb

open FourColor.Masks

theorem hT : T = packIdx ms dm L := by decide +kernel

theorem hlast : lastAll ms dm = true := by decide +kernel

theorem hchk : ms.consistentCheck = true := by decide +kernel

theorem hrps : ZMask.rankPairs = buildRank goodMask wl := by decide +kernel

theorem hlwchk : ZMask.rankPairs.all (fun q => q.2 &&& ms.full == q.2) = true := by
  decide +kernel

theorem hfree_0 : freeCheckT ms dm P (knownMask dm R) goodMask (0 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_1 : freeCheckT ms dm P (knownMask dm R) goodMask (1 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_2 : freeCheckT ms dm P (knownMask dm R) goodMask (2 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_3 : freeCheckT ms dm P (knownMask dm R) goodMask (3 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_4 : freeCheckT ms dm P (knownMask dm R) goodMask (4 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_5 : freeCheckT ms dm P (knownMask dm R) goodMask (5 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_6 : freeCheckT ms dm P (knownMask dm R) goodMask (6 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_7 : freeCheckT ms dm P (knownMask dm R) goodMask (7 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_8 : freeCheckT ms dm P (knownMask dm R) goodMask (8 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_9 : freeCheckT ms dm P (knownMask dm R) goodMask (9 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_10 : freeCheckT ms dm P (knownMask dm R) goodMask (10 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_11 : freeCheckT ms dm P (knownMask dm R) goodMask (11 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_12 : freeCheckT ms dm P (knownMask dm R) goodMask (12 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_13 : freeCheckT ms dm P (knownMask dm R) goodMask (13 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_14 : freeCheckT ms dm P (knownMask dm R) goodMask (14 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_15 : freeCheckT ms dm P (knownMask dm R) goodMask (15 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_16 : freeCheckT ms dm P (knownMask dm R) goodMask (16 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_17 : freeCheckT ms dm P (knownMask dm R) goodMask (17 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_18 : freeCheckT ms dm P (knownMask dm R) goodMask (18 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_19 : freeCheckT ms dm P (knownMask dm R) goodMask (19 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_20 : freeCheckT ms dm P (knownMask dm R) goodMask (20 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_21 : freeCheckT ms dm P (knownMask dm R) goodMask (21 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_22 : freeCheckT ms dm P (knownMask dm R) goodMask (22 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_23 : freeCheckT ms dm P (knownMask dm R) goodMask (23 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_24 : freeCheckT ms dm P (knownMask dm R) goodMask (24 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_25 : freeCheckT ms dm P (knownMask dm R) goodMask (25 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_26 : freeCheckT ms dm P (knownMask dm R) goodMask (26 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_27 : freeCheckT ms dm P (knownMask dm R) goodMask (27 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_28 : freeCheckT ms dm P (knownMask dm R) goodMask (28 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_29 : freeCheckT ms dm P (knownMask dm R) goodMask (29 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_30 : freeCheckT ms dm P (knownMask dm R) goodMask (30 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_31 : freeCheckT ms dm P (knownMask dm R) goodMask (31 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_32 : freeCheckT ms dm P (knownMask dm R) goodMask (32 * 1000) 1000 = true := by
  decide +kernel

theorem hfree_33 : freeCheckT ms dm P (knownMask dm R) goodMask (33 * 1000) 1000 = true := by
  decide +kernel

theorem hfree : ∀ k, k < 34 →
    freeCheckT ms dm P (knownMask dm R) goodMask (k * 1000) 1000 = true := by
  intro k hk
  match k, hk with
  | 0, _ => exact hfree_0
  | 1, _ => exact hfree_1
  | 2, _ => exact hfree_2
  | 3, _ => exact hfree_3
  | 4, _ => exact hfree_4
  | 5, _ => exact hfree_5
  | 6, _ => exact hfree_6
  | 7, _ => exact hfree_7
  | 8, _ => exact hfree_8
  | 9, _ => exact hfree_9
  | 10, _ => exact hfree_10
  | 11, _ => exact hfree_11
  | 12, _ => exact hfree_12
  | 13, _ => exact hfree_13
  | 14, _ => exact hfree_14
  | 15, _ => exact hfree_15
  | 16, _ => exact hfree_16
  | 17, _ => exact hfree_17
  | 18, _ => exact hfree_18
  | 19, _ => exact hfree_19
  | 20, _ => exact hfree_20
  | 21, _ => exact hfree_21
  | 22, _ => exact hfree_22
  | 23, _ => exact hfree_23
  | 24, _ => exact hfree_24
  | 25, _ => exact hfree_25
  | 26, _ => exact hfree_26
  | 27, _ => exact hfree_27
  | 28, _ => exact hfree_28
  | 29, _ => exact hfree_29
  | 30, _ => exact hfree_30
  | 31, _ => exact hfree_31
  | 32, _ => exact hfree_32
  | 33, _ => exact hfree_33
  | k + 34, h => exact absurd h (by omega)

theorem hE_1_0 : resCheckT ms ZMask.certMask P E_1_0 = true := by decide +kernel

theorem hE_1_1 : resCheckT ms ZMask.certMask P E_1_1 = true := by decide +kernel

theorem hE_2_0 : resCheckT ms ZMask.certMask P E_2_0 = true := by decide +kernel

theorem hE_2_1 : resCheckT ms ZMask.certMask P E_2_1 = true := by decide +kernel

theorem hE_3_0 : resCheckT ms ZMask.certMask P E_3_0 = true := by decide +kernel

theorem hE_3_1 : resCheckT ms ZMask.certMask P E_3_1 = true := by decide +kernel

theorem hE_4_0 : resCheckT ms ZMask.certMask P E_4_0 = true := by decide +kernel

theorem hE_4_1 : resCheckT ms ZMask.certMask P E_4_1 = true := by decide +kernel

theorem hE_5_0 : resCheckT ms ZMask.certMask P E_5_0 = true := by decide +kernel

theorem hE_5_1 : resCheckT ms ZMask.certMask P E_5_1 = true := by decide +kernel

theorem hE_5_2 : resCheckT ms ZMask.certMask P E_5_2 = true := by decide +kernel

theorem hE_6_0 : resCheckT ms ZMask.certMask P E_6_0 = true := by decide +kernel

theorem hE_6_1 : resCheckT ms ZMask.certMask P E_6_1 = true := by decide +kernel

theorem hE_6_2 : resCheckT ms ZMask.certMask P E_6_2 = true := by decide +kernel

theorem hE_7_0 : resCheckT ms ZMask.certMask P E_7_0 = true := by decide +kernel

theorem hE_7_1 : resCheckT ms ZMask.certMask P E_7_1 = true := by decide +kernel

theorem hE_7_2 : resCheckT ms ZMask.certMask P E_7_2 = true := by decide +kernel

theorem hE_8_0 : resCheckT ms ZMask.certMask P E_8_0 = true := by decide +kernel

theorem hE_8_1 : resCheckT ms ZMask.certMask P E_8_1 = true := by decide +kernel

theorem hE_8_2 : resCheckT ms ZMask.certMask P E_8_2 = true := by decide +kernel

theorem hE_9_0 : resCheckT ms ZMask.certMask P E_9_0 = true := by decide +kernel

theorem hE_9_1 : resCheckT ms ZMask.certMask P E_9_1 = true := by decide +kernel

theorem hE_9_2 : resCheckT ms ZMask.certMask P E_9_2 = true := by decide +kernel

theorem hE_10_0 : resCheckT ms ZMask.certMask P E_10_0 = true := by decide +kernel

theorem hE_10_1 : resCheckT ms ZMask.certMask P E_10_1 = true := by decide +kernel

theorem hE_11_0 : resCheckT ms ZMask.certMask P E_11_0 = true := by decide +kernel

theorem hE_11_1 : resCheckT ms ZMask.certMask P E_11_1 = true := by decide +kernel

theorem hE_12_0 : resCheckT ms ZMask.certMask P E_12_0 = true := by decide +kernel

theorem hE_12_1 : resCheckT ms ZMask.certMask P E_12_1 = true := by decide +kernel

theorem hE_13_0 : resCheckT ms ZMask.certMask P E_13_0 = true := by decide +kernel

theorem hE_13_1 : resCheckT ms ZMask.certMask P E_13_1 = true := by decide +kernel

theorem hE_14_0 : resCheckT ms ZMask.certMask P E_14_0 = true := by decide +kernel

theorem hE_14_1 : resCheckT ms ZMask.certMask P E_14_1 = true := by decide +kernel

theorem hE_15_0 : resCheckT ms ZMask.certMask P E_15_0 = true := by decide +kernel

theorem hE_15_1 : resCheckT ms ZMask.certMask P E_15_1 = true := by decide +kernel

theorem hE_16_0 : resCheckT ms ZMask.certMask P E_16_0 = true := by decide +kernel

theorem hE_16_1 : resCheckT ms ZMask.certMask P E_16_1 = true := by decide +kernel

theorem hE_17_0 : resCheckT ms ZMask.certMask P E_17_0 = true := by decide +kernel

theorem hE_17_1 : resCheckT ms ZMask.certMask P E_17_1 = true := by decide +kernel

theorem hE_18_0 : resCheckT ms ZMask.certMask P E_18_0 = true := by decide +kernel

theorem hE_18_1 : resCheckT ms ZMask.certMask P E_18_1 = true := by decide +kernel

theorem hE_19_0 : resCheckT ms ZMask.certMask P E_19_0 = true := by decide +kernel

theorem hE_19_1 : resCheckT ms ZMask.certMask P E_19_1 = true := by decide +kernel

theorem hE_20_0 : resCheckT ms ZMask.certMask P E_20_0 = true := by decide +kernel

theorem hE_20_1 : resCheckT ms ZMask.certMask P E_20_1 = true := by decide +kernel

theorem hE_21_0 : resCheckT ms ZMask.certMask P E_21_0 = true := by decide +kernel

theorem hE_21_1 : resCheckT ms ZMask.certMask P E_21_1 = true := by decide +kernel

theorem hE_22_0 : resCheckT ms ZMask.certMask P E_22_0 = true := by decide +kernel

theorem hE_23_0 : resCheckT ms ZMask.certMask P E_23_0 = true := by decide +kernel

theorem hE_24_0 : resCheckT ms ZMask.certMask P E_24_0 = true := by decide +kernel

theorem hE_25_0 : resCheckT ms ZMask.certMask P E_25_0 = true := by decide +kernel

theorem hE_26_0 : resCheckT ms ZMask.certMask P E_26_0 = true := by decide +kernel

theorem hE_27_0 : resCheckT ms ZMask.certMask P E_27_0 = true := by decide +kernel

theorem hE_28_0 : resCheckT ms ZMask.certMask P E_28_0 = true := by decide +kernel

theorem hE_29_0 : resCheckT ms ZMask.certMask P E_29_0 = true := by decide +kernel

theorem hE_30_0 : resCheckT ms ZMask.certMask P E_30_0 = true := by decide +kernel

theorem hE_31_0 : resCheckT ms ZMask.certMask P E_31_0 = true := by decide +kernel

theorem hE_32_0 : resCheckT ms ZMask.certMask P E_32_0 = true := by decide +kernel

theorem hE : resCheckT ms ZMask.certMask P E = true := by
  simp only [E, EL, List.flatten_cons, List.flatten_nil, List.append_nil,
    E_0, E_1, E_2, E_3, E_4, E_5, E_6, E_7, E_8, E_9, E_10, E_11, E_12, E_13, E_14, E_15, E_16, E_17, E_18, E_19, E_20, E_21, E_22, E_23, E_24, E_25, E_26, E_27, E_28, E_29, E_30, E_31, E_32, resCheckT_append, resCheckT_nil,
    hE_1_0, hE_1_1, hE_2_0, hE_2_1, hE_3_0, hE_3_1, hE_4_0, hE_4_1, hE_5_0, hE_5_1, hE_5_2, hE_6_0, hE_6_1, hE_6_2, hE_7_0, hE_7_1, hE_7_2, hE_8_0, hE_8_1, hE_8_2, hE_9_0, hE_9_1, hE_9_2, hE_10_0, hE_10_1, hE_11_0, hE_11_1, hE_12_0, hE_12_1, hE_13_0, hE_13_1, hE_14_0, hE_14_1, hE_15_0, hE_15_1, hE_16_0, hE_16_1, hE_17_0, hE_17_1, hE_18_0, hE_18_1, hE_19_0, hE_19_1, hE_20_0, hE_20_1, hE_21_0, hE_21_1, hE_22_0, hE_23_0, hE_24_0, hE_25_0, hE_26_0, hE_27_0, hE_28_0, hE_29_0, hE_30_0, hE_31_0, hE_32_0, Bool.and_true]

theorem hU : ZMask.certMask = levelUnion wl := by decide +kernel

theorem hzero : (zeroMask dm R' &&& ((2 ^ 3 ^ dm - 1) ^^^ knownMask dm R)) == 0 := by
  decide +kernel

theorem hnz : (nonZero dm R' &&&
    ((2 ^ 3 ^ dm - 1) ^^^ buildMask (resPieces E (pieceCount dm)))) == 0 := by
  rw [hRP]; decide +kernel

theorem hctr : contractCheckHLift cf dm R (buildMask (resPieces E (pieceCount dm))) = true := by
  rw [hRP]; decide +kernel

end ZHyb
end Bulk
end FourColor
