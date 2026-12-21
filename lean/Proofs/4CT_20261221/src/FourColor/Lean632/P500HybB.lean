import FourColor.Lean632.P500HybQ

/-!
# Configuration 1: the table, the entries and the contract

-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor
namespace Bulk
namespace P500Hyb

open FourColor.Masks

theorem hT : T = packIdx ms dm L := by decide +kernel

theorem hlast : lastAll ms dm = true := by decide +kernel

theorem hchk : ms.consistentCheck = true := by decide +kernel

theorem hrps : P500Mask.rankPairs = buildRank goodMask wl := by decide +kernel

theorem hlwchk : P500Mask.rankPairs.all (fun q => q.2 &&& ms.full == q.2) = true := by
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

theorem hfree : ∀ k, k < 30 →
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
  | k + 30, h => exact absurd h (by omega)

theorem hE_1_0 : resCheckT ms P500Mask.certMask P E_1_0 = true := by decide +kernel

theorem hE_2_0 : resCheckT ms P500Mask.certMask P E_2_0 = true := by decide +kernel

theorem hE_3_0 : resCheckT ms P500Mask.certMask P E_3_0 = true := by decide +kernel

theorem hE_4_0 : resCheckT ms P500Mask.certMask P E_4_0 = true := by decide +kernel

theorem hE_5_0 : resCheckT ms P500Mask.certMask P E_5_0 = true := by decide +kernel

theorem hE_5_1 : resCheckT ms P500Mask.certMask P E_5_1 = true := by decide +kernel

theorem hE_6_0 : resCheckT ms P500Mask.certMask P E_6_0 = true := by decide +kernel

theorem hE_6_1 : resCheckT ms P500Mask.certMask P E_6_1 = true := by decide +kernel

theorem hE_7_0 : resCheckT ms P500Mask.certMask P E_7_0 = true := by decide +kernel

theorem hE_7_1 : resCheckT ms P500Mask.certMask P E_7_1 = true := by decide +kernel

theorem hE_8_0 : resCheckT ms P500Mask.certMask P E_8_0 = true := by decide +kernel

theorem hE_9_0 : resCheckT ms P500Mask.certMask P E_9_0 = true := by decide +kernel

theorem hE_10_0 : resCheckT ms P500Mask.certMask P E_10_0 = true := by decide +kernel

theorem hE_11_0 : resCheckT ms P500Mask.certMask P E_11_0 = true := by decide +kernel

theorem hE_12_0 : resCheckT ms P500Mask.certMask P E_12_0 = true := by decide +kernel

theorem hE_13_0 : resCheckT ms P500Mask.certMask P E_13_0 = true := by decide +kernel

theorem hE_14_0 : resCheckT ms P500Mask.certMask P E_14_0 = true := by decide +kernel

theorem hE_15_0 : resCheckT ms P500Mask.certMask P E_15_0 = true := by decide +kernel

theorem hE_16_0 : resCheckT ms P500Mask.certMask P E_16_0 = true := by decide +kernel

theorem hE_17_0 : resCheckT ms P500Mask.certMask P E_17_0 = true := by decide +kernel

theorem hE_18_0 : resCheckT ms P500Mask.certMask P E_18_0 = true := by decide +kernel

theorem hE_19_0 : resCheckT ms P500Mask.certMask P E_19_0 = true := by decide +kernel

theorem hE_20_0 : resCheckT ms P500Mask.certMask P E_20_0 = true := by decide +kernel

theorem hE_21_0 : resCheckT ms P500Mask.certMask P E_21_0 = true := by decide +kernel

theorem hE_22_0 : resCheckT ms P500Mask.certMask P E_22_0 = true := by decide +kernel

theorem hE_23_0 : resCheckT ms P500Mask.certMask P E_23_0 = true := by decide +kernel

theorem hE_24_0 : resCheckT ms P500Mask.certMask P E_24_0 = true := by decide +kernel

theorem hE_25_0 : resCheckT ms P500Mask.certMask P E_25_0 = true := by decide +kernel

theorem hE_26_0 : resCheckT ms P500Mask.certMask P E_26_0 = true := by decide +kernel

theorem hE_27_0 : resCheckT ms P500Mask.certMask P E_27_0 = true := by decide +kernel

theorem hE_28_0 : resCheckT ms P500Mask.certMask P E_28_0 = true := by decide +kernel

theorem hE_29_0 : resCheckT ms P500Mask.certMask P E_29_0 = true := by decide +kernel

theorem hE_30_0 : resCheckT ms P500Mask.certMask P E_30_0 = true := by decide +kernel

theorem hE_31_0 : resCheckT ms P500Mask.certMask P E_31_0 = true := by decide +kernel

theorem hE_32_0 : resCheckT ms P500Mask.certMask P E_32_0 = true := by decide +kernel

theorem hE_33_0 : resCheckT ms P500Mask.certMask P E_33_0 = true := by decide +kernel

theorem hE_34_0 : resCheckT ms P500Mask.certMask P E_34_0 = true := by decide +kernel

theorem hE_35_0 : resCheckT ms P500Mask.certMask P E_35_0 = true := by decide +kernel

theorem hE_36_0 : resCheckT ms P500Mask.certMask P E_36_0 = true := by decide +kernel

theorem hE_37_0 : resCheckT ms P500Mask.certMask P E_37_0 = true := by decide +kernel

theorem hE_38_0 : resCheckT ms P500Mask.certMask P E_38_0 = true := by decide +kernel

theorem hE_39_0 : resCheckT ms P500Mask.certMask P E_39_0 = true := by decide +kernel

theorem hE_40_0 : resCheckT ms P500Mask.certMask P E_40_0 = true := by decide +kernel

theorem hE_41_0 : resCheckT ms P500Mask.certMask P E_41_0 = true := by decide +kernel

theorem hE_42_0 : resCheckT ms P500Mask.certMask P E_42_0 = true := by decide +kernel

theorem hE_43_0 : resCheckT ms P500Mask.certMask P E_43_0 = true := by decide +kernel

theorem hE_44_0 : resCheckT ms P500Mask.certMask P E_44_0 = true := by decide +kernel

theorem hE_45_0 : resCheckT ms P500Mask.certMask P E_45_0 = true := by decide +kernel

theorem hE_46_0 : resCheckT ms P500Mask.certMask P E_46_0 = true := by decide +kernel

theorem hE_47_0 : resCheckT ms P500Mask.certMask P E_47_0 = true := by decide +kernel

theorem hE_48_0 : resCheckT ms P500Mask.certMask P E_48_0 = true := by decide +kernel

theorem hE_49_0 : resCheckT ms P500Mask.certMask P E_49_0 = true := by decide +kernel

theorem hE_50_0 : resCheckT ms P500Mask.certMask P E_50_0 = true := by decide +kernel

theorem hE_51_0 : resCheckT ms P500Mask.certMask P E_51_0 = true := by decide +kernel

theorem hE_52_0 : resCheckT ms P500Mask.certMask P E_52_0 = true := by decide +kernel

theorem hE_53_0 : resCheckT ms P500Mask.certMask P E_53_0 = true := by decide +kernel

theorem hE_54_0 : resCheckT ms P500Mask.certMask P E_54_0 = true := by decide +kernel

theorem hE_55_0 : resCheckT ms P500Mask.certMask P E_55_0 = true := by decide +kernel

theorem hE_56_0 : resCheckT ms P500Mask.certMask P E_56_0 = true := by decide +kernel

theorem hE_57_0 : resCheckT ms P500Mask.certMask P E_57_0 = true := by decide +kernel

theorem hE_58_0 : resCheckT ms P500Mask.certMask P E_58_0 = true := by decide +kernel

theorem hE_59_0 : resCheckT ms P500Mask.certMask P E_59_0 = true := by decide +kernel

theorem hE_60_0 : resCheckT ms P500Mask.certMask P E_60_0 = true := by decide +kernel

theorem hE_61_0 : resCheckT ms P500Mask.certMask P E_61_0 = true := by decide +kernel

theorem hE_62_0 : resCheckT ms P500Mask.certMask P E_62_0 = true := by decide +kernel

theorem hE_63_0 : resCheckT ms P500Mask.certMask P E_63_0 = true := by decide +kernel

theorem hE_64_0 : resCheckT ms P500Mask.certMask P E_64_0 = true := by decide +kernel

theorem hE_65_0 : resCheckT ms P500Mask.certMask P E_65_0 = true := by decide +kernel

theorem hE_66_0 : resCheckT ms P500Mask.certMask P E_66_0 = true := by decide +kernel

theorem hE_67_0 : resCheckT ms P500Mask.certMask P E_67_0 = true := by decide +kernel

theorem hE_68_0 : resCheckT ms P500Mask.certMask P E_68_0 = true := by decide +kernel

theorem hE_69_0 : resCheckT ms P500Mask.certMask P E_69_0 = true := by decide +kernel

theorem hE_70_0 : resCheckT ms P500Mask.certMask P E_70_0 = true := by decide +kernel

theorem hE_71_0 : resCheckT ms P500Mask.certMask P E_71_0 = true := by decide +kernel

theorem hE_72_0 : resCheckT ms P500Mask.certMask P E_72_0 = true := by decide +kernel

theorem hE_73_0 : resCheckT ms P500Mask.certMask P E_73_0 = true := by decide +kernel

theorem hE_74_0 : resCheckT ms P500Mask.certMask P E_74_0 = true := by decide +kernel

theorem hE_75_0 : resCheckT ms P500Mask.certMask P E_75_0 = true := by decide +kernel

theorem hE_76_0 : resCheckT ms P500Mask.certMask P E_76_0 = true := by decide +kernel

theorem hE_77_0 : resCheckT ms P500Mask.certMask P E_77_0 = true := by decide +kernel

theorem hE_78_0 : resCheckT ms P500Mask.certMask P E_78_0 = true := by decide +kernel

theorem hE_79_0 : resCheckT ms P500Mask.certMask P E_79_0 = true := by decide +kernel

theorem hE_80_0 : resCheckT ms P500Mask.certMask P E_80_0 = true := by decide +kernel

theorem hE_81_0 : resCheckT ms P500Mask.certMask P E_81_0 = true := by decide +kernel

theorem hE_82_0 : resCheckT ms P500Mask.certMask P E_82_0 = true := by decide +kernel

theorem hE_83_0 : resCheckT ms P500Mask.certMask P E_83_0 = true := by decide +kernel

theorem hE_84_0 : resCheckT ms P500Mask.certMask P E_84_0 = true := by decide +kernel

theorem hE_85_0 : resCheckT ms P500Mask.certMask P E_85_0 = true := by decide +kernel

theorem hE_86_0 : resCheckT ms P500Mask.certMask P E_86_0 = true := by decide +kernel

theorem hE_87_0 : resCheckT ms P500Mask.certMask P E_87_0 = true := by decide +kernel

theorem hE_88_0 : resCheckT ms P500Mask.certMask P E_88_0 = true := by decide +kernel

theorem hE_89_0 : resCheckT ms P500Mask.certMask P E_89_0 = true := by decide +kernel

theorem hE_90_0 : resCheckT ms P500Mask.certMask P E_90_0 = true := by decide +kernel

theorem hE_91_0 : resCheckT ms P500Mask.certMask P E_91_0 = true := by decide +kernel

theorem hE_92_0 : resCheckT ms P500Mask.certMask P E_92_0 = true := by decide +kernel

theorem hE_93_0 : resCheckT ms P500Mask.certMask P E_93_0 = true := by decide +kernel

theorem hE_94_0 : resCheckT ms P500Mask.certMask P E_94_0 = true := by decide +kernel

theorem hE_95_0 : resCheckT ms P500Mask.certMask P E_95_0 = true := by decide +kernel

theorem hE_96_0 : resCheckT ms P500Mask.certMask P E_96_0 = true := by decide +kernel

theorem hE_97_0 : resCheckT ms P500Mask.certMask P E_97_0 = true := by decide +kernel

theorem hE_98_0 : resCheckT ms P500Mask.certMask P E_98_0 = true := by decide +kernel

theorem hE_99_0 : resCheckT ms P500Mask.certMask P E_99_0 = true := by decide +kernel

theorem hE_100_0 : resCheckT ms P500Mask.certMask P E_100_0 = true := by decide +kernel

theorem hE_101_0 : resCheckT ms P500Mask.certMask P E_101_0 = true := by decide +kernel

theorem hE_102_0 : resCheckT ms P500Mask.certMask P E_102_0 = true := by decide +kernel

theorem hE_103_0 : resCheckT ms P500Mask.certMask P E_103_0 = true := by decide +kernel

theorem hE_104_0 : resCheckT ms P500Mask.certMask P E_104_0 = true := by decide +kernel

theorem hE_105_0 : resCheckT ms P500Mask.certMask P E_105_0 = true := by decide +kernel

theorem hE_106_0 : resCheckT ms P500Mask.certMask P E_106_0 = true := by decide +kernel

theorem hE_107_0 : resCheckT ms P500Mask.certMask P E_107_0 = true := by decide +kernel

theorem hE_108_0 : resCheckT ms P500Mask.certMask P E_108_0 = true := by decide +kernel

theorem hE_109_0 : resCheckT ms P500Mask.certMask P E_109_0 = true := by decide +kernel

theorem hE_110_0 : resCheckT ms P500Mask.certMask P E_110_0 = true := by decide +kernel

theorem hE_111_0 : resCheckT ms P500Mask.certMask P E_111_0 = true := by decide +kernel

theorem hE_112_0 : resCheckT ms P500Mask.certMask P E_112_0 = true := by decide +kernel

theorem hE_113_0 : resCheckT ms P500Mask.certMask P E_113_0 = true := by decide +kernel

theorem hE_114_0 : resCheckT ms P500Mask.certMask P E_114_0 = true := by decide +kernel

theorem hE_115_0 : resCheckT ms P500Mask.certMask P E_115_0 = true := by decide +kernel

theorem hE_116_0 : resCheckT ms P500Mask.certMask P E_116_0 = true := by decide +kernel

theorem hE_117_0 : resCheckT ms P500Mask.certMask P E_117_0 = true := by decide +kernel

theorem hE_118_0 : resCheckT ms P500Mask.certMask P E_118_0 = true := by decide +kernel

theorem hE_119_0 : resCheckT ms P500Mask.certMask P E_119_0 = true := by decide +kernel

theorem hE_120_0 : resCheckT ms P500Mask.certMask P E_120_0 = true := by decide +kernel

theorem hE_121_0 : resCheckT ms P500Mask.certMask P E_121_0 = true := by decide +kernel

theorem hE_122_0 : resCheckT ms P500Mask.certMask P E_122_0 = true := by decide +kernel

theorem hE_123_0 : resCheckT ms P500Mask.certMask P E_123_0 = true := by decide +kernel

theorem hE_124_0 : resCheckT ms P500Mask.certMask P E_124_0 = true := by decide +kernel

theorem hE_125_0 : resCheckT ms P500Mask.certMask P E_125_0 = true := by decide +kernel

theorem hE_126_0 : resCheckT ms P500Mask.certMask P E_126_0 = true := by decide +kernel

theorem hE_127_0 : resCheckT ms P500Mask.certMask P E_127_0 = true := by decide +kernel

theorem hE_128_0 : resCheckT ms P500Mask.certMask P E_128_0 = true := by decide +kernel

theorem hE_129_0 : resCheckT ms P500Mask.certMask P E_129_0 = true := by decide +kernel

theorem hE_130_0 : resCheckT ms P500Mask.certMask P E_130_0 = true := by decide +kernel

theorem hE_131_0 : resCheckT ms P500Mask.certMask P E_131_0 = true := by decide +kernel

theorem hE_132_0 : resCheckT ms P500Mask.certMask P E_132_0 = true := by decide +kernel

theorem hE_133_0 : resCheckT ms P500Mask.certMask P E_133_0 = true := by decide +kernel

theorem hE : resCheckT ms P500Mask.certMask P E = true := by
  simp only [E, EL, List.flatten_cons, List.flatten_nil, List.append_nil,
    E_0, E_1, E_2, E_3, E_4, E_5, E_6, E_7, E_8, E_9, E_10, E_11, E_12, E_13, E_14, E_15, E_16, E_17, E_18, E_19, E_20, E_21, E_22, E_23, E_24, E_25, E_26, E_27, E_28, E_29, E_30, E_31, E_32, E_33, E_34, E_35, E_36, E_37, E_38, E_39, E_40, E_41, E_42, E_43, E_44, E_45, E_46, E_47, E_48, E_49, E_50, E_51, E_52, E_53, E_54, E_55, E_56, E_57, E_58, E_59, E_60, E_61, E_62, E_63, E_64, E_65, E_66, E_67, E_68, E_69, E_70, E_71, E_72, E_73, E_74, E_75, E_76, E_77, E_78, E_79, E_80, E_81, E_82, E_83, E_84, E_85, E_86, E_87, E_88, E_89, E_90, E_91, E_92, E_93, E_94, E_95, E_96, E_97, E_98, E_99, E_100, E_101, E_102, E_103, E_104, E_105, E_106, E_107, E_108, E_109, E_110, E_111, E_112, E_113, E_114, E_115, E_116, E_117, E_118, E_119, E_120, E_121, E_122, E_123, E_124, E_125, E_126, E_127, E_128, E_129, E_130, E_131, E_132, E_133, resCheckT_append, resCheckT_nil,
    hE_1_0, hE_2_0, hE_3_0, hE_4_0, hE_5_0, hE_5_1, hE_6_0, hE_6_1, hE_7_0, hE_7_1, hE_8_0, hE_9_0, hE_10_0, hE_11_0, hE_12_0, hE_13_0, hE_14_0, hE_15_0, hE_16_0, hE_17_0, hE_18_0, hE_19_0, hE_20_0, hE_21_0, hE_22_0, hE_23_0, hE_24_0, hE_25_0, hE_26_0, hE_27_0, hE_28_0, hE_29_0, hE_30_0, hE_31_0, hE_32_0, hE_33_0, hE_34_0, hE_35_0, hE_36_0, hE_37_0, hE_38_0, hE_39_0, hE_40_0, hE_41_0, hE_42_0, hE_43_0, hE_44_0, hE_45_0, hE_46_0, hE_47_0, hE_48_0, hE_49_0, hE_50_0, hE_51_0, hE_52_0, hE_53_0, hE_54_0, hE_55_0, hE_56_0, hE_57_0, hE_58_0, hE_59_0, hE_60_0, hE_61_0, hE_62_0, hE_63_0, hE_64_0, hE_65_0, hE_66_0, hE_67_0, hE_68_0, hE_69_0, hE_70_0, hE_71_0, hE_72_0, hE_73_0, hE_74_0, hE_75_0, hE_76_0, hE_77_0, hE_78_0, hE_79_0, hE_80_0, hE_81_0, hE_82_0, hE_83_0, hE_84_0, hE_85_0, hE_86_0, hE_87_0, hE_88_0, hE_89_0, hE_90_0, hE_91_0, hE_92_0, hE_93_0, hE_94_0, hE_95_0, hE_96_0, hE_97_0, hE_98_0, hE_99_0, hE_100_0, hE_101_0, hE_102_0, hE_103_0, hE_104_0, hE_105_0, hE_106_0, hE_107_0, hE_108_0, hE_109_0, hE_110_0, hE_111_0, hE_112_0, hE_113_0, hE_114_0, hE_115_0, hE_116_0, hE_117_0, hE_118_0, hE_119_0, hE_120_0, hE_121_0, hE_122_0, hE_123_0, hE_124_0, hE_125_0, hE_126_0, hE_127_0, hE_128_0, hE_129_0, hE_130_0, hE_131_0, hE_132_0, hE_133_0, Bool.and_true]

theorem hU : P500Mask.certMask = levelUnion wl := by decide +kernel

theorem hzero : (zeroMask dm R' &&& ((2 ^ 3 ^ dm - 1) ^^^ knownMask dm R)) == 0 := by
  decide +kernel

theorem hnz : (nonZero dm R' &&&
    ((2 ^ 3 ^ dm - 1) ^^^ buildMask (resPieces E (pieceCount dm)))) == 0 := by
  rw [hRP]; decide +kernel

theorem hctr : contractCheckHLift cf dm R (buildMask (resPieces E (pieceCount dm))) = true := by
  rw [hRP]; decide +kernel

end P500Hyb
end Bulk
end FourColor
