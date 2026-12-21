import FourColor.Lean632.P500HybD

/-!
# Configuration 1: the bulk pair checks

-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor
namespace Bulk
namespace P500Hyb

open FourColor.Masks

theorem hgood : goodCheck dm R cf.prog = true := by decide +kernel

theorem hchoice : choiceCheck dm R C = true := by decide +kernel

/-- Pair checks (0, 1) to (1, 4). -/
theorem pairs_0 : [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (2, 4) to (0, 6). -/
theorem pairs_1 : [(2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (0, 6)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (1, 6) to (2, 7). -/
theorem pairs_2 : [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (3, 7) to (3, 8). -/
theorem pairs_3 : [(3, 7), (4, 7), (5, 7), (6, 7), (0, 8), (1, 8), (2, 8), (3, 8)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (4, 8) to (3, 9). -/
theorem pairs_4 : [(4, 8), (5, 8), (6, 8), (7, 8), (0, 9), (1, 9), (2, 9), (3, 9)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (4, 9) to (2, 10). -/
theorem pairs_5 : [(4, 9), (5, 9), (6, 9), (7, 9), (8, 9), (0, 10), (1, 10), (2, 10)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (3, 10) to (0, 11). -/
theorem pairs_6 : [(3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10), (0, 11)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (1, 11) to (8, 11). -/
theorem pairs_7 : [(1, 11), (2, 11), (3, 11), (4, 11), (5, 11), (6, 11), (7, 11), (8, 11)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (9, 11) to (5, 12). -/
theorem pairs_8 : [(9, 11), (10, 11), (0, 12), (1, 12), (2, 12), (3, 12), (4, 12), (5, 12)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (6, 12) to (1, 13). -/
theorem pairs_9 : [(6, 12), (7, 12), (8, 12), (9, 12), (10, 12), (11, 12), (0, 13), (1, 13)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (2, 13) to (9, 13). -/
theorem pairs_10 : [(2, 13), (3, 13), (4, 13), (5, 13), (6, 13), (7, 13), (8, 13), (9, 13)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (10, 13) to (12, 13). -/
theorem pairs_11 : [(10, 13), (11, 13), (12, 13)].all
    (fun pq => pairOk dm pq.1 pq.2 R H (pairChoice dm R C pq.1 pq.2)) = true := by
  decide +kernel

/-- All 91 pair checks, assembled without recomputation. -/
theorem hpairs : allPairs dm R H C = true := by
  rw [allPairs, show pairList dm = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4)] ++ [(2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (0, 6)] ++ [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7)] ++ [(3, 7), (4, 7), (5, 7), (6, 7), (0, 8), (1, 8), (2, 8), (3, 8)] ++ [(4, 8), (5, 8), (6, 8), (7, 8), (0, 9), (1, 9), (2, 9), (3, 9)] ++ [(4, 9), (5, 9), (6, 9), (7, 9), (8, 9), (0, 10), (1, 10), (2, 10)] ++ [(3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10), (0, 11)] ++ [(1, 11), (2, 11), (3, 11), (4, 11), (5, 11), (6, 11), (7, 11), (8, 11)] ++ [(9, 11), (10, 11), (0, 12), (1, 12), (2, 12), (3, 12), (4, 12), (5, 12)] ++ [(6, 12), (7, 12), (8, 12), (9, 12), (10, 12), (11, 12), (0, 13), (1, 13)] ++ [(2, 13), (3, 13), (4, 13), (5, 13), (6, 13), (7, 13), (8, 13), (9, 13)] ++ [(10, 13), (11, 13), (12, 13)] from by decide]
  simp only [List.all_append, Bool.and_true, Bool.true_and,
    pairs_0, pairs_1, pairs_2, pairs_3, pairs_4, pairs_5, pairs_6, pairs_7, pairs_8, pairs_9, pairs_10, pairs_11]

end P500Hyb
end Bulk
end FourColor
