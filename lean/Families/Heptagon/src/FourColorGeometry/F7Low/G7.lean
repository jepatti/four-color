import FourColor.Bulk.Reducible
import FourColor.Bulk.Lit
import FourColor.Embed
import FourColorGeometry.F7Low.Nested
import GenBulkCmd

/-!
# `f7G 7` (F7 at hub degree 7, nested program): C-reducible and not embeddable (bulk certificate, contract `[0]`)

Ring size 10: 19683 traces, argued in bulk. The certificate planes are computed by the bulk
generator while this file is elaborated (`bulk_planes`, untrusted); every theorem below is one kernel computation.
-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor
namespace F7Low.G7
open Bulk


/-- The hub-7 member of the nested program `f7G`, with a one-edge contract. -/
def cf : Config := ⟨false, [0], F7Low.f7G 7⟩

-- `m`, the rank planes `R` and the choice planes `C`, computed while this file is built (GenBulk).
bulk_planes cf

/-- Witness planes: the least rank among the six color permutations of each trace. -/
def H : List ℕ := minPerm m R

theorem hcf : cprsize cf.prog = m + 1 := by decide +kernel

theorem hH : H = minPerm m R := rfl

theorem hgood : goodCheck m R cf.prog = true := by decide +kernel

theorem hchoice : choiceCheck m R C = true := by decide +kernel

theorem hctr : contractCheck cf m R = true := by decide +kernel

/-- Pair checks (0, 1) to (1, 4). -/
theorem pairs_0 : [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4)].all
    (fun pq => pairOk m pq.1 pq.2 R H (pairChoice m R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (2, 4) to (0, 6). -/
theorem pairs_1 : [(2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (0, 6)].all
    (fun pq => pairOk m pq.1 pq.2 R H (pairChoice m R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (1, 6) to (2, 7). -/
theorem pairs_2 : [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7)].all
    (fun pq => pairOk m pq.1 pq.2 R H (pairChoice m R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (3, 7) to (3, 8). -/
theorem pairs_3 : [(3, 7), (4, 7), (5, 7), (6, 7), (0, 8), (1, 8), (2, 8), (3, 8)].all
    (fun pq => pairOk m pq.1 pq.2 R H (pairChoice m R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (4, 8) to (3, 9). -/
theorem pairs_4 : [(4, 8), (5, 8), (6, 8), (7, 8), (0, 9), (1, 9), (2, 9), (3, 9)].all
    (fun pq => pairOk m pq.1 pq.2 R H (pairChoice m R C pq.1 pq.2)) = true := by
  decide +kernel

/-- Pair checks (4, 9) to (8, 9). -/
theorem pairs_5 : [(4, 9), (5, 9), (6, 9), (7, 9), (8, 9)].all
    (fun pq => pairOk m pq.1 pq.2 R H (pairChoice m R C pq.1 pq.2)) = true := by
  decide +kernel

/-- All 45 pair checks, assembled without recomputation. -/
theorem hpairs : allPairs m R H C = true := by
  rw [allPairs, show pairList m = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4)] ++ [(2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (0, 6)] ++ [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7)] ++ [(3, 7), (4, 7), (5, 7), (6, 7), (0, 8), (1, 8), (2, 8), (3, 8)] ++ [(4, 8), (5, 8), (6, 8), (7, 8), (0, 9), (1, 9), (2, 9), (3, 9)] ++ [(4, 9), (5, 9), (6, 9), (7, 9), (8, 9)] from by decide]
  simp only [List.all_append, Bool.and_true, Bool.true_and,
    pairs_0, pairs_1, pairs_2, pairs_3, pairs_4, pairs_5]

/-- **C-reducible** (bulk checks). -/
theorem cred : CfReducible cf :=
  cfReducible_of_bulkChecks cf m hcf R H C (by rw [hH, length_minPerm]) (by decide) hH hgood hchoice hpairs hctr

open Hypermap

theorem cp : ConfigProg cf.prog := F7Low.configProg_of_bool (by decide +kernel) (by decide +kernel)
theorem ar : ∀ a ∈ ringAr cf.prog, 3 ≤ a ∧ a ≤ 6 := by decide +kernel
theorem r2 : cpradius2 cf.prog (cpksize cf.prog) = true := by decide +kernel

/-- **`f7G 7` does not embed in a minimal counter-example.** -/
theorem not_embed {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) : False :=
  F7Low.not_embed_cfg cf cp ar r2 cred hmin hpre

end F7Low.G7
end FourColor

