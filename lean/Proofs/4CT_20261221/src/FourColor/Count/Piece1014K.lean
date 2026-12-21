import FourColor.Count.Piece1014V0
import FourColor.Count.Piece1014V1
import FourColor.Count.Piece1014V2
import FourColor.Count.Piece1014V3
import FourColor.Count.Piece1014V4
import FourColor.Count.Piece1014KC

namespace FourColor
namespace Count
namespace Piece1014

theorem hcov : (allT bm).all (covPred bm ktP bKM) = true := by
  refine allT_of_prefixes 4 (by decide) _ (all_of_flatten _ tblocks _ (by decide +kernel) ?_)
  intro b hb
  simp only [tblocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cov0
  · exact cov1
  · exact cov2
  · exact cov3
  · exact cov4
  · exact cov5
  · exact cov6
  · exact cov7
  · exact cov8
  · exact cov9
  · exact cov10
  · exact cov11
  · exact cov12
  · exact cov13

theorem hco : ∀ e : List Color, e.length = cprsize cfP.prog - 1 → Ctree.mem ktP (evenize e) = false →
    KempeCoclosure ((cfmap cfP).map.RingTrace ((cfmap cfP).cpring.rotate 1)) (completeTrace e) :=
  coclosure_of_bulk bhcf bR bH bC (by rw [bhH, Bulk.length_minPerm]) (by decide) bhH bhgood bhchoice bhpairs
    bhkm hcov

end Piece1014
end Count
end FourColor
