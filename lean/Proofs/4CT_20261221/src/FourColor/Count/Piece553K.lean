import FourColor.Count.Piece553V0
import FourColor.Count.Piece553V1
import FourColor.Count.Piece553V2
import FourColor.Count.Piece553V3
import FourColor.Count.Piece553V4
import FourColor.Count.Piece553V5
import FourColor.Count.Piece553V6
import FourColor.Count.Piece553V7
import FourColor.Count.Piece553V8
import FourColor.Count.Piece553V9
import FourColor.Count.Piece553V10
import FourColor.Count.Piece553V11
import FourColor.Count.Piece553V12
import FourColor.Count.Piece553V13
import FourColor.Count.Piece553KC

namespace FourColor
namespace Count
namespace Piece553

theorem hcov : (allT bm).all (covPred bm ktP bKM) = true := by
  refine allT_of_prefixes 4 (by decide) _ (all_of_flatten _ tblocks _ (by decide +kernel) ?_)
  intro b hb
  simp only [tblocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact cov14
  · exact cov15
  · exact cov16
  · exact cov17
  · exact cov18
  · exact cov19
  · exact cov20
  · exact cov21
  · exact cov22
  · exact cov23
  · exact cov24
  · exact cov25
  · exact cov26
  · exact cov27
  · exact cov28
  · exact cov29
  · exact cov30
  · exact cov31
  · exact cov32
  · exact cov33
  · exact cov34
  · exact cov35
  · exact cov36
  · exact cov37
  · exact cov38
  · exact cov39
  · exact cov40

theorem hco : ∀ e : List Color, e.length = cprsize cfP.prog - 1 → Ctree.mem ktP (evenize e) = false →
    KempeCoclosure ((cfmap cfP).map.RingTrace ((cfmap cfP).cpring.rotate 1)) (completeTrace e) :=
  coclosure_of_bulk bhcf bR bH bC (by rw [bhH, Bulk.length_minPerm]) (by decide) bhH bhgood bhchoice bhpairs
    bhkm hcov

end Piece553
end Count
end FourColor
