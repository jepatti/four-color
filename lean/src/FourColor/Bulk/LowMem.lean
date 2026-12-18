import FourColor.Bulk.HybridT

/-!
# Helpers for low-memory certificate modules

The kernel keeps every intermediate result of one `decide +kernel` until the
declaration is checked, so a check's peak memory grows with the work it does.
These lemmas let a generated module split one large computation into many
small declarations and put the pieces back together without recomputing them.
-/

namespace FourColor
namespace Bulk

/-- Two lists of the same length `n` that agree at every index below `n` are equal. -/
theorem list_eq_of_getD {α : Type} (d : α) (L M : List α) (n : ℕ)
    (hL : L.length = n) (hM : M.length = n)
    (h : ∀ c, c < n → L.getD c d = M.getD c d) : L = M := by
  apply List.ext_getElem (hL.trans hM.symm)
  intro c h1 h2
  have := h c (hL ▸ h1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2] at this
  simpa using this

theorem length_resPieces (E : List (ℕ × ℕ)) (k : ℕ) : (resPieces E k).length = k := by
  unfold resPieces; rw [List.length_map, List.length_range]

end Bulk
end FourColor
