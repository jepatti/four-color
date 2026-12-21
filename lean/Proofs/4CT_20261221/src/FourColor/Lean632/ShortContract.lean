import FourColor.Contract

/-!
# Contracts whose contract rings are short

The port's `MinimalCounterExample.contract_coloring` needs a `ValidContract`,
which caps a contract at four darts (`size_le`).  The only use of that cap is to
rule out contract rings: `contract3_valid` and `triad_valid`.  Here the cap is
replaced by its consequence: if every contract ring of `cc` has at most four
darts, then `cc` has no contract ring at all (Birkhoff), so the contracted map
is four-colorable by minimality and the coloring lifts back.
-/

namespace FourColor
namespace Hypermap

open private ccColorable_aux from FourColor.Contract

variable {D : Type*} {G : Hypermap D} [Finite D]

/-- **A node-simple contract has no contract ring of at most four darts** in a
minimal counter-example.  Generalises `contract3_valid`, whose hypothesis
`cc.length ≤ 3` only served to bound the ring by four. -/
theorem no_short_contractRing (hmin : G.MinimalCounterExample) (hB : G.BirkhoffRings)
    {cc : List D} (hsp : G.Sparse (G.insertE cc)) {p : List D}
    (hcr : G.ContractRing cc p) (hle : p.length ≤ 4) : False := by
  have hplan := hmin.planar
  have hplain := hmin.plain
  have hbridge := hmin.bridgeless
  have hcubic := hmin.cubic
  have hconn := hmin.connected
  have h5 : ¬ (p.length = 5) := by omega
  have hif : (if p.length = 5 then (1 : ℕ) else 0) = 0 := by simp [h5]
  refine hB p (by omega) hcr.scycle ?_
  rw [hif]
  exact sparse_contract_ring hplan hplain hbridge hcubic hconn hsp hcr

/-- **Every nonempty node-simple contract whose contract rings are all short
has a contract coloring.**  Same proof as `contract_coloring`, with the
four-dart cap replaced by `hshort`. -/
theorem MinimalCounterExample.contract_coloring_short (hmin : G.MinimalCounterExample)
    (hB : G.BirkhoffRings) {cc : List D} (hsp : G.Sparse (G.insertE cc))
    (hne1 : 1 ≤ cc.length) (hshort : ∀ q, G.ContractRing cc q → q.length ≤ 4) :
    G.CcColorable cc := by
  classical
  have hno : ∀ q, ¬ G.ContractRing cc q := fun q hq =>
    no_short_contractRing hmin hB hsp hq (hshort q hq)
  have hne : cc.length ≠ 0 := by omega
  have hif : (if cc.length = 0 then (0 : ℕ) else 1) = 1 := by simp [hne]
  refine ccColorable_aux (nG := Nat.card D) ?_ cc.length G cc hmin.base le_rfl ?_ hno
  · intro E _ H hgeo hlt
    exact hmin.minimal H hgeo hlt
  · rw [hif]
    omega

end Hypermap
end FourColor
