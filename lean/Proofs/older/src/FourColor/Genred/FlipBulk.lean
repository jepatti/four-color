import FourColor.Genred.FlipCross
import FourColor.Bulk.Reducible

set_option autoImplicit false

/-!
# The chord certificate through the port's bulk masks

`chord_coclosure_of_tree` asks for a tree disjointness check whose plain kernel evaluation
needs more than 9 GB for G1.  Here the same conclusion comes from the port's bulk
certificate of the configuration `cf` (rank planes `R`, witness planes `H`, choice planes
`C`, checked by `known_coclosure`) and ONE mask inclusion: every bulk trace of the flipped
configuration's contract program is a certified (known) trace of `cf`.  This is
`cfReducible_of_bulkChecks` with the contract taken from `cff` instead of `cf`.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap Bulk
open private rotate_one_eq_completeTrace kempeCoclosure_of_rotate from FourColor.CfReducible

/-- The cross check: `cff`'s contract is valid and its bulk traces are all known for `R`. -/
def chordCheck (cff : Config) (m : ℕ) (R : List ℕ) : Bool :=
  match cfctr cff.prog (List.replicate (cprsize cff.prog) false) (cfcontractMask cff) with
  | some cpc => validCtrm (cfcontractMask cff) cff.prog &&
      ((bulkFinal cpc &&& ((2 ^ 3 ^ m - 1) ^^^ knownMask m R)) == 0)
  | none => false

/-- **The chord certificate from the bulk certificate of `cf`.** -/
theorem chord_coclosure_bulk {cf cff : Config} {d : (cfmap cf).Dart}
    (r : FlipRel (cfmap cf) (cfmap cff) d)
    (hflip : (cfmap cf).map.FlipOK d) (hp : (cfmap cf).map.Plain)
    (hd : d ∉ (cfmap cf).map.insertE ((cfcontract cff).map r.iso.e))
    (hsize : cprsize cff.prog = cprsize cf.prog)
    (m : ℕ) (hcf : cprsize cf.prog = m + 1)
    (R H C : List ℕ) (hlenH : R.length = H.length) (hClen : m < 2 ^ C.length)
    (hH : H = minPerm m R) (hgood : goodCheck m R cf.prog = true)
    (hchoice : choiceCheck m R C = true) (hpairs : allPairs m R H C = true)
    (hchk : chordCheck cff m R = true)
    {et : List Color}
    (h : (cfmap cf).map.CcRingTraceNe (d :: (cfcontract cff).map r.iso.e) (cfmap cf).cpring
          ((cfmap cf).map.node d) ((cfmap cf).map.node ((cfmap cf).map.edge d)) et ∨
        (cfmap cf).map.CcRingTraceNe ((cfcontract cff).map r.iso.e) (cfmap cf).cpring
          ((cfmap cf).map.node d) ((cfmap cf).map.node ((cfmap cf).map.edge d)) et) :
    KempeCoclosure ((cfmap cf).map.RingTrace (cfmap cf).cpring) et := by
  have hknown := known_coclosure cf m hcf R H C hlenH hClen hH hgood hchoice hpairs
  have htr : (cfmap cff).map.CcRingTrace (cfcontract cff) (cfmap cff).cpring et :=
    r.ccRingTrace_of_ne hflip hp hd h
  unfold chordCheck at hchk
  cases hcpc : cfctr cff.prog (List.replicate (cprsize cff.prog) false) (cfcontractMask cff) with
  | none => rw [hcpc] at hchk; exact absurd hchk (by simp)
  | some cpc =>
    rw [hcpc] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hvalid, hcov⟩ := hchk
    have hc := contractCtree_of_check hcpc hvalid
    obtain ⟨-, hcol⟩ := contract_ctreeP hc
    have hrr : (cfring cff).reverse = (cfmap cff).cpring := List.reverse_reverse _
    have hmem := hcol et (by rw [hrr]; exact htr)
    have hcm : (cfcontractMask cff).length = ctrmsize cff.prog := by
      rw [cfcontractMask, length_ctrmask]
    have hsz : cprsize cpc = m + 1 := by
      rw [cprsize_cfctr_replicate hcm hcpc, hsize, hcf]
    obtain ⟨j, hjlt, hbit, g, hg⟩ := contract_mem_bulk hsz hmem
    have hkn : (knownMask m R).testBit j = true := by
      have := congrArg (fun x => x.testBit j) hcov
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit,
        hbit, hjlt, decide_true, Bool.true_and, Bool.true_xor] at this
      cases h' : (knownMask m R).testBit j
      · rw [h'] at this; exact absurd this (by simp)
      · rfl
    obtain ⟨k, hk, hDet⟩ := htr
    have hlen : et.length = cprsize cf.prog := by
      rw [hDet, ← hsize, ← size_ring_cpmap, length_trace, List.length_map]; rfl
    have hpos : 0 < cprsize cf.prog := by
      rw [← size_ring_cpmap]; exact Hypermap.length_cpring_pos
    have hne : et ≠ [] := by
      intro h0
      rw [h0, List.length_nil] at hlen
      omega
    have hsum : et.sum = 0 := by rw [hDet]; exact sum_trace _
    have hcot : KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1))
        (et.rotate 1) := by
      rw [rotate_one_eq_completeTrace hne hsum, hg]
      exact kempeCoclosure_map g (hknown j hjlt hkn)
    exact kempeCoclosure_of_rotate hcot

end FourColor

#print axioms FourColor.chord_coclosure_bulk
