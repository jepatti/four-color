import FourColor.Genred.FlipHybrid

set_option autoImplicit false

/-!
# A contract certificate of one configuration landing in another's co-closure

`ctr_coclosure_known`: every contract ring trace of `cff` (contract `cfcontract cff`) lies in the
Kempe co-closure of the ring traces of `cf`, from a known-mask certificate of `cf` and the
check `chordCheckK cff m K`.  The proof is the tail of `chord_coclosure_known` (no flip step).
Used for the separating-plus-merging flip configurations G3, G4 (hypothesis `hchk` of
`SepMerge.not_embed_sepMerge`).
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap Bulk Color
open private rotate_one_eq_completeTrace kempeCoclosure_of_rotate from FourColor.CfReducible

theorem ctr_coclosure_known {cf cff : Config}
    (hsize : cprsize cff.prog = cprsize cf.prog)
    (m : ℕ) (hcf : cprsize cf.prog = m + 1) (K : ℕ)
    (hknown : ∀ j, j < 3 ^ m → K.testBit j = true →
      KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1)) (traceOf m j))
    (hchk : chordCheckK cff m K = true)
    {et : List Color}
    (htr : (cfmap cff).map.CcRingTrace (cfcontract cff) (cfmap cff).cpring et) :
    KempeCoclosure ((cfmap cf).map.RingTrace (cfmap cf).cpring) et := by
  unfold chordCheckK at hchk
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
    have hkn : K.testBit j = true := by
      have := congrArg (fun x => x.testBit j) hcov
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit,
        hbit, hjlt, decide_true, Bool.true_and, Bool.true_xor] at this
      cases h' : K.testBit j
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
