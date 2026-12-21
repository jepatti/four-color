-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Bulk.Reducible
import FourColor.Lean632.EmbedLift

/-!
# The bulk certificate check without the four-edge cap

The port's `Bulk.contractCheck` asks `validCtrm`, which rejects contracts of
more than four edges.  `contractCheckLift` drops that conjunct and keeps the
certificate cover check.  Everything else `validCtrm` provided — the contract is
off the ring and node-simple — comes from `cfctr` succeeding, exactly as in the
port's `contract_ctreeP`; nonemptiness and `NoLongLift` are separate checks.
The proofs below are the port's `contract_ctreeP` (CfContract.lean),
`cfReducible_of_coclosure` (CertBase.lean) and `cfReducible_of_bulkChecks`
(Bulk/Reducible.lean) with the `validCtrm` parts removed.
-/

namespace FourColor

open private coloring_map_edgePerm listMask_eq_self from FourColor.CfContract
open private rotate_one_eq_completeTrace kempeCoclosure_of_rotate from FourColor.CertBase

/-- The contract half of the C-reducibility statement, for a configuration. -/
def CfCoclosure (cf : Config) : Prop :=
  ∀ et : List Color, (cfmap cf).map.CcRingTrace (cfcontract cf) (cfring cf).reverse et →
    KempeCoclosure ((cfmap cf).map.RingTrace (cfring cf).reverse) et

/-- What `cfctr` succeeding says about the contract: it is off the ring,
node-simple, and its contract colorings are in the coloring tree of the
contracted program.  (`contract_ctreeP` without `validCtrm`.) -/
theorem contract_ctreeP_lift {cf : Config} {cpc : CProg}
    (hcfg : ConfigProg cf.prog)
    (hcpc : cfctr cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf)
      = some cpc) :
    (∀ x ∈ (cfmap cf).map.insertE (cfcontract cf), x ∉ cfring cf)
      ∧ (cfmap cf).map.Sparse ((cfmap cf).map.insertE (cfcontract cf))
      ∧ ∀ et : List Color,
          (cfmap cf).map.CcRingTrace (cfcontract cf) (cfring cf).reverse et →
          Ctree.mem (cpcolor cpc) (evenize et.tail) = true := by
  have hmr0 : (List.replicate (cprsize cf.prog) false).length = cprsize cf.prog := by simp
  have hcm : (cfcontractMask cf).length = ctrmsize cf.prog := by
    rw [cfcontractMask, length_ctrmask]
  have hnilmask : listMask (List.replicate (cprsize cf.prog) false) (cpmap cf.prog).cpring
      = [] := listMask_eq_nil _ _ fun b hb => List.eq_of_mem_replicate hb
  have hctr : ctrList cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf)
      = (cfmap cf).map.insertE (cfcontract cf) := by
    rw [ctrList, hnilmask, List.map_nil, List.nil_append]
    rfl
  have hsp := sparse_cfctr hmr0 hcm hcpc
  rw [hctr] at hsp
  have hsparse : (cfmap cf).map.Sparse ((cfmap cf).map.insertE (cfcontract cf)) :=
    (Hypermap.sparse_cons.mp hsp).2
  have hrev : (cfring cf).reverse = (cpmap cf.prog).cpring := by
    rw [cfring, List.reverse_reverse]
    rfl
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx, hsparse, ?_⟩
  intro et het
  obtain ⟨k, hk, hetdef⟩ := het
  rw [hrev] at hetdef
  have hk' : (cpmap cf.prog).map.CcColoring
      (listMask (List.replicate (cprsize cf.prog) false) (cpmap cf.prog).cpring
        ++ listMask (cfcontractMask cf) (ctrenum cf.prog)) k := by
    rw [hnilmask, List.nil_append]
    exact hk
  obtain ⟨k', hk'col, hk'ring⟩ := cfctr_correct hmr0 hcm hcpc k hk'
  have hmasktrue : listMask ((List.replicate (cprsize cf.prog) false).map not)
      (cpmap cf.prog).cpring = (cpmap cf.prog).cpring := by
    refine listMask_eq_self _ _ ?_ ?_
    · rw [List.length_map, List.length_replicate, size_ring_cpmap]
    · intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      rw [List.eq_of_mem_replicate hc]
      rfl
  rw [hmasktrue] at hk'ring
  have hetne : et ≠ [] := by
    have h1 : et.length = (cpmap cf.prog).cpring.length := by
      rw [hetdef, length_trace]
      exact List.length_map ..
    intro hc
    rw [hc, List.length_nil] at h1
    exact absurd h1.symm (Nat.ne_of_gt Hypermap.length_cpring_pos)
  obtain ⟨e₀, et', hete⟩ := List.exists_cons_of_ne_nil hetne
  have he₀ : e₀ = et'.sum := by
    have h1 : et.sum = 0 := by rw [hetdef]; exact sum_trace _
    rw [hete, List.sum_cons] at h1
    exact Color.add_eq_zero_iff.mp h1
  refine (ctree_mem_cpcolor cpc (evenize et.tail)).mpr ⟨evenTrace_evenize _, ?_⟩
  refine ⟨fun w => (evenPerm et.tail) (k' w), coloring_map_edgePerm _ hk'col, ?_⟩
  have hmapcomp : (cpmap cpc).cpring.map (fun w => (evenPerm et.tail) (k' w))
      = ((cpmap cpc).cpring.map k').map (evenPerm et.tail) := by
    rw [List.map_map]
    rfl
  have htr : trace ((cpmap cpc).cpring.map (fun w => (evenPerm et.tail) (k' w)))
      = et.map (evenPerm et.tail) := by
    rw [hmapcomp, trace_map, hk'ring]
    exact congrArg (fun l => l.map (evenPerm et.tail)) hetdef.symm
  rw [htr, hete]
  simp only [List.tail_cons, evenize, List.map_cons]
  rw [map_sum, ← he₀]

/-- The coclosure half from a tree of contract colorings whose traces all
complete into the co-closure.  (`cfReducible_of_coclosure` without `validCtrm`.) -/
theorem cfCoclosure_of_tree {cf : Config} {cpc : CProg}
    (hcfg : ConfigProg cf.prog)
    (hcpc : cfctr cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf)
      = some cpc)
    (hco : ∀ es : List Color, Ctree.mem (cpcolor cpc) (evenize es) = true →
      KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1))
        (completeTrace es)) :
    CfCoclosure cf := by
  obtain ⟨-, -, hcol⟩ := contract_ctreeP_lift hcfg hcpc
  intro et htr
  have hsize : (cfmap cf).cpring.length = cprsize cf.prog := size_ring_cpmap cf.prog
  have hrr : (cfring cf).reverse = (cfmap cf).cpring := List.reverse_reverse _
  have hmem := hcol et htr
  obtain ⟨k, hk, hDet⟩ := htr
  rw [hrr] at hDet
  have hlen : et.length = cprsize cf.prog := by
    rw [hDet]; simpa using hsize
  have hpos : 0 < cprsize cf.prog := by rw [← hsize]; exact Hypermap.length_cpring_pos
  have hne : et ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hlen
    omega
  have hsum : et.sum = 0 := by rw [hDet]; exact sum_trace _
  have hcot : KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1))
      (et.rotate 1) := by
    rw [rotate_one_eq_completeTrace hne hsum]
    exact hco et.tail hmem
  rw [hrr]
  exact kempeCoclosure_of_rotate hcot

namespace Bulk

/-- `contractCheck` without the `validCtrm` conjunct. -/
def contractCheckLift (cf : Config) (m : ℕ) (R : List ℕ) : Bool :=
  match cfctr cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) with
  | some cpc => (bulkFinal cpc &&& ((2 ^ 3 ^ m - 1) ^^^ knownMask m R)) == 0
  | none => false

/-- **The coclosure half from the bulk checks**, for contracts of any size.
(`cfReducible_of_bulkChecks` without `validCtrm`.) -/
theorem cfCoclosure_of_bulkChecks (cf : Config) (hcfg : ConfigProg cf.prog) (m : ℕ)
    (hcf : cprsize cf.prog = m + 1)
    (R H C : List ℕ) (hlenH : R.length = H.length) (hClen : m < 2 ^ C.length)
    (hH : H = minPerm m R) (hgood : goodCheck m R cf.prog = true)
    (hchoice : choiceCheck m R C = true) (hpairs : allPairs m R H C = true)
    (hctr : contractCheckLift cf m R = true) : CfCoclosure cf := by
  have hknown := known_coclosure cf m hcf R H C hlenH hClen hH hgood hchoice hpairs
  unfold contractCheckLift at hctr
  cases hcpc : cfctr cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) with
  | none => rw [hcpc] at hctr; exact absurd hctr (by simp)
  | some cpc =>
    rw [hcpc] at hctr
    have hcov : (bulkFinal cpc &&& ((2 ^ 3 ^ m - 1) ^^^ knownMask m R)) = 0 := by
      simpa using hctr
    have hcm : (cfcontractMask cf).length = ctrmsize cf.prog := by
      rw [cfcontractMask, length_ctrmask]
    have hsize : cprsize cpc = cprsize cf.prog := cprsize_cfctr_replicate hcm hcpc
    have hsize' : cprsize cpc = m + 1 := by rw [hsize, hcf]
    refine cfCoclosure_of_tree hcfg hcpc ?_
    intro es hes
    obtain ⟨j, hjlt, hbit, g, hg⟩ := contract_mem_bulk hsize' hes
    have hkn : (knownMask m R).testBit j = true := by
      have := congrArg (fun x => x.testBit j) hcov
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit,
        hbit, hjlt, decide_true, Bool.true_and, Bool.true_xor] at this
      cases h : (knownMask m R).testBit j
      · rw [h] at this; exact absurd this (by simp)
      · rfl
    rw [hg]
    exact kempeCoclosure_map g (hknown j hjlt hkn)

end Bulk
end FourColor
