-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Bulk.Reducible
import FourColor.CfContract

/-! # Bulk certificates for contracts of any size

The port's `cfReducible_of_bulkChecks` asks for `validCtrm` (contracts of 1 to 4 edges), because it concludes
`CfReducible`.  Large sparse contracts (the F7 JE reducer) are handled by their own legality route
(`not_embed_f7J_of_coclosure`), which needs only the ring-coloring (coclosure) condition.  This file derives that
condition from the same bulk checks without `validCtrm`.  The membership lemma is the second half of the port's
`contract_ctreeP`, which never used validity. -/

namespace FourColor
namespace H6B
open FourColor.Bulk

open Color

theorem br_listMask_true {α : Type*} (m : List Bool) (x : α) (l : List α) :
    listMask (true :: m) (x :: l) = x :: listMask m l := rfl

theorem br_rotate_one_cons {α : Type*} (a : α) (l : List α) :
    (a :: l).rotate 1 = l ++ [a] := by
  rw [List.rotate_cons_succ, List.rotate_zero]

theorem br_coloring_map_edgePerm {D : Type*} [Finite D] {G : Hypermap D}
    {k : D → Color} (g : EdgePerm) (h : G.Coloring k) : G.Coloring (fun x => g (k x)) :=
  ⟨fun x hc => h.edge x (g.apply_injective hc), fun x => by rw [h.face]⟩

/-- Selecting with an all-`true` mask keeps the whole list. -/
theorem br_listMask_eq_self {α : Type*} : ∀ (m : List Bool) (l : List α),
    m.length = l.length → (∀ b ∈ m, b = true) → listMask m l = l := by
  intro m
  induction m with
  | nil =>
    intro l hlen _
    cases l with
    | nil => rfl
    | cons x l => simp at hlen
  | cons b m ih =>
    intro l hlen hall
    cases l with
    | nil => simp at hlen
    | cons x l =>
      obtain rfl : b = true := hall b List.mem_cons_self
      rw [br_listMask_true, ih l (by simpa using hlen) (fun c hc => hall c (List.Mem.tail _ hc))]

/-- A nonempty trace that sums to zero is the rotation of the completion of its
tail. -/
theorem br_rotate_one_eq_completeTrace {et : List Color} (hne : et ≠ [])
    (hsum : et.sum = 0) : et.rotate 1 = completeTrace et.tail := by
  cases et with
  | nil => exact absurd rfl hne
  | cons e t =>
    rw [List.sum_cons] at hsum
    rw [br_rotate_one_cons, List.tail_cons, completeTrace, Color.add_eq_zero_iff.mp hsum]

/-- Rotating a predicate on traces by one step, backwards. -/
def br_rotatedBack (P : List Color → Prop) (et : List Color) : Prop :=
  ∃ es, es.rotate 1 = et ∧ P es

/-- Kempe closure is stable under rotating the predicate. -/
theorem br_kempeClosed_rotatedBack {P : List Color → Prop} (hP : KempeClosed P) :
    KempeClosed (br_rotatedBack P) := by
  rintro et1 ⟨es, rfl, hes⟩
  obtain ⟨hperm, w, hw, hw'⟩ := hP es hes
  refine ⟨fun g => ⟨es.map g, by rw [List.map_rotate], hperm g⟩, gramRot w, ?_, ?_⟩
  · rw [matchg_gramRot]; exact hw
  · intro et2 h2
    obtain ⟨es2, rfl⟩ := Hypermap.exists_rotate_one et2
    rw [matchg_gramRot] at h2
    exact ⟨es2, rfl, hw' es2 h2⟩

/-- Transporting a Kempe co-closure of ring traces along a rotation of the
ring. -/
theorem br_kempeCoclosure_of_rotate {D : Type*} {G : Hypermap D} {r : List D}
    {et : List Color}
    (h : KempeCoclosure (G.RingTrace (r.rotate 1)) (et.rotate 1)) :
    KempeCoclosure (G.RingTrace r) et := by
  intro P hP hPet
  obtain ⟨et', ⟨k, hk, hD⟩, es', hes', hPes'⟩ :=
    h (br_rotatedBack P) (br_kempeClosed_rotatedBack hP) ⟨et, rfl, hPet⟩
  refine ⟨es', ⟨k, hk, ?_⟩, hPes'⟩
  refine List.rotate_injective 1 ?_
  change es'.rotate 1 = (trace (r.map k)).rotate 1
  rw [hes', hD, List.map_rotate, trace_rotate]



/-- every contract ring trace lies in the color tree of the contracted program (no validity needed) -/
theorem ccRing_mem_cpcolor {cf : Config} {cpc : CProg}
    (hcpc : cfctr cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) = some cpc) :
    ∀ et : List Color, (cfmap cf).map.CcRingTrace (cfcontract cf) (cfring cf).reverse et →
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
  have hrev : (cfring cf).reverse = (cpmap cf.prog).cpring := by
    rw [cfring, List.reverse_reverse]
    rfl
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
    refine br_listMask_eq_self _ _ ?_ ?_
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
  refine ⟨fun w => (evenPerm et.tail) (k' w), br_coloring_map_edgePerm _ hk'col, ?_⟩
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


namespace Bulk

/-- the contract half of the bulk check, without `validCtrm` -/
def contractCheckAny (cf : Config) (m : ℕ) (R : List ℕ) : Bool :=
  match cfctr cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) with
  | some cpc => (bulkFinal cpc &&& ((2 ^ 3 ^ m - 1) ^^^ knownMask m R)) == 0
  | none => false

/-- **Bulk checks give the coclosure condition for a contract of any size.** -/
theorem coclosure_of_bulkChecks (cf : Config) (m : ℕ) (hcf : cprsize cf.prog = m + 1)
    (R H C : List ℕ) (hlenH : R.length = H.length) (hClen : m < 2 ^ C.length)
    (hH : H = minPerm m R) (hgood : goodCheck m R cf.prog = true)
    (hchoice : choiceCheck m R C = true) (hpairs : allPairs m R H C = true)
    (hctr : contractCheckAny cf m R = true) :
    ∀ et : List Color, (cfmap cf).map.CcRingTrace (cfcontract cf) (cfring cf).reverse et →
      KempeCoclosure ((cfmap cf).map.RingTrace (cfring cf).reverse) et := by
  have hknown := known_coclosure cf m hcf R H C hlenH hClen hH hgood hchoice hpairs
  unfold contractCheckAny at hctr
  cases hcpc : cfctr cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) with
  | none => rw [hcpc] at hctr; exact absurd hctr (by simp)
  | some cpc =>
    rw [hcpc] at hctr
    simp only [beq_iff_eq] at hctr
    have hsize0 : cprsize cpc = cprsize cf.prog := cprsize_cfctr_replicate (by rw [cfcontractMask, length_ctrmask]) hcpc
    intro et htr
    have hmem := ccRing_mem_cpcolor hcpc et htr
    have hsize : (cfmap cf).cpring.length = cprsize cf.prog := size_ring_cpmap cf.prog
    have hrr : (cfring cf).reverse = (cfmap cf).cpring := List.reverse_reverse _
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
    have hsize' : cprsize cpc = m + 1 := by rw [hsize0, hcf]
    obtain ⟨j, hjlt, hbit, g, hg⟩ := contract_mem_bulk hsize' hmem
    have hkn : (knownMask m R).testBit j = true := by
      have := congrArg (fun x => x.testBit j) hctr
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit,
        hbit, hjlt, decide_true, Bool.true_and, Bool.true_xor] at this
      cases h : (knownMask m R).testBit j
      · rw [h] at this; exact absurd this (by simp)
      · rfl
    have hcot : KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1)) (et.rotate 1) := by
      rw [br_rotate_one_eq_completeTrace hne hsum, hg]
      exact kempeCoclosure_map g (hknown j hjlt hkn)
    rw [hrr]
    exact br_kempeCoclosure_of_rotate hcot

end Bulk
end H6B
end FourColor
