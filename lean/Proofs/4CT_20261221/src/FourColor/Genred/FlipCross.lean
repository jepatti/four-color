import FourColor.Genred.FlipTransfer
import FourColor.CfReducible

set_option autoImplicit false

/-!
# The cross-configuration certificate for a chord reducer

Step A6 of the chord-reducer route.  `cf` is the configuration K, `cff` the flipped
configuration K^f with its (ordinary, valid) contract.  If the port's contract tree of `cff`
is disjoint from a Kempe tree of `cf`, then every chord trace of K (contract ring traces for
`d :: cc` or `cc` whose colorings separate the two faces joined by the new E-link) lies in the
Kempe co-closure of the ring traces of K: the last hypothesis of
`not_embed_reducible_flip_chord`.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap
open private rotate_one_eq_completeTrace kempeCoclosure_of_rotate from FourColor.CfReducible

/-- The body shared by all depths: `T` is any tree whose missing traces are in the co-closure
of `cf`. -/
theorem chord_coclosure_of_tree {cf cff : Config} {d : (cfmap cf).Dart}
    (r : FlipRel (cfmap cf) (cfmap cff) d)
    (hflip : (cfmap cf).map.FlipOK d) (hp : (cfmap cf).map.Plain)
    (hd : d ∉ (cfmap cf).map.insertE ((cfcontract cff).map r.iso.e))
    (hsize : cprsize cff.prog = cprsize cf.prog) {T : Ctree}
    (hchk : (contractCtree cff).elim false (Ctree.disjoint T) = true)
    (hco : ∀ et : List Color, et.length = cprsize cf.prog - 1 →
      Ctree.mem T (evenize et) = false →
        KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1))
          (completeTrace et))
    {et : List Color}
    (h : (cfmap cf).map.CcRingTraceNe (d :: (cfcontract cff).map r.iso.e) (cfmap cf).cpring
          ((cfmap cf).map.node d) ((cfmap cf).map.node ((cfmap cf).map.edge d)) et ∨
        (cfmap cf).map.CcRingTraceNe ((cfcontract cff).map r.iso.e) (cfmap cf).cpring
          ((cfmap cf).map.node d) ((cfmap cf).map.node ((cfmap cf).map.edge d)) et) :
    KempeCoclosure ((cfmap cf).map.RingTrace (cfmap cf).cpring) et := by
  have htr : (cfmap cff).map.CcRingTrace (cfcontract cff) (cfmap cff).cpring et :=
    r.ccRingTrace_of_ne hflip hp hd h
  rcases hc : contractCtree cff with _ | cct
  · rw [hc] at hchk; exact absurd hchk (by simp)
  rw [hc] at hchk
  simp only [Option.elim] at hchk
  obtain ⟨-, hcol⟩ := contract_ctreeP hc
  have hrr : (cfring cff).reverse = (cfmap cff).cpring := List.reverse_reverse _
  have hmem := Ctree.mem_eq_false_of_disjoint hchk (hcol et (by rw [hrr]; exact htr))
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
  have hlen' : et.tail.length = cprsize cf.prog - 1 := by rw [List.length_tail, hlen]
  have hcot : KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1))
      (et.rotate 1) := by
    rw [rotate_one_eq_completeTrace hne hsum]
    exact hco et.tail hlen' hmem
  exact kempeCoclosure_of_rotate hcot

/-- **The chord certificate**, against the full Kempe tree of K. -/
theorem chord_coclosure {cf cff : Config} {d : (cfmap cf).Dart}
    (r : FlipRel (cfmap cf) (cfmap cff) d)
    (hflip : (cfmap cf).map.FlipOK d) (hp : (cfmap cf).map.Plain)
    (hd : d ∉ (cfmap cf).map.insertE ((cfcontract cff).map r.iso.e))
    (hsize : cprsize cff.prog = cprsize cf.prog)
    (hchk : (contractCtree cff).elim false (Ctree.disjoint (kempeTree cf.prog)) = true)
    {et : List Color}
    (h : (cfmap cf).map.CcRingTraceNe (d :: (cfcontract cff).map r.iso.e) (cfmap cf).cpring
          ((cfmap cf).map.node d) ((cfmap cf).map.node ((cfmap cf).map.edge d)) et ∨
        (cfmap cf).map.CcRingTraceNe ((cfcontract cff).map r.iso.e) (cfmap cf).cpring
          ((cfmap cf).map.node d) ((cfmap cf).map.node ((cfmap cf).map.edge d)) et) :
    KempeCoclosure ((cfmap cf).map.RingTrace (cfmap cf).cpring) et :=
  chord_coclosure_of_tree r hflip hp hd hsize hchk
    (fun _ hlen hmem => (not_mem_kempeTree_iff cf.prog hlen).mp hmem) h

/-- **The chord certificate**, against the Kempe tree after `n` plain closure cycles. -/
theorem chord_coclosure_num {n : ℕ} {cf cff : Config} {d : (cfmap cf).Dart}
    (r : FlipRel (cfmap cf) (cfmap cff) d)
    (hflip : (cfmap cf).map.FlipOK d) (hp : (cfmap cf).map.Plain)
    (hd : d ∉ (cfmap cf).map.insertE ((cfcontract cff).map r.iso.e))
    (hsize : cprsize cff.prog = cprsize cf.prog)
    (hchk : (contractCtree cff).elim false (Ctree.disjoint (kempeTreeNum n cf.prog)) = true)
    {et : List Color}
    (h : (cfmap cf).map.CcRingTraceNe (d :: (cfcontract cff).map r.iso.e) (cfmap cf).cpring
          ((cfmap cf).map.node d) ((cfmap cf).map.node ((cfmap cf).map.edge d)) et ∨
        (cfmap cf).map.CcRingTraceNe ((cfcontract cff).map r.iso.e) (cfmap cf).cpring
          ((cfmap cf).map.node d) ((cfmap cf).map.node ((cfmap cf).map.edge d)) et) :
    KempeCoclosure ((cfmap cf).map.RingTrace (cfmap cf).cpring) et :=
  chord_coclosure_of_tree r hflip hp hd hsize hchk
    (fun _ hlen hmem => kempeCoclosure_of_not_mem_kempeTreeNum cf.prog hlen hmem) h

end FourColor
