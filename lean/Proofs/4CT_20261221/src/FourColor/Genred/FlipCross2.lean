import FourColor.Genred.FlipTwoSeed
import FourColor.CfReducible

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The cross-configuration certificate for a TWO-flip reducer

As `FlipCross` but with two flips: `cf` is the configuration K, `cff` the twice flipped
configuration with its ordinary valid contract.  If the port's contract tree of `cff` is
disjoint from a Kempe tree of `cf`, every trace of K in any of the four contract cases, of a
coloring separating both chords, lies in the Kempe co-closure of the ring traces of K: the
last hypothesis of `not_embed_reducible_flip2_chord_core`.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap
open private rotate_one_eq_completeTrace kempeCoclosure_of_rotate from FourColor.CfReducible

section
variable {cf cff : Config} {d₁ d₂ : (cfmap cf).Dart}

/-- The four-case chord hypothesis of a two-flip reducer, for the contract of `cff`. -/
abbrev Sep4 (R : FlipRel2 (cfmap cf) (cfmap cff) d₁ d₂) (et : List Color) : Prop :=
  (cfmap cf).map.CcRingTraceSep ((cfcontract cff).map R.iso.e) (cfmap cf).cpring
      [((cfmap cf).map.fa1 d₁, (cfmap cf).map.fb1 d₁),
        ((cfmap cf).map.fa1 d₂, (cfmap cf).map.fb1 d₂)] et ∨
    (cfmap cf).map.CcRingTraceSep (d₁ :: (cfcontract cff).map R.iso.e) (cfmap cf).cpring
      [((cfmap cf).map.fa1 d₁, (cfmap cf).map.fb1 d₁),
        ((cfmap cf).map.fa1 d₂, (cfmap cf).map.fb1 d₂)] et ∨
    (cfmap cf).map.CcRingTraceSep (d₂ :: (cfcontract cff).map R.iso.e) (cfmap cf).cpring
      [((cfmap cf).map.fa1 d₁, (cfmap cf).map.fb1 d₁),
        ((cfmap cf).map.fa1 d₂, (cfmap cf).map.fb1 d₂)] et ∨
    (cfmap cf).map.CcRingTraceSep (d₁ :: d₂ :: (cfcontract cff).map R.iso.e) (cfmap cf).cpring
      [((cfmap cf).map.fa1 d₁, (cfmap cf).map.fb1 d₁),
        ((cfmap cf).map.fa1 d₂, (cfmap cf).map.fb1 d₂)] et

/-- The body shared by all depths: `T` is any tree whose missing traces are in the co-closure
of `cf`. -/
theorem chord2_coclosure_of_tree (R : FlipRel2 (cfmap cf) (cfmap cff) d₁ d₂)
    (ha : (cfmap cf).map.FlipApart d₁ d₂)
    (hf₁ : (cfmap cf).map.FlipOK d₁) (hf₂ : (cfmap cf).map.FlipOK d₂)
    (hp : (cfmap cf).map.Plain)
    (hd₁ : d₁ ∉ (cfmap cf).map.insertE (d₂ :: (cfcontract cff).map R.iso.e))
    (hd₂ : d₂ ∉ (cfmap cf).map.insertE ((cfcontract cff).map R.iso.e))
    (hsize : cprsize cff.prog = cprsize cf.prog) {T : Ctree}
    (hchk : (contractCtree cff).elim false (Ctree.disjoint T) = true)
    (hco : ∀ et : List Color, et.length = cprsize cf.prog - 1 →
      Ctree.mem T (evenize et) = false →
        KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1))
          (completeTrace et))
    {et : List Color} (h : Sep4 R et) :
    KempeCoclosure ((cfmap cf).map.RingTrace (cfmap cf).cpring) et := by
  have htr : (cfmap cff).map.CcRingTrace (cfcontract cff) (cfmap cff).cpring et :=
    ccRingTrace_of_sep2 R.iso R.ring ha hf₁ hf₂ hp R.off₁ R.off₁' R.off₂ R.off₂' hd₁ hd₂ h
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

/-- **The two-flip chord certificate**, against the full Kempe tree of K. -/
theorem chord2_coclosure (R : FlipRel2 (cfmap cf) (cfmap cff) d₁ d₂)
    (ha : (cfmap cf).map.FlipApart d₁ d₂)
    (hf₁ : (cfmap cf).map.FlipOK d₁) (hf₂ : (cfmap cf).map.FlipOK d₂)
    (hp : (cfmap cf).map.Plain)
    (hd₁ : d₁ ∉ (cfmap cf).map.insertE (d₂ :: (cfcontract cff).map R.iso.e))
    (hd₂ : d₂ ∉ (cfmap cf).map.insertE ((cfcontract cff).map R.iso.e))
    (hsize : cprsize cff.prog = cprsize cf.prog)
    (hchk : (contractCtree cff).elim false (Ctree.disjoint (kempeTree cf.prog)) = true)
    {et : List Color} (h : Sep4 R et) :
    KempeCoclosure ((cfmap cf).map.RingTrace (cfmap cf).cpring) et :=
  chord2_coclosure_of_tree R ha hf₁ hf₂ hp hd₁ hd₂ hsize hchk
    (fun _ hlen hmem => (not_mem_kempeTree_iff cf.prog hlen).mp hmem) h

/-- **The two-flip chord certificate**, against the Kempe tree after `n` plain closure cycles. -/
theorem chord2_coclosure_num {n : ℕ} (R : FlipRel2 (cfmap cf) (cfmap cff) d₁ d₂)
    (ha : (cfmap cf).map.FlipApart d₁ d₂)
    (hf₁ : (cfmap cf).map.FlipOK d₁) (hf₂ : (cfmap cf).map.FlipOK d₂)
    (hp : (cfmap cf).map.Plain)
    (hd₁ : d₁ ∉ (cfmap cf).map.insertE (d₂ :: (cfcontract cff).map R.iso.e))
    (hd₂ : d₂ ∉ (cfmap cf).map.insertE ((cfcontract cff).map R.iso.e))
    (hsize : cprsize cff.prog = cprsize cf.prog)
    (hchk : (contractCtree cff).elim false (Ctree.disjoint (kempeTreeNum n cf.prog)) = true)
    {et : List Color} (h : Sep4 R et) :
    KempeCoclosure ((cfmap cf).map.RingTrace (cfmap cf).cpring) et :=
  chord2_coclosure_of_tree R ha hf₁ hf₂ hp hd₁ hd₂ hsize hchk
    (fun _ hlen hmem => kempeCoclosure_of_not_mem_kempeTreeNum cf.prog hlen hmem) h

end

end FourColor
