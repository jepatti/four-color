import FourColorGeometry.F7Kempe.F7Compat
import F7Link.F7Odd
import FourColor.Birkhoff

/-! # The coclosure field for the odd heptagon family F7, from the contract

For the configuration `⟨s, ctr, f7Prog j⟩` (odd hub degree `j + 8 = 2U + 9`) whose contract satisfies
`F7Bands` (the selected contract edges are exactly the edges of reducer C's two trees): every contract
ring trace lies in the Kempe co-closure of the ring traces of the configuration.
Assembled from `f7_cc_compat` (contract coloring → `Compat` word), `f7_odd` (LEAN-PROVEN all-n Kempe
statement on the graph model) and `f7_ext_ringTrace` (`Ext` words are ring traces of `cpmap (f7Prog j)`). -/

namespace FourColor

open _root_.List Hypermap

theorem f7_getD_range_map (w : List Color) : (range w.length).map (fun i => w.getD i 0) = w := by
  apply ext_getElem (by simp)
  intro i h1 h2
  simp [getD_eq_getElem?_getD, getElem?_eq_getElem h2]

/-- **Coclosure, at the level of the construction map.** -/
theorem f7_coclosure_cp {j U : ℕ} (hj : j = 2 * U + 1) {mask : List Bool} (HB : F7Bands j U mask)
    (et : List Color)
    (h : (cpmap (f7Prog j)).map.CcRingTrace (listMask mask (ctrenum (f7Prog j))) (cpmap (f7Prog j)).cpring et) :
    KempeCoclosure ((cpmap (f7Prog j)).map.RingTrace (cpmap (f7Prog j)).cpring) et := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨hcomp, hzf⟩ := f7_cc_compat hj HB hk
  have key := Sym.F7Link.f7_odd hcomp
  have hlen : ((cpmap (f7Prog j)).cpring.map k).length = j + 11 := by
    rw [length_map, size_ring_cpmap, cprsize_f7M]
  rw [hlen] at key
  intro P hP hPet
  obtain ⟨et', ⟨g, w', hw'l, hext, rfl⟩, hP', hz'⟩ := key _ (kempeClosed_zf hP) ⟨hPet, hzf⟩
  refine ⟨_, ?_, hP'⟩
  apply RingTrace.map_edgePerm
  rw [zero_mem_map_edgePerm] at hz'
  let φ : ℕ → Color := fun i => if i < j + 11 then w'.getD i 0 else w'.getD 0 0
  have hwφ : (range (j + 11)).map φ = w' := by
    rw [← f7_getD_range_map w', hw'l]
    apply map_congr_left; intro i hi; simp [φ, mem_range.mp hi]
  have hφw : φ (j + 11) = φ 0 := by simp [φ]
  have htr := trace_range φ (j + 11) (by omega) hφw
  rw [hwφ] at htr
  have hp : ∀ i < j + 11, φ i ≠ φ (i + 1) := by
    intro i hi heq
    apply hz'
    rw [htr]
    exact mem_map.mpr ⟨i, mem_range.mpr hi, by rw [heq, Color.add_self]⟩
  rw [← hwφ] at hext ⊢
  exact f7_ext_ringTrace j hφw hp hext

/-- **The coclosure field for `⟨s, ctr, f7Prog j⟩`**, odd hub degree `j + 8 = 2U + 9`, provided the
contract mask satisfies `F7Bands`. -/
theorem f7Odd_coclosure {j U : ℕ} (hj : j = 2 * U + 1) (s : Bool) (ctr : List ℕ)
    (HB : F7Bands j U (cfcontractMask ⟨s, ctr, f7Prog j⟩)) : ∀ et : List Color,
    (cfmap ⟨s, ctr, f7Prog j⟩).map.CcRingTrace (cfcontract ⟨s, ctr, f7Prog j⟩)
      (cfring ⟨s, ctr, f7Prog j⟩).reverse et →
    KempeCoclosure ((cfmap ⟨s, ctr, f7Prog j⟩).map.RingTrace (cfring ⟨s, ctr, f7Prog j⟩).reverse) et := by
  intro et ⟨k, hk, het⟩
  change (cpmap (f7Prog j)).map.CcColoring
    (listMask (cfcontractMask ⟨s, ctr, f7Prog j⟩) (ctrenum (f7Prog j))) k at hk
  change et = trace ((cpmap (f7Prog j)).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (f7Prog j)).map.RingTrace
    (cpmap (f7Prog j)).cpring.reverse.reverse) et
  rw [List.reverse_reverse]
  exact f7_coclosure_cp hj HB et ⟨k, hk, het⟩

end FourColor

