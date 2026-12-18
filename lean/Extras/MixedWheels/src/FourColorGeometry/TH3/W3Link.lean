import FourColorGeometry.TH3.W3Ext
import FourColorGeometry.Franklin.FrLink

/-! # The wheel `6 5 6 5^(2k)`: from good traces of `G0W.V0` (frame order) to ring traces

A Kempe co-closure of the good traces of `G0W.V0` at the frame-order trace `et.rotate 3` gives a Kempe
co-closure of the ring traces of the configuration at `et` (Lean `cpring` order), for every zero-free
trace `et` of length `2k + 5`. -/

namespace FourColor
namespace TH3

open _root_.List Hypermap MW Color

/-- a ring word whose trace has no zero is proper (consecutive letters differ, also across the wrap) -/
theorem proper_of_zf {w : List Color} (hz : (0 : Color) ∉ trace w) :
    (∀ i, i + 1 < w.length → w.getD i c0 ≠ w.getD (i + 1) c0) ∧
    (1 ≤ w.length → w.getD (w.length - 1) c0 ≠ w.getD 0 c0) := by
  rw [trace_eq_zipWith] at hz
  have key : ∀ i, i < w.length → w.getD i c0 ≠ w.getD ((i + 1) % w.length) c0 := by
    intro i hi he
    apply hz
    have hl : i < (zipWith (· + ·) w (w.rotate 1)).length := by simp [hi]
    refine mem_iff_getElem.mpr ⟨i, hl, ?_⟩
    rw [getElem_zipWith, getElem_rotate]
    rw [getD_eq_getElem?_getD, getElem?_eq_getElem hi, getD_eq_getElem?_getD,
      getElem?_eq_getElem (Nat.mod_lt _ (by omega))] at he
    simp only [Option.getD_some] at he
    simp only [he, Color.add_self]
  refine ⟨fun i hi => ?_, fun h1 => ?_⟩
  · have := key i (by omega)
    rwa [Nat.mod_eq_of_lt hi] at this
  · have := key (w.length - 1) (by omega)
    rwa [show w.length - 1 + 1 = w.length by omega, Nat.mod_self] at this

variable (k : ℕ)

/-- A good trace of `G0W.V0` of length `2k + 5` with no zero is the 3-step rotation of a ring trace. -/
theorem w3_good_rot (hk : 2 ≤ k) {x : List Color} (hg : Sym.GoodTr Sym.G0W.V0 x)
    (hz : (0 : Color) ∉ x) (hl : x.length = 2 * k + 5) :
    ∃ y, (cpmap (mwProg (w3Mid k) false)).map.RingTrace (cpmap (mwProg (w3Mid k) false)).cpring y ∧
      x = y.rotate 3 := by
  obtain ⟨g, l, hacc, rfl⟩ := hg
  have hext := Sym.W3.g0_extW hacc
  generalize c0 :: l = w at hacc hext hz hl ⊢
  rw [zero_mem_map_edgePerm] at hz
  have hwl : w.length = 2 * k + 5 := by simpa using hl
  obtain ⟨hp, hw⟩ := proper_of_zf hz
  rw [hwl] at hp hw
  have hRT := w3_ext_ring k hk hwl hp (hw (by omega)) hext
  refine ⟨(trace (w.rotate (2 * k + 2))).map g, RingTrace.map_edgePerm g hRT, ?_⟩
  rw [← map_rotate, trace_rotate, rotate_rotate, show 2 * k + 2 + 3 = (trace w).length by simp [hwl],
    rotate_length]

/-- **Frame-order co-closure gives ring-order co-closure.** -/
theorem w3_kc_of_good (hk : 2 ≤ k) {et : List Color} (hl : et.length = 2 * k + 5) (hz : (0 : Color) ∉ et)
    (h : KempeCoclosure (Sym.GoodTr Sym.G0W.V0) (et.rotate 3)) :
    KempeCoclosure ((cpmap (mwProg (w3Mid k) false)).map.RingTrace (cpmap (mwProg (w3Mid k) false)).cpring) et := by
  apply Sym.kempeCoclosure_of_rotate 3
    (Q := fun x => (Sym.GoodTr Sym.G0W.V0 x ∧ (0 : Color) ∉ x) ∧ x.length = 2 * k + 5)
  · rintro x ⟨⟨hg, hz⟩, hl⟩; exact w3_good_rot k hk hg hz hl
  · intro P hP hPet
    obtain ⟨et', hg, ⟨⟨hP', hz'⟩, hl'⟩⟩ := h _ (kempeClosed_len_zfF hP (2 * k + 5))
      ⟨⟨hPet, by rwa [mem_rotate]⟩, by rw [length_rotate, hl]⟩
    exact ⟨et', ⟨⟨hg, hz'⟩, hl'⟩, hP'⟩

end TH3
end FourColor
