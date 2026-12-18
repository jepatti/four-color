import FourColorGeometry.H6.H6Color
import FourColorGeometry.Sym.Classes
import FourColorGeometry.Sym.KcRot
import FourColorGeometry.H6.H6Trace

/-! # From good traces of `G0H6.V0` (frame order) to ring traces of `cpmap (h6Prog (j + 2))`

A Kempe co-closure of the good traces of `G0H6.V0` at the frame-order trace `et.rotate 10` gives a
Kempe co-closure of the ring traces of the configuration at `et` (Lean `cpring` order), for every
zero-free trace `et` of length `j + 11`. -/

namespace FourColor

open _root_.List Hypermap

theorem kempeClosed_len_zf {P : List Color → Prop} (hP : KempeClosed P) (L : ℕ) :
    KempeClosed (fun et => (P et ∧ (0 : Color) ∉ et) ∧ et.length = L) := by
  intro et ⟨hp, hl⟩
  obtain ⟨hperm, w, hm, hw⟩ := H6T.kempeClosed_zf hP et hp
  refine ⟨fun g => ⟨hperm g, by simpa using hl⟩, w, hm, fun et' h' => ⟨hw et' h', ?_⟩⟩
  rw [← hl]; exact (matchg_length _ _ _ h').symm.trans (matchg_length _ _ _ hm)

/-- A good trace of `G0H6.V0` of length `j + 11` with no zero is the 10-step rotation of a ring trace. -/
theorem h6_good_rot (j : ℕ) {x : List Color} (hg : Sym.GoodTr Sym.G0H6.V0 x)
    (hz : (0 : Color) ∉ x) (hl : x.length = j + 11) :
    ∃ y, (cpmap (h6Prog (j + 2))).map.RingTrace (cpmap (h6Prog (j + 2))).cpring y ∧
      x = y.rotate 10 := by
  obtain ⟨g, l, hacc, rfl⟩ := hg
  have hext := Sym.H6Link.g0_ext6 hacc
  generalize Color.c0 :: l = w' at hacc hext hz hl ⊢
  have hw'l : w'.length = j + 11 := by simpa using hl
  set wL := w'.rotate (j + 1) with hwL
  have hrot : wL.rotate 10 = w' := by
    rw [hwL, rotate_rotate, show j + 1 + 10 = w'.length by omega, rotate_length]
  have hwLl : wL.length = j + 11 := by rw [hwL, length_rotate, hw'l]
  let φ : ℕ → Color := fun i => if i < j + 11 then wL.getD i 0 else wL.getD 0 0
  have hwφ : (range (j + 11)).map φ = wL := by
    apply ext_getElem (by simp [hwLl])
    intro i h1 h2
    simp only [length_map, length_range] at h1
    simp [φ, h1, getD_eq_getElem?_getD, getElem?_eq_getElem h2]
  have hφw : φ (j + 11) = φ 0 := by simp [φ]
  have htr := H6T.trace_range φ (j + 11) (by omega) hφw
  rw [hwφ] at htr
  have hzL : (0 : Color) ∉ trace wL := by
    intro h0
    apply hz
    rw [zero_mem_map_edgePerm, ← hrot, trace_rotate]
    exact (mem_rotate).mpr h0
  have hp : ∀ i < j + 11, φ i ≠ φ (i + 1) := by
    intro i hi heq
    apply hzL
    rw [htr]
    exact mem_map.mpr ⟨i, mem_range.mpr hi, by rw [heq, Color.add_self]⟩
  have hext' : Sym.H6Link.Ext6 (((range (j + 11)).map φ).rotate 10) := by
    rw [hwφ, hrot]; exact hext
  have hRT := h6_ext_ringTrace j hφw hp hext'
  rw [hwφ] at hRT
  refine ⟨(trace wL).map g, RingTrace.map_edgePerm g hRT, ?_⟩
  rw [← map_rotate, ← trace_rotate, hrot]

/-- **Frame-order co-closure gives ring-order co-closure.** -/
theorem h6_kc_of_good (j : ℕ) {et : List Color} (hl : et.length = j + 11) (hz : (0 : Color) ∉ et)
    (h : KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) (et.rotate 10)) :
    KempeCoclosure ((cpmap (h6Prog (j + 2))).map.RingTrace (cpmap (h6Prog (j + 2))).cpring) et := by
  apply Sym.kempeCoclosure_of_rotate 10
    (Q := fun x => (Sym.GoodTr Sym.G0H6.V0 x ∧ (0 : Color) ∉ x) ∧ x.length = j + 11)
  · rintro x ⟨⟨hg, hz⟩, hl⟩; exact h6_good_rot j hg hz hl
  · intro P hP hPet
    obtain ⟨et', hg, ⟨⟨hP', hz'⟩, hl'⟩⟩ := h _ (kempeClosed_len_zf hP (j + 11))
      ⟨⟨hPet, by rwa [mem_rotate]⟩, by rw [length_rotate, hl]⟩
    exact ⟨et', ⟨⟨hg, hz'⟩, hl'⟩, hP'⟩

end FourColor

