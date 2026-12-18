import FourColor.Kempe
/-!
# Kempe co-closure along a rotation of the trace, any number of steps

The port proves the one-step case privately (`CfReducible.kempeCoclosure_of_rotate`, via the chromogram
rotation `gramRot`).  This file restates it for any predicates and any `n`, so a family whose search order
(frame order, the growing stretch first) is a rotation of the port's ring order can use certificates
built in its own order.
-/
namespace FourColor.Sym
open FourColor

/-- traces that are `n`-step rotations of traces satisfying `P` -/
def rotB (n : ℕ) (P : List Color → Prop) (et : List Color) : Prop := ∃ es, es.rotate n = et ∧ P es

theorem kempeClosed_rotB1 {P : List Color → Prop} (hP : KempeClosed P) : KempeClosed (rotB 1 P) := by
  rintro et1 ⟨es, rfl, hes⟩
  obtain ⟨hperm, w, hw, hw'⟩ := hP es hes
  refine ⟨fun g => ⟨es.map g, by rw [List.map_rotate], hperm g⟩, gramRot w, ?_, ?_⟩
  · rw [matchg_gramRot]; exact hw
  · intro et2 h2
    obtain ⟨es2, rfl⟩ := Hypermap.exists_rotate_one et2
    rw [matchg_gramRot] at h2
    exact ⟨es2, rfl, hw' es2 h2⟩

theorem rotB_succ (n : ℕ) (P : List Color → Prop) : rotB (n + 1) P = rotB 1 (rotB n P) := by
  funext et
  apply propext
  constructor
  · rintro ⟨es, rfl, h⟩
    exact ⟨es.rotate n, by rw [List.rotate_rotate], es, rfl, h⟩
  · rintro ⟨_, rfl, es, rfl, h⟩
    exact ⟨es, by rw [List.rotate_rotate], h⟩

theorem kempeClosed_rotB {P : List Color → Prop} (hP : KempeClosed P) : ∀ n, KempeClosed (rotB n P)
  | 0 => by
    have : rotB 0 P = P := by
      funext et; apply propext
      constructor
      · rintro ⟨es, rfl, h⟩; simpa using h
      · intro h; exact ⟨et, by simp, h⟩
    rw [this]; exact hP
  | n + 1 => by rw [rotB_succ]; exact kempeClosed_rotB1 (kempeClosed_rotB hP n)

/-- **Transport of a Kempe co-closure along an `n`-step rotation.**  If every trace of `Q` is the
`n`-step rotation of a trace of `P`, a co-closure for `Q` at `et.rotate n` gives one for `P` at `et`. -/
theorem kempeCoclosure_of_rotate (n : ℕ) {P Q : List Color → Prop} {et : List Color}
    (hQP : ∀ x, Q x → ∃ y, P y ∧ x = y.rotate n) (h : KempeCoclosure Q (et.rotate n)) :
    KempeCoclosure P et := by
  intro P' hP' hP'et
  obtain ⟨et', hQ, es, hes, hP'es⟩ := h (rotB n P') (kempeClosed_rotB hP' n) ⟨et, rfl, hP'et⟩
  obtain ⟨y, hy, rfl⟩ := hQP et' hQ
  have : es = y := List.rotate_injective n hes
  subst this
  exact ⟨es, hy, hP'es⟩

end FourColor.Sym

