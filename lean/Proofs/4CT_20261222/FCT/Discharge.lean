module

public import FCT.Cap.PlaceLink
public import FCT.SmallFaces

@[expose] public section

/-! Glue for the discharging step: a hub table plus a bound on the hub word gives hub charge ≤ 0
at that hub; letters of a Good map lie in 5..12. -/
namespace FCT.Map
open Function FCT.Cap FCT.Dred FCT.LD

variable {D : Type} [DecidableEq D] [Fintype D] {G : Map D}

theorem letters_good (hG : Good G) {z : D} {n : ℕ} (hn : minimalPeriod G.f z = n) (h12 : n ≤ 12) :
    Letters n (fun p => letter G z (stdA n) p) := by
  refine ⟨?_, fun p _ => ⟨?_, ?_⟩⟩
  · simp only [letter, door, hn, cap]; omega
  · simp only [letter, cap]
    exact le_min (face_ge5 hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc _) (by norm_num)
  · simp only [letter, cap]; exact min_le_right _ _

/-- a valid hub table and a word bound give hub charge at most zero -/
theorem hub_le_zero {rs : List Rule} {n : ℕ} {tab : List (Option Cons × Option Cons)} (hv : AllValid D n rs tab)
    (hpos : posOK n tab = true) (hG : Good G) {z : D} (hn : minimalPeriod G.f z = n) (hn0 : 0 < n)
    (hw : wordCharge n tab (fun p => letter G z (stdA n) p) ≤ 0) :
    hubCharge G (out G rs) z ≤ 0 :=
  le_trans (hub_le_word (allValid_len hv) hpos (allValid_get hv) hG.hp hG.hc hn hn0) hw

end FCT.Map
