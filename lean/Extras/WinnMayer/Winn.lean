import Around.Basic
import WinnMayer.Configs
import FCT.Charge
import WinnMayer.Red
import Around.Cmd

/-!
# Winn's lemma, and a face with seven sides

In a minimal counterexample every face with 5 or 6 sides has a neighbor with at least 7 sides (Winn 1937). If all neighbors had 5 or 6 sides,
one of the configurations of `WinnMayer.Table` would lie around the face: the search goes through all sizes of the neighbors. Since some
face has fewer than 6 sides by Euler's formula, some face has at least 7 (Errera, Franklin, Winn).
-/

set_option maxRecDepth 1000000
set_option Elab.async false
namespace WinnMayer

open FCT FCT.Map FCT.Near FCT.LD Around Function

abbrev near : List Pat := limitNear 6

namespace Five
around_data 5 free near cfgs
end Five

namespace Six
around_data 6 free near cfgs
end Six

variable {D : Type} {G : Map D}

/-- **Winn's lemma**: in a minimal counterexample, a face with 5 or 6 sides has a neighbor with at least 7. -/
theorem minor_touches_major [DecidableEq D] [Finite D] (hG : Good G) (x : D) (hx : G.faceSize x ≤ 6) :
    ∃ j, 7 ≤ G.faceSize (G.e ((G.f^[j]) x)) := by
  have := Fintype.ofFinite D
  by_contra h
  push Not at h
  have h' : ∀ r, G.faceSize (G.e ((G.f^[r]) x)) ≤ 6 := fun r => Nat.lt_succ_iff.mp (h r)
  have h5 : 5 ≤ G.faceSize x := face_ge5 hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc x
  rcases (show G.faceSize x = 5 ∨ G.faceSize x = 6 by omega) with e | e
  · exact closed Five.data Five.range (noFit_use usable Five.used) hG e (by norm_num) (by decide) (limitNear_avoids (by norm_num) h')
  · exact closed Six.data Six.range (noFit_use usable Six.used) hG e (by norm_num) (by decide) (limitNear_avoids (by norm_num) h')

/-- In a minimal counterexample no hexagon has six hexagons around it. -/
theorem hexagon_not_all_six [DecidableEq D] [Finite D] (hG : Good G) (x : D) (hx : G.faceSize x = 6) :
    ¬ ∀ j, G.faceSize (G.e ((G.f^[j]) x)) = 6 := fun h => by
  obtain ⟨j, hj⟩ := minor_touches_major hG x hx.le
  have := h j; omega

/-- **Seven neighbors**: a minimal counterexample has a face with at least 7 sides (Errera, Franklin, Winn). -/
theorem has_seven [DecidableEq D] [Finite D] (hG : Good G) : ∃ x, 7 ≤ G.faceSize x := by
  have := Fintype.ofFinite D
  rcases isEmpty_or_nonempty D with hD | ⟨⟨x⟩⟩
  · exact absurd ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩ hG.hnc
  · by_cases h : G.faceSize x ≤ 6
    · exact ⟨_, (minor_touches_major hG x h).choose_spec⟩
    · exact ⟨x, by omega⟩

end WinnMayer
