import Around.Charge
import Around.Cmd
import FCT.RulesData
import Heesch.All

/-!
# Not only fives and sevens

A minimal counterexample has a face whose number of sides is neither 5 nor 7 (Heesch 1972). Charge moves by the 32 rules of Robertson, Sanders,
Seymour and Thomas. If all faces had 5 or 7 sides, some face would end with a positive charge, and then one of the reducible configurations of
`Heesch.Table` would lie around it.
-/

set_option maxRecDepth 1000000
set_option Elab.async false
namespace Heesch

open FCT FCT.Map FCT.Cap FCT.Wheel FCT.Near FCT.LD FCT.RulesData Around Function

/-- all faces near the hub have 5 or 7 sides -/
abbrev only (n : ℕ) : List Pat := limit n 7 ++ never n 6 6

namespace Five
abbrev tab := charges 5 all
abbrev ext := only 5
around_data 5 tab ext used
end Five

namespace Seven
abbrev tab := charges 7 all
abbrev ext := only 7
around_data 7 tab ext used
end Seven

/-- **Heesch's theorem**: in a minimal counterexample some face has neither 5 nor 7 sides. -/
theorem not_only_five_seven {D : Type} {G : Map D} [DecidableEq D] [Finite D] (hG : Good G) :
    ¬ ∀ x, G.faceSize x = 5 ∨ G.faceSize x = 7 := by
  have := Fintype.ofFinite D
  intro h
  have ext : ∀ n z, ∀ P ∈ only n, Avoids G n z P := fun n z P hP =>
    (List.mem_append.1 hP).elim (limit_avoids (fun x => by have := h x; omega) P)
      (never_avoids (by norm_num) (fun x => by have := h x; omega) z P)
  obtain ⟨z, hz⟩ := exists_pos_charge hG all
  refine absurd hz (not_lt.2 ?_)
  rcases h z with e | e
  · exact bound Five.data Five.range (noFit_use usable Five.used) hG e (by norm_num) (by decide +kernel) (by decide) (ext 5 z)
  · exact bound Seven.data Seven.range (noFit_use usable Seven.used) hG e (by norm_num) (by decide +kernel) (by decide) (ext 7 z)

end Heesch
