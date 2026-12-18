import FourColor.LiteralDef
import FourColor.Kept

/-!
# The quiz tree of the kept configurations

The literal is computed by Lean (`literal_def`) while this file elaborates, and is checked
against `quizTreeOf keptQuizzes` by the kernel.
-/

namespace FourColor

set_option maxRecDepth 100000

-- The quiz tree of the kept configurations, as a literal.
literal_def keptQuizTree : QuizTree := quizTreeOf keptQuizzes

theorem keptQuizTree_eq : keptQuizTree = quizTreeOf keptQuizzes := by
  decide +kernel

theorem keptQuizTree_eq_cf : keptQuizTree = cfquizTree keptConfigs := by
  rw [keptQuizTree_eq, cfquizTree_eq, keptQuizzes_eq]

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D}

/-- If the kept tree fits at a dart, one of the kept configurations is found
there, in the map or in its mirror. -/
theorem fit_keptQuizTree (hp : G.Plain) (hc : G.Cubic) (x : D)
    (h : G.Fit x keptQuizTree) :
    ∃ cf ∈ keptConfigs, (cfquiz cf).IsQuizR ∧
      ((∃ y, G.Fitqz y (cfquiz cf)) ∨ ∃ y, G.mirror.Fitqz y (cfquiz cf)) :=
  fit_cfquizTree hp hc x keptConfigs (keptQuizTree_eq_cf ▸ h)

end Hypermap

/-- The reducibility test the presentation scripts run, on the kept tree. -/
def theRedpart : Part → Bool := redpart keptQuizTree

end FourColor
