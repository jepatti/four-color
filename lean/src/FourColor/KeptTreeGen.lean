import FourColor.Kept

/-! Prints the literal quiz tree of the kept configurations (run with
`lake env lean FourColor/KeptTreeGen.lean > tree.txt`). -/

namespace FourColor
#eval IO.println (repr (quizTreeOf keptQuizzes))
end FourColor
