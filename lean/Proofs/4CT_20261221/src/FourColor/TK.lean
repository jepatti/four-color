import FourColor.Present7Defs
import FourColor.Present8Defs
import FourColor.Present9Defs
namespace FourColor
def cfK0 : Config := ⟨false, [], [.H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK0 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK0, false)]))
def cfK1 : Config := ⟨false, [], [.R 1, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK1 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK1, false)]))
def cfK2 : Config := ⟨false, [], [.R 2, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK2 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK2, false)]))
def cfK3 : Config := ⟨false, [], [.R 3, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK3 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK3, false)]))
def cfK4 : Config := ⟨false, [], [.R 4, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK4 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK4, false)]))
def cfK5 : Config := ⟨false, [], [.R 5, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK5 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK5, false)]))
def cfK6 : Config := ⟨false, [], [.R 6, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK6 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK6, false)]))
def cfK7 : Config := ⟨false, [], [.R 7, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK7 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK7, false)]))
def cfK8 : Config := ⟨false, [], [.R 8, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK8 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK8, false)]))
def cfK9 : Config := ⟨false, [], [.R 9, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK9 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK9, false)]))
def cfK10 : Config := ⟨false, [], [.R 10, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK10 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK10, false)]))
def cfK11 : Config := ⟨false, [], [.R 11, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK11 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK11, false)]))
def cfK12 : Config := ⟨false, [], [.R 12, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .H, .R 10, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩
def theRedpartK12 : Part → Bool := redpart (quizTreeOf (keptQuizzes.dropLast ++ [(cfquiz cfK12, false)]))
end FourColor
