import Heesch.Red0
import Heesch.Red1
import Heesch.Red2
import Heesch.Red3
import Heesch.Red4
import Heesch.Red5
import Heesch.Red6
import Heesch.Red7

/-! Heesch's nineteen configurations are reducible, and so are the others of the table that the search uses. -/

namespace Heesch

def nineteen : List FCT.Dred.Conf := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18]

/-- **Heesch's nineteen configurations are reducible.** -/
theorem nineteen_reducible : ∀ C ∈ nineteen, FCT.Map.Reducible C := by
  simp only [nineteen, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨usable0.red, usable1.red, usable2.red, usable3.red, usable4.red, usable5.red, usable6.red, usable7.red, usable8.red, usable9.red,
    usable10.red, usable11.red, usable12.red, usable13.red, usable14.red, usable15.red, usable16.red, usable17.red, usable18.red⟩

/-- those that lie round a face of a map whose faces have 5 or 7 sides -/
def used : List FCT.Dred.Conf := [c0, c1, c2, c3, c4, c6, c7, c8, c12, c13, c15, c19, c20, c21, c22, c23, c24]
join_table used

end Heesch
