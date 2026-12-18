import FourColorGeometry.Sym.SparsePack
/-! Chunked `List.all` checks for big sparse certificates: data lists are balanced `++` trees of named chunks,
each chunk is checked in its own `decide`, and the pieces are joined with `all_app`. -/
namespace FourColor.Sym.Sparse

theorem all_app {α : Type} {f : α → Bool} {a b : List α} (ha : a.all f = true) (hb : b.all f = true) :
    (a ++ b).all f = true := by
  simp [List.all_append, ha, hb]

end FourColor.Sym.Sparse
