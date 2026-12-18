/-
Controls for the light-structure theorems on the dodecahedron (every node has weight 15):
the light triangle applies, and the bound cannot be lowered below 15.
-/
import FourColorGeometry.LightTriangle
import FourColorGeometry.Dodeca

namespace FourColor
namespace Dodeca

theorem light_triangle_instance : ∃ x : Fin 60,
    map.arity x + map.arity (map.edge x) + map.arity (map.edge (map.face x)) ≤ 18 :=
  Hypermap.light_triangle ok.1 ok.2

/-- Control: no node of the dodecahedron has weight 14 or less. -/
theorem no_light14 : ¬ ∃ x : Fin 60,
    map.arity x + map.arity (map.edge x) + map.arity (map.edge (map.face x)) ≤ 14 := by
  rintro ⟨x, h⟩
  rw [arity_eq, arity_eq, arity_eq] at h
  omega

end Dodeca
end FourColor

#print axioms FourColor.Dodeca.no_light14
#print axioms FourColor.Dodeca.light_triangle_instance
