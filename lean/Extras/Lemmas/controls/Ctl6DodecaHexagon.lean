import FourColorGeometry.Dodeca
namespace FourColor.Dodeca
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- The dodecahedron has a face that is not a pentagon.
set_option maxRecDepth 100000 in
theorem ctl_face : ∃ x : Fin 60, map.face^[5] x ≠ x := by decide
