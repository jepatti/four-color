import FourColorGeometry.StromquistPort
namespace FourColor.StromquistPort
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- without the v0–x edge, the five edges of a 2-extension no longer force the relation r0
theorem ctl_r0 : ∀ G2 G1 G0 Gr Gv : Color, G2 + Gv ≠ 0 → Gv + Gr ≠ 0 → G1 ≠ G2 → G1 ≠ G0 →
    G0 ≠ Gr → G1 ≠ Gv →
    Stromquist.r0 (G2 + Gv) (Gv + Gr) (G2 + G1) (G1 + G0) (G0 + Gr) = true := by decide
