import FourColorGeometry.TH3.W3Word
import FourColorGeometry.MW.MWRows
import FourColor.CfReducible

/-! # The wheel `6 5 6 5 5` (hub degree 5): by the port's reducibility check

`k = 1` of the family `6 5 6 5^(2k)`.  The port's own reducibility check (`checkReducible`, sound by
`check_reducible_valid`) accepts the wheel `mwProg (w3Mid 1) false` (faces `6 5 5 6 5`) with the one-edge
contract `[0]`; the kernel evaluates it. -/

namespace FourColor
namespace TH3

open Hypermap

/-- the wheel `6 5 6 5 5` with the one-edge contract `[0]` -/
def cfW3h5 : Config := ⟨false, [0], MW.mwProg (w3Mid 1) false⟩

set_option maxRecDepth 100000 in
theorem chk_w3h5 : checkReducible cfW3h5 = true := by decide +kernel

/-- **A pentagon whose neighbors are, in cyclic order, a hexagon, a pentagon, a hexagon and two pentagons
does not embed in a minimal counter-example.** -/
theorem not_embed_656_hub5
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfW3h5).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfW3h5).map Gm h
      {z | (cfmap cfW3h5).map.Kernel (cfring cfW3h5) z}) : False :=
  not_embed_reducible (MW.embeddable_mw (w3Mid_ne 1)) hmin hpre (check_reducible_valid chk_w3h5)

end TH3
end FourColor

