import FourColorGeometry.F7Low.S5
import FourColorGeometry.F7Low.S6
import FourColorGeometry.F7Low.S7

/-! # Hubs 5, 6, 7 of the heptagon family from this folder's own certificates

No hypothesis and no port certificate list: reducibility comes from `F7Low.S5`, `S6`, `S7`. -/

namespace FourColor.F7Low
open Hypermap

/-- **F7 at hub degree 5 does not embed in a minimal counter-example.** -/
theorem not_embed_f7_hub5 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap f7Low5).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap f7Low5).map Gm h {z | (cfmap f7Low5).map.Kernel (cfring f7Low5) z}) : False :=
  not_embed_cfg f7Low5 cp5 ar5 r5 S5.cred hmin hpre
/-- **F7 at hub degree 6 does not embed in a minimal counter-example.** -/
theorem not_embed_f7_hub6 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap f7Low6).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap f7Low6).map Gm h {z | (cfmap f7Low6).map.Kernel (cfring f7Low6) z}) : False :=
  not_embed_cfg f7Low6 cp6 ar6 r6 S6.cred hmin hpre
/-- **F7 at hub degree 7 does not embed in a minimal counter-example.** -/
theorem not_embed_f7_hub7 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap f7Low7).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap f7Low7).map Gm h {z | (cfmap f7Low7).map.Kernel (cfring f7Low7) z}) : False :=
  not_embed_cfg f7Low7 cp7 ar7 r7 S7.cred hmin hpre

end FourColor.F7Low

