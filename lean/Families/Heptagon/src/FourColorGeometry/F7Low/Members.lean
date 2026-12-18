import FourColor.CfReducible
import FourColor.Embed
import FourColorGeometry.Fan.RingArity
/-! # The heptagon family F7 at hub degrees 5, 6, 7

`f7Low5`, `f7Low6`, `f7Low7` are the F7 members with hub degree 5, 6, 7, written out as configuration programs.
Each comes with a one-edge contract (the first kernel edge, `[0]`), chosen by trying one-edge contracts in index
order. This file proves the facts the embedding argument needs (program well-formed, ring arities, radius 2) and turns
"C-reducible" into "does not embed in a minimal counter-example". The reducibility itself is proved by this folder's
own bulk certificates (`F7Low.S5`, `S6`, `S7`); nothing here uses the port's configuration list. The match with
RSST configurations 24, 27, 113 is an optional cross-reference (`F7Low.RSST`), not imported by the proof. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace FourColor.F7Low
open Hypermap

theorem not_embed_cfg (cf : Config) (hcp : ConfigProg cf.prog)
    (har : ∀ a ∈ ringAr cf.prog, 3 ≤ a ∧ a ≤ 6) (hr2 : cpradius2 cf.prog (cpksize cf.prog) = true)
    (hred : CfReducible cf)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) : False := by
  have hemb : (cfmap cf).map.Embeddable (cfring cf) := by
    obtain ⟨s, c, p⟩ := cf
    exact embeddable_of_ringAr hcp har hr2
  exact FourColor.Hypermap.not_embed_reducible hemb hmin hpre hred

/-- F7 at hub degree 5. -/
def f7Low5 : Config :=
  ⟨false, [0], [.H, .R 2, .H, .R 7, .Y, .R 5, .H, .R 1, .Y, .R 5, .H, .R 5, .H, .R 5, .Y, .R 3, .Y, .Y, .Y]⟩
/-- F7 at hub degree 6. -/
def f7Low6 : Config :=
  ⟨false, [0], [.H, .R 2, .H, .R 8, .Y, .R 6, .H, .R 1, .Y, .R 4, .H, .R 6, .Y, .R 3, .H, .R 1, .Y, .R 4, .H, .R 1,
    .Y, .R 3, .Y, .R 1, .Y]⟩
/-- F7 at hub degree 7. -/
def f7Low7 : Config :=
  ⟨false, [0], [.H, .R 8, .H, .R 1, .Y, .R 3, .H, .R 8, .Y, .R 5, .H, .R 1, .Y, .R 4, .H, .R 6, .Y, .R 3, .H, .R 5,
    .H, .R 5, .Y, .R 3, .Y, .Y, .Y]⟩

theorem cp5 : ConfigProg f7Low5.prog := ConfigProg.of_cfquiz (by decide +kernel)
theorem cp6 : ConfigProg f7Low6.prog := ConfigProg.of_cfquiz (by decide +kernel)
theorem cp7 : ConfigProg f7Low7.prog := ConfigProg.of_cfquiz (by decide +kernel)
theorem ar5 : ∀ a ∈ ringAr f7Low5.prog, 3 ≤ a ∧ a ≤ 6 := by decide +kernel
theorem ar6 : ∀ a ∈ ringAr f7Low6.prog, 3 ≤ a ∧ a ≤ 6 := by decide +kernel
theorem ar7 : ∀ a ∈ ringAr f7Low7.prog, 3 ≤ a ∧ a ≤ 6 := by decide +kernel
theorem r5 : cpradius2 f7Low5.prog (cpksize f7Low5.prog) = true := by decide +kernel
theorem r6 : cpradius2 f7Low6.prog (cpksize f7Low6.prog) = true := by decide +kernel
theorem r7 : cpradius2 f7Low7.prog (cpksize f7Low7.prog) = true := by decide +kernel
theorem hub5 : cpksize f7Low5.prog = 5 := by decide +kernel
theorem hub6 : cpksize f7Low6.prog = 6 := by decide +kernel
theorem hub7 : cpksize f7Low7.prog = 7 := by decide +kernel
end FourColor.F7Low
namespace FourColor.F7Low
/-- ring sizes n + 3, as for every F7 member (`cprsize (f7Prog j) = j + 11`, hub `j + 8`). -/
theorem ring_sizes : cprsize f7Low5.prog = 8 ∧ cprsize f7Low6.prog = 9 ∧ cprsize f7Low7.prog = 10 := by decide +kernel
end FourColor.F7Low
