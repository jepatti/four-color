import FourColorGeometry.H6.H6Prog
import FourColorGeometry.Fan.KerArity

/-! # Fixed-size test of the arity-aware Lemma B: H6 with hub 7 and hub 9, contract O1

The no-long-lift condition `NoLongLiftB₅X` holds for contract O1 with the hexagon exempt, and
the hexagon is a kernel face with six sides, so `not_embed_reducible_liftB₅X` applies. The plain
`liftCheckB5` is false on both (see controls.lean). -/

namespace FourColor
open Hypermap

def cfH6o7 : Config := ⟨false, [0, 4, 10, 15, 18, 22, 26], h6Prog 0⟩
def cfH6o9 : Config := ⟨false, [0, 6, 10, 11, 18, 23, 26, 30, 34], h6Prog 2⟩

theorem h6o7_noLongLift :
    (cfmap cfH6o7).map.NoLongLiftB₅X (cfring cfH6o7) (cfcontract cfH6o7) (exemptAt (h6Prog 0) [15]) :=
  noLongLiftB5X_of_check (cf := cfH6o7) (h6Prog_isConfig 0)
    (rows := adjRows (h6Prog 0)) (M := nearMatrix5 9 16 (adjRows (h6Prog 0))) (by decide +kernel)

theorem h6o7_exempt : ∀ a, exemptAt (h6Prog 0) [15] a →
    (cfmap cfH6o7).map.Kernel (cfring cfH6o7) a ∧ (cfmap cfH6o7).map.arity a ≠ 5 :=
  exemptAt_ok (h6Prog_isConfig 0) (by decide)

theorem h6o9_noLongLift :
    (cfmap cfH6o9).map.NoLongLiftB₅X (cfring cfH6o9) (cfcontract cfH6o9) (exemptAt (h6Prog 2) [19]) :=
  noLongLiftB5X_of_check (cf := cfH6o9) (h6Prog_isConfig 2)
    (rows := adjRows (h6Prog 2)) (M := nearMatrix5 11 20 (adjRows (h6Prog 2))) (by decide +kernel)

theorem h6o9_exempt : ∀ a, exemptAt (h6Prog 2) [19] a →
    (cfmap cfH6o9).map.Kernel (cfring cfH6o9) a ∧ (cfmap cfH6o9).map.arity a ≠ 5 :=
  exemptAt_ok (h6Prog_isConfig 2) (by decide)

/-- control: without the exemption the check is false -/
theorem h6o7_plain_false :
    liftCheckB5 cfH6o7 (adjRows (h6Prog 0)) (nearMatrix5 9 16 (adjRows (h6Prog 0))) = false := by
  decide +kernel

end FourColor
