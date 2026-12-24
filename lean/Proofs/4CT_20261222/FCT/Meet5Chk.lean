module

public import FCT.Meet5

@[expose] public section

/-! Per-vector facts for ring size 5, checked by the kernel over all 1024 color vectors. -/

namespace FCT.M5

open FCT.Dred

def inv5 (v : List ℕ) (x : ℕ) : ℕ := get (firstOcc [] (v ++ [0, 1, 2, 3])) x

def checkV (v : List ℕ) : Bool :=
  decide (cls v < 10) && rep (cls v) == canonOf v &&
  ((List.range 4).all fun x => decide (relab v x < 4)) &&
  ((List.range 4).all fun x => (List.range 4).all fun y => !(relab v x == relab v y) || x == y) &&
  (canonOf v).map (inv5 v) == v &&
  ((List.range 4).all fun x => decide (inv5 v x < 4)) &&
  ((List.range 4).all fun x => (List.range 4).all fun y => !(inv5 v x == inv5 v y) || x == y) &&
  ((List.range 5).all fun s => treeB s (canonOf v) == treeB s v) && pentB (canonOf v) == pentB v

theorem checkAll : (allV.all fun v => !proper5 v || checkV v) = true := by decide +kernel

end FCT.M5
