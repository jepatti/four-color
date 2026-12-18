import FourColor.CfMap

/-!
# Five small configurations, described from scratch

Each configuration is a triangulated disc (the kernel) whose vertices have
degree 5 or 6, surrounded by its ring.  The construction programs were found
by a search from the descriptions below.
`kernelArities` replays a program and lists the degrees of the vertices it
closes, so the statements `*_shape` record, checked by the kernel, which
configuration each program builds.

* `cfA` — four 5s forming two triangles that share an edge (Birkhoff's diamond); ring 6.
* `cfB` — the same diamond with a 6 at one end of the shared edge; ring 7.
* `cfC` — the diamond with 6s at both ends of the shared edge; ring 8; C-reducible
  with a contract of four kernel–ring edges.
* `cfD` — a 6 with four consecutive neighbors of degrees 5, 6, 6, 5 (three triangles); ring 9.
* `cfE` — a 6 whose six neighbors are one 5 and five 6s; ring 11.
-/

namespace FourColor.WinnMayer

/-- Ring arities and closed (kernel) arities while a program runs (right to left). -/
def stepAr : CpStep → List ℕ × List ℕ → List ℕ × List ℕ
  | .R n, (l, k) => (l.rotate n, k)
  | .Y, (a :: b :: t, k) => ((a + 1) :: 2 :: (b + 1) :: t, k)
  | .H, (a :: b :: c :: t, k) => ((a + 1) :: 3 :: (c + 1) :: t, (b + 1) :: k)
  | _, x => x

def trackAr : CProg → List ℕ × List ℕ
  | [] => ([1, 1], [])
  | s :: cp => stepAr s (trackAr cp)

/-- Degrees of the kernel vertices, sorted. -/
def kernelArities (cp : CProg) : List ℕ := ((trackAr cp).2).insertionSort (· ≤ ·)

def cfA : Config := ⟨false, [0],
  [.H, .R 5, .H, .R 2, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y]⟩
def cfB : Config := ⟨false, [0],
  [.H, .R 6, .H, .R 2, .H, .R 1, .H, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y]⟩
def cfC : Config := ⟨false, [3, 6, 9, 14],
  [.H, .R 7, .H, .R 2, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y]⟩
def cfD : Config := ⟨false, [0],
  [.H, .R 8, .H, .R 2, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y, .Y]⟩
def cfE : Config := ⟨false, [0],
  [.H, .R 1, .H, .R 9, .H, .R 1, .H, .R 2, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y,
    .R 2, .Y, .Y, .R 1, .Y, .Y, .Y, .Y]⟩

theorem cfA_shape : kernelArities cfA.prog = [5, 5, 5, 5] ∧ cprsize cfA.prog = 6 := by decide +kernel
theorem cfB_shape : kernelArities cfB.prog = [5, 5, 5, 6] ∧ cprsize cfB.prog = 7 := by decide +kernel
theorem cfC_shape : kernelArities cfC.prog = [5, 5, 6, 6] ∧ cprsize cfC.prog = 8 := by decide +kernel
theorem cfD_shape : kernelArities cfD.prog = [5, 5, 6, 6, 6] ∧ cprsize cfD.prog = 9 := by decide +kernel
theorem cfE_shape : kernelArities cfE.prog = [5, 6, 6, 6, 6, 6, 6] ∧ cprsize cfE.prog = 11 := by decide +kernel

/-- The configurations this proof uses. -/
def freeConfigs : List Config := [cfA, cfB, cfC, cfD, cfE]

end FourColor.WinnMayer
