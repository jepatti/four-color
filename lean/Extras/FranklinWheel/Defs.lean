module

public import FCT.Map

@[expose] public section

/-!
# Franklin's wheel: the statement layer

A **Franklin wheel** with hub size `n ≥ 5` is a face (the *hub*) with `n` sides, surrounded by
`n` faces (the *wheel*) of which the first `n - 2` are hexagons and the last two are adjacent
pentagons. In the dual triangulation: a vertex of degree `n` whose neighbors have degrees
`6, …, 6, 5, 5` in cyclic order (Robertson–Sanders–Seymour–Thomas configurations 8, 19, 100
are `n = 5, 6, 7`).

Darts. Let `x` be a dart of the hub. Its sides are `f^i x` (`i < n`); the wheel face across side
`i` is the face of `wd x i = e (f^i x)`. Side `j` of wheel face `i` is the dart `f^j (wd x i)`
and the face across it is the face of `side x i j = e (f^j (wd x i))`. Side `0` faces the hub,
side `1` faces wheel face `i - 1` and the last side faces wheel face `i + 1`; the other sides face
the **ring**. Ring face `p` (`p < 2n - 2`, in cyclic order round the wheel) is `rfc x n p`:
for a hexagon `i < n - 2`, positions `2i` and `2i + 1` are its sides `3` and `4` (the middle
ring face and the corner it shares with wheel face `i + 1`); the pentagons `n - 2` and `n - 1`
give positions `2n - 4` and `2n - 3`, their side `3`.

A **clean appearance** asks that the nodes round the wheel have three darts, the hub, the `n`
wheel faces and the `2n - 2` ring faces are `3n - 1` different faces, and two ring faces share an
edge only when they are next to each other in the ring. In a minimal counterexample every
Franklin wheel appears cleanly (`FranklinShape.toAt`, from Birkhoff's short-ring facts).
-/

namespace FCT

open Equiv

universe u

namespace Map

variable {D : Type u} (G : Map D)

/-- Number of sides of wheel face `i` in a Franklin wheel with hub size `n`. -/
def wsize (n i : ℕ) : ℕ := if i + 2 < n then 6 else 5

/-- The first dart of wheel face `i`: across side `i` of the hub. -/
def wd (x : D) (i : ℕ) : D := G.e ((⇑G.f)^[i] x)

/-- The dart across side `j` of wheel face `i`. -/
def side (x : D) (i j : ℕ) : D := G.e ((⇑G.f)^[j] (G.wd x i))

/-- Ring face number `p` (in cyclic order) of the wheel with hub size `n`. -/
def rfc (x : D) (n p : ℕ) : D :=
  if p < 2 * (n - 2) then G.side x (p / 2) (3 + p % 2) else G.side x (n - 2 + (p - 2 * (n - 2))) 3

/-- Two darts lie on the same face. -/
def SameFace (u v : D) : Prop := G.f.SameCycle u v

/-- The faces of `u` and `v` share an edge. -/
def Adj (u v : D) : Prop := ∃ z, G.SameFace u z ∧ G.SameFace v (G.e z)

/-- The regions of the wheel and its ring as `3n - 1` darts: `0` is the hub, `1 + i` is wheel
face `i`, `1 + n + p` is ring face `p`. -/
def region (x : D) (n k : ℕ) : D :=
  if k = 0 then x else if k ≤ n then G.wd x (k - 1) else G.rfc x n (k - 1 - n)

/-- **A Franklin wheel** with hub size `n` at the hub dart `x`: the hub has `n` sides and wheel
face `i` has `wsize n i` sides (hexagons, then two pentagons). -/
structure FranklinWheel (x : D) (n : ℕ) : Prop where
  five_le : 5 ≤ n
  hub_size : G.faceSize x = n
  wheel_size : ∀ i < n, G.faceSize (G.wd x i) = wsize n i

/-- A Franklin wheel whose nodes round the wheel have three darts. -/
structure FranklinShape (x : D) (n : ℕ) : Prop extends G.FranklinWheel x n where
  cubic : ∀ i < n, ∀ j < wsize n i, Function.minimalPeriod G.n ((⇑G.f)^[j] (G.wd x i)) = 3

/-- **Clean appearance**: the hub, the `n` wheel faces and the `2n - 2` ring faces are
`3n - 1` different faces, and two ring faces share an edge only when they are next to each other
in the ring. -/
structure FranklinAt (x : D) (n : ℕ) : Prop extends G.FranklinShape x n where
  distinct : ∀ k < 3 * n - 1, ∀ l < 3 * n - 1, G.SameFace (G.region x n k) (G.region x n l) → k = l
  ring_induced : ∀ p < 2 * n - 2, ∀ q < 2 * n - 2, G.Adj (G.rfc x n p) (G.rfc x n q) →
    q = (p + 1) % (2 * n - 2) ∨ p = (q + 1) % (2 * n - 2)

end Map

end FCT
