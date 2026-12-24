import Lemmas
import FanCStar
import Wheels
import WinnMayer
import Heesch
import Thomassen

/-! Every check here must fail: each is a check of the proofs with one thing changed. -/

set_option maxRecDepth 1000000
open Fam Traces

/-! the Triad's open set without its last row is not closed -/
example : tableOK (fun t => wtTable.dropLast.any fun r => decide (r.1 = t)) wtTable.dropLast = true := by decide +kernel

/-! the Triad has 84 ring colorings that extend, not 83 -/
example : ((words 6).filter triadB).length = 83 := by decide +kernel

/-! a ring coloring of the Pentagon with all four colors does not extend -/
example : pentB [.c1, .c3, .c1, .c2, .c1] = true := by decide

/-! faces 0 and 2 are the class of color 0 in the ring coloring 0 1 0 1 -/
example : classB 0 (vcs 0 [.c1, .c1, .c1, .c1]) [true, false, true, false] = false := by decide

/-! color sums that do not add up to 0 fit no word -/
example : fits [] [.c2, .c3, .c2] (grd none [.c2, .c3, .c2]) = true := by decide

/-! every face of the dodecahedron has five sides -/
example : ∃ x : Fin 60, Light.Dodeca.map.f^[5] x ≠ x := by decide

/-! the strategy of Theorem 4 with nothing to start from -/
example : certOK2 (cert7.mapIdx fun i s => if i = 0 then { s with P := [] } else s) = true := by decide +kernel

/-! the strategy of Theorem 4 without the replies on the left side -/
example : certOK2 (cert7.map fun s => { s with edges := s.edges.filter (·.1.2 < 1000) }) = true := by decide +kernel

/-! a 2-extension whose first new face does not touch the covered one -/
example : ∀ u v w x y : Color, u ≠ v → v ≠ w → u ≠ x → x ≠ y → v ≠ y → y ≠ w → r0 (u + v) (v + w) (u + x) (x + y) (y + w) = true := by decide

namespace FanCStar

/-! the closed list without its first item -/
example : chkRange certS.tail 0 10 = true := by decide +kernel

/-- a smaller language: a covered pentagon takes a color that none of its four neighbors has -/
def vstepBad (q : St) (x : Color) : List (St × Bool) :=
  (vstep q x).filter fun p => match q, p.1 with
    | .C u v, .M g _ => decide (g ∉ [0, u, v, x])
    | .M g u, .M g' _ => decide (g' ∉ [0, g, u, x])
    | _, _ => true

def bfsBad : ℕ → List St → List St → List St
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | fuel + 1, seen, q :: fr =>
    let nxt := (allC.flatMap fun x => (vstepBad q x).map Prod.fst).foldl
      (fun (acc : List St × List St) q => if q ∈ acc.1 then acc else (acc.1 ++ [q], acc.2 ++ [q])) (seen, fr)
    bfsBad fuel nxt.1 nxt.2

def stsBad : List St := bfsBad 200 [.B .c1, .B .c2, .B .c3] [.B .c1, .B .c2, .B .c3]

def leafRelBad (d : Color) (seam : Bool) : ℕ :=
  (List.range stsBad.length).foldl (fun acc a =>
    (match stsBad[a]? with
      | some q => ((vstepBad q (vcol q + d)).filter fun p : St × Bool => p.2 == seam).map fun p : St × Bool => stsBad.idxOf p.1
      | none => []).foldl (fun acc b => acc ||| (1 <<< (64 * a + b))) acc) 0

def leafItemBad (seam : Bool) : Item :=
  mkItem ⟨true, if seam then 1 else 0, 1, leafRelBad .c1 seam, leafRelBad .c2 seam, leafRelBad .c3 seam⟩

run_cmd emitItems `FanCStar.certBad (satLoop 40 #[leafItemBad false, leafItemBad true, idItem] 0).toList

/-! some diagram has no coloring in the smaller language -/
example : rootsB certBad = true := by decide +kernel

end FanCStar

/-! an odd number of hexagons and nothing else: the automaton does not accept the last block after an even number of others -/
example : Wheels.endOK .six Wheels.Six.V 2 = true := by decide +kernel

/-! two hexagons between odd runs of pentagons: two pentagons cannot always be colored if the colors on both sides are the same -/
open Fam in
example : ∀ y a d : Color, y ≠ .c0 → a ≠ .c0 → d ≠ .c0 → ∃ u v : Color, u ≠ .c0 ∧ u ≠ a ∧ u ≠ y ∧ v ≠ .c0 ∧ v ≠ u ∧ v ≠ y ∧ v ≠ d := by decide

/-! the names of the darts, begun at the wrong dart -/
example : Wheels.renames WinnMayer.c10 (Wheels.ofSizes (List.replicate 6 6)).conf (Wheels.names WinnMayer.c10 (Wheels.ofSizes (List.replicate 6 6)).conf 0) = true := by
  decide +kernel

namespace WinnMayer

/-! Winn's lemma without the hexagon that has six hexagons around it -/
namespace NoTen
def few : List FCT.Dred.Conf := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
around_data 6 Around.free near few
end NoTen

/-! Mayer's theorem without the assumption that two faces with 7 sides do not touch -/
namespace Touch
abbrev ext := Around.limit 7 7
around_data 7 Mayer.Seven.tab ext cfgs
end Touch

end WinnMayer

/-! Heesch's theorem with hexagons -/
namespace Heesch.Hexagons
abbrev ext := Around.limit 5 7
around_data 5 Five.tab ext used
end Heesch.Hexagons

/-! Heesch's theorem without the last configuration of the table -/
namespace Heesch.Fewer
def few : List FCT.Dred.Conf := used.dropLast
around_data 7 Seven.tab Seven.ext few
end Heesch.Fewer

/-! the map of seven countries on the torus is not planar: Euler's count is 44, not 42 -/
set_option maxHeartbeats 0 in
open FCT FCT.Map FCT.Thom.Ctl FCT.Thom.Cn in
example : hw.Planar := by
  have h1 := components_reach hw 0 5 (by decide +kernel)
  have h2 := orbits_fix hw.e (jMin hw.e) (by decide +kernel)
  have h3 := orbits_fix hw.n (jMin hw.n) (by decide +kernel)
  have h4 := orbits_fix hw.f (jMin hw.f) hw_cF
  have c2 : (Finset.univ.filter fun x => hw.e^[jMin hw.e x] x = x).card = 21 := by decide +kernel
  have c3 : (Finset.univ.filter fun x => hw.n^[jMin hw.n x] x = x).card = 14 := by decide +kernel
  have c4 : (Finset.univ.filter fun x => hw.f^[jMin hw.f x] x = x).card = 7 := by decide +kernel
  unfold Map.Planar
  rw [h1, h2, h3, h4, c2, c3, c4, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! it has seven faces, not six -/
example : FCT.Thom.Ctl.hwR.card = 6 := by decide +kernel

/-! every corner of the octahedron has degree 4 -/
open FCT.Thom.Ctl in
example : ∀ z, oc.n (oc.n (oc.n z)) = z := by decide +kernel

/-! Franklin's wheel: five neighbors in a cycle, each left with the same two colors, cannot be colored, so the exchange is needed -/
example : ∃ w : Fin 5 → Fin 4, ∀ k, w k ≠ 0 ∧ w k ≠ 1 ∧ w k ≠ w (k + 1) := by decide +kernel
