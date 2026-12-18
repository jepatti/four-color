import FourColorGeometry.FanCStarGen

/-!
# Negative control for the n−4 fan certificate

Same generator and root check, run on a strictly smaller language: every absorbed five must take
a color not already among its four neighbors (`vstepBad`).  This set is not C*-complete, and
the check says so: after 40 saturation steps the items (each the exact value of a diagram tree)
include a root loop without a fixed point, i.e. a diagram the smaller set misses
(`controls/Ctl1SmallerLanguage.lean`).
-/

namespace FourColor
namespace FanCStar

open Color

def vstepBad (q : St) (x : Color) : List (St × Bool) :=
  (vstep q x).filter fun p => match q, p.1 with
    | .C u0 u1, .M g2 _ => decide (g2 ∉ [0, u0, u1, x])
    | .M g u, .M g2 _ => decide (g2 ∉ [0, g, u, x])
    | _, _ => true

def bfsBad : ℕ → List St → List St → List St
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | fuel + 1, seen, q :: fr =>
    let nxt := (allC.flatMap (fun x => (vstepBad q x).map Prod.fst)).foldl
      (fun (acc : List St × List St) q2 => if q2 ∈ acc.1 then acc else (acc.1 ++ [q2], acc.2 ++ [q2]))
      (seen, fr)
    bfsBad fuel nxt.1 nxt.2

def stsBad : List St := bfsBad 200 [.B c1, .B c2, .B c3] [.B c1, .B c2, .B c3]

def leafRelBad (d : Color) (seam : Bool) : ℕ :=
  (List.range stsBad.length).foldl (fun acc a =>
    (match stsBad[a]? with
      | some q => ((vstepBad q (vcol q + d)).filter (fun p : St × Bool => p.2 == seam)).map
          (fun p : St × Bool => stsBad.idxOf p.1)
      | none => []).foldl (fun acc b => acc ||| (1 <<< (64 * a + b))) acc) 0

def leafItemBad (seam : Bool) : Item :=
  mkItem ⟨true, if seam then 1 else 0, 1, leafRelBad c1 seam, leafRelBad c2 seam, leafRelBad c3 seam⟩

def genBad : List Item :=
  (satLoop 40 #[leafItemBad false, leafItemBad true, idItem] 0).toList

open Lean Elab Command in
elab "fan_ctl_def" : command => emitItems `FourColor.FanCStar.certBad genBad

end FanCStar
end FourColor
