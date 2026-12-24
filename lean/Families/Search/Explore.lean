module

public import Search.Plan

public section

/-!
# Looking for a contraction

`explore` tries the sets of merged pairs inside a piece and lists those for which every coloring of a short member can be repaired by
Kempe chains, with the number of rounds this takes. It is a tool for adding a family; no proof uses it.
-/

namespace Search
namespace Frame

/-- the frame with some more pairs of faces merged -/
def merge (F : Frame) (qs : List (Nat × Nat)) : Frame :=
  let rel := qs.foldl (fun r (x, y) => (r.modify x (·.set! y 2)).modify y (·.set! x 2)) F.rel
  let on := fun x y => qs.contains (x, y) || qs.contains (y, x)
  let r0 := F.l + 4; let hub := F.l + 9
  let joined := on r0 hub || (List.range F.rel.size).any fun z => on r0 z && on z hub
  { F with rel, pres := if F.a == 1 && joined then F.pres.filter fun v => v[F.J]! == v[0]! else F.pres }

/-- a quick test that rules out most illegal contractions: merged pairs form a forest, no triangle holds two of them, ring faces are its
leaves, and no way through it has more than four edges (the legs of the hub count as two) -/
def mayMerge (F : Frame) (tris : List (Nat × Nat × Nat)) (qs : List (Nat × Nat)) : Bool := Id.run do
  let on := fun x y => qs.contains (x, y) || qs.contains (y, x)
  if tris.any fun (x, y, z) => (on x y && on y z) || (on y z && on z x) || (on z x && on x y) then return false
  let hub := F.l + 9
  let nb := fun x => qs.filterMap fun (a, b) => if a == x then some b else if b == x then some a else none
  let vs := (qs.flatMap fun (a, b) => [a, b]).eraseDups
  if vs.any fun x => x ≤ F.l + 5 && (nb x).length > 1 then return false
  -- longest way from `x`, none if there is a cycle
  let rec deep (fuel : Nat) (p x : Nat) : Nat := match fuel with
    | 0 => 99
    | f + 1 => ((nb x).filter (· != p)).foldl (fun m y => max m (deep f x y + 1)) (if x == hub then 2 else 0)
  return vs.all fun x => deep 8 1000 x ≤ 4

end Frame

def subsets : Nat → List (Nat × Nat) → List (List (Nat × Nat))
  | 0, _ => [[]]
  | _, [] => [[]]
  | k + 1, x :: xs => subsets (k + 1) xs ++ (subsets k xs).map (x :: ·)

/-- all sets of at most `k` pairs from `pairs` that repair every coloring of the member of ring size `size` within `depth` rounds:
rounds, number of open classes, the pairs -/
def explore (F : Frame) (tris : List (Nat × Nat × Nat)) (pairs : List (Nat × Nat)) (k size depth : Nat) (log : String → IO Unit) :
    IO (Array (Nat × Nat × List (Nat × Nat))) := do
  let G := forget F.ext
  let H ← hintAt F G size
  let sets := ((subsets k pairs).filter (F.mayMerge tris)).toArray
  log s!"{sets.size} sets of pairs to try"
  let rs ← parMap workers sets fun q =>
    let F' := F.merge q
    let goals := F'.goals.filter fun k => !inside F.form G k
    (goals.foldl (fun m k => if m > depth then m else max m (H.cls F.hd k)) 0, goals.size, q)
  return (rs.filter (·.1 ≤ depth)).qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)

end Search
