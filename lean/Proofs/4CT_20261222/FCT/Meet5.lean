module

public import FCT.RingFacts

@[expose] public section

/-!
# Ring size 5: two Kempe-closed trace sets with tree and pentagon colorings meet

Proper colorings of a 5-ring fall into 10 classes up to renaming colors. A Kempe-closed,
permutation-closed set is a union of classes; `kcB` is the Kempe condition on a class mask,
from the admissible chain partitions of each class representative. The kernel checks that any
two masks passing `kcB` and holding a vector of each tree type and a 3-color vector meet.
-/

namespace FCT.M5

open FCT.Dred

def proper5 (v : List ℕ) : Bool := (List.range 5).all fun i => get v i != get v ((i + 1) % 5)
def canonOf (v : List ℕ) : List ℕ := v.map (relab v)
def allV : List (List ℕ) :=
  (List.range 1024).map fun x => [x % 4, x / 4 % 4, x / 16 % 4, x / 64 % 4, x / 256 % 4]

def reps : List (List ℕ) := [[0, 1, 2, 0, 1], [0, 1, 0, 2, 1], [0, 1, 2, 3, 1], [0, 1, 2, 0, 2],
  [0, 1, 0, 1, 2], [0, 1, 2, 1, 2], [0, 1, 2, 3, 2], [0, 1, 2, 0, 3], [0, 1, 2, 1, 3],
  [0, 1, 0, 2, 3]]

def rep (i : ℕ) : List ℕ := reps.getD i []
def cls (v : List ℕ) : ℕ := reps.idxOf (canonOf v)
def bitOf (v : List ℕ) : ℕ := 1 <<< cls v

/-- Partitions of `0..4` by the least element of each block (`r i ≤ i`). -/
def rlists : List (List ℕ) :=
  (List.range 120).map fun x => [0, x % 2, x / 2 % 3, x / 6 % 4, x / 24 % 5]

def same (r : List ℕ) (i j : ℕ) : Bool := get r i == get r j

/-- The increasing quadruples of `0..4`. -/
def quads : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 3, 4), (1, 2, 3, 4)]

def admB (v : List ℕ) (c : ℕ) (r : List ℕ) : Bool :=
  ((List.range 4).all fun i => !(get v (i + 1) ^^^ get v i == c) || same r (i + 1) i) &&
  (!(get v 0 ^^^ get v 4 == c) || same r 0 4) &&
  ((List.range 5).all fun i => (List.range 5).all fun j =>
    !same r i j || (get v i ^^^ get v j == 0 || get v i ^^^ get v j == c)) &&
  (quads.all fun q => !(same r q.1 q.2.2.1 && same r q.2.1 q.2.2.2) || same r q.1 q.2.1)

def okS (r : List ℕ) (S : ℕ) : Bool :=
  (List.range 5).all fun i => (List.range 5).all fun j => !same r i j || (S.testBit i == S.testBit j)

def flip5 (v : List ℕ) (c S : ℕ) : List ℕ := flipL v c (fun i => S.testBit i)

def maskR (v : List ℕ) (c : ℕ) (r : List ℕ) : ℕ :=
  ((List.range 32).filter (okS r)).foldl (fun acc S => acc ||| bitOf (flip5 v c S)) 0

def clausesC (v : List ℕ) (c : ℕ) : List ℕ := (rlists.filter (admB v c)).map (maskR v c)

def tabC : List (List ℕ) :=
  (List.range 30).map fun x => clausesC (rep (x / 3)) (x % 3 + 1)

/-- The clause table, checked against `tabC` by the kernel. -/
def tab : List (List ℕ) :=
  [[1, 1], [3, 129, 129, 643, 129, 643], [5, 5, 9, 77, 9, 77, 9, 77, 77], [2, 2, 2],
  [3, 514, 514, 643, 514, 643], [6, 18, 18, 278], [4, 4], [6, 260, 260, 278],
  [5, 5, 68, 77, 68, 77, 68, 77, 77],
  [136, 40, 40, 424, 136, 40, 424, 40, 136, 136, 424, 424, 136, 136, 424, 424, 424, 424], [8],
  [72, 72, 9, 77, 9, 77, 9, 77, 77], [16, 16, 16, 16], [48, 528, 528, 624], [272, 18, 18, 278],
  [288, 40, 40, 424, 288, 40, 424, 40, 288, 288, 424, 424, 288, 288, 424, 424, 424, 424],
  [48, 96, 96, 624], [32], [64, 64], [576, 96, 96, 624], [72, 72, 68, 77, 68, 77, 68, 77, 77],
  [136, 384, 384, 424, 136, 384, 424, 384, 136, 136, 424, 424, 136, 136, 424, 424, 424, 424],
  [640, 129, 129, 643, 129, 643], [128],
  [288, 384, 384, 424, 288, 384, 424, 384, 288, 288, 424, 424, 288, 288, 424, 424, 424, 424],
  [272, 260, 260, 278], [256], [512, 512, 512], [640, 514, 514, 643, 514, 643], [576, 528, 528, 624]]

def kcB (m : ℕ) : Bool :=
  (List.range 30).all fun x => !m.testBit (x / 3) || (tab.getD x []).any fun M => M &&& m == M

def treeB (s : ℕ) (v : List ℕ) : Bool :=
  get v s != get v ((s + 2) % 5) && get v s != get v ((s + 3) % 5)

def pentB (v : List ℕ) : Bool := (List.range 4).any fun c => (List.range 5).all fun i => get v i != c

def typesB (m : ℕ) : Bool :=
  ((List.range 5).all fun s => (List.range 10).any fun i => m.testBit i && treeB s (rep i)) &&
  (List.range 10).any fun i => m.testBit i && pentB (rep i)

def validB (m : ℕ) : Bool := kcB m && typesB m

end FCT.M5
