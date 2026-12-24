module

@[expose] public section

/-!
# Bulk ring-set operations (core Lean only)

Sets of ring words are `Nat` bitsets. A ring word of a ring of size `k = n + 1` is stored by its
difference digits `d₁ … dₙ ∈ {1,2,3}` (`dᵢ = vᵢ ⊕ vᵢ₋₁`), digit `q` (0-based) with code `dᵢ - 1`
at weight `3 ^ q` (*product coordinates*). For the Kempe step for color 1 the words are moved by a
fixed permutation network into *stacked coordinates*: block `j` (words with `j` digits `≠ 1`) is
laid out `y * C + r`, `r` the rank of the pattern of non-1 positions, `y` the bits "digit is 3" of
the non-1 digits in order, so toggling the `s`-th non-1 digit is one delta swap.

Every operation here is a composition of `land`, `lor`, `xor`, shifts and `dswap`, so the kernel
evaluates it with GMP arithmetic. Nothing here imports Mathlib, so that checking leaves stay small.
-/

namespace FCT.Bulk

/-- Delta swap: exchange bits `i` and `i + d` wherever bit `i` of `M` is set. -/
def dswap (S d M : Nat) : Nat :=
  let t := Nat.land (Nat.xor (Nat.shiftRight S d) S) M
  Nat.xor (Nat.xor S t) (Nat.shiftLeft t d)

/-- Apply a list of delta-swap stages in order. -/
def net : List (Nat × Nat) → Nat → Nat
  | [], S => S
  | p :: t, S => net t (dswap S p.1 p.2)

/-- `S` with the bits of `T` cleared. -/
def diff (S T : Nat) : Nat := Nat.xor S (Nat.land S T)

/-- `x` repeated `r` times with period `p` (binary doubling, structural in the fuel). -/
def repF (x p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, r =>
    if r = 0 then 0 else
    let h := repF x p f (r / 2)
    let hh := Nat.lor h (Nat.shiftLeft h (p * (r / 2)))
    if r % 2 = 1 then Nat.lor (Nat.shiftLeft hh p) x else hh

def rep (x p r : Nat) : Nat := repF x p 64 r

/-- `2 ^ w - 1`. -/
def ones (w : Nat) : Nat := Nat.shiftLeft 1 w - 1

/-! ### Product coordinates -/

/-- Words of length `n` whose digit `q` has code `c`. -/
def plane (n q c : Nat) : Nat :=
  rep (Nat.shiftLeft (ones (3 ^ q)) (c * 3 ^ q)) (3 ^ (q + 1)) (3 ^ (n - (q + 1)))

/-- Swap codes `a < b` in digit `q`, for all words. -/
def trq (n a b q S : Nat) : Nat := dswap S ((b - a) * 3 ^ q) (plane n q a)

/-- Swap codes `a < b` in every digit. -/
def trAll (n a b : Nat) : Nat → Nat → Nat
  | 0, S => S
  | q + 1, S => trAll n a b q (trq n a b q S)

/-- Closure under the six relabelings of `{1,2,3}`. -/
def clos (n S : Nat) : Nat :=
  let Y := Nat.lor S (trAll n 1 2 n S)
  Nat.lor (Nat.lor Y (trAll n 0 1 n Y)) (trAll n 0 2 n Y)

/-! ### Stacked coordinates -/

def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ch n k + ch n (k + 1)

/-- Offset of block `j`. -/
def off (n : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => off n j + ch n j * 2 ^ j

/-- Size of block `j`. -/
def bsize (n j : Nat) : Nat := ch n j * 2 ^ j

/-- Block `j` of `X`, shifted down to position 0. -/
def getBlk (n j X : Nat) : Nat := Nat.land (Nat.shiftRight X (off n j)) (ones (bsize n j))

/-- Bits (relative to the block start) whose `y` has bit `s - 1` clear. -/
def ymask (n j s : Nat) : Nat :=
  rep (ones (ch n j * 2 ^ (s - 1))) (ch n j * 2 ^ s) (2 ^ (j - s))

/-- Toggle the `s`-th non-1 digit (2 ↔ 3) of the words of block `j`; `s = j + 1` is the implicit
closing digit, which needs no storage change. -/
def tog (n j s S : Nat) : Nat :=
  match Nat.ble s j with
  | true => dswap S (ch n j * 2 ^ (s - 1)) (ymask n j s)
  | false => S

/-- Apply a generator (list of toggled edges). -/
def gapp (n j : Nat) : List Nat → Nat → Nat
  | [], S => S
  | s :: T, S => gapp n j T (tog n j s S)

/-- AND-saturation: the words all of whose images under the generated group lie in `X`. -/
def sat (n j : Nat) : List (List Nat) → Nat → Nat
  | [], S => S
  | T :: G, S => match Nat.beq S 0 with
    | true => 0
    | false => sat n j G (Nat.land S (gapp n j T S))

/-- Stay set of block `j`: union over the labelings. -/
def stay (n j : Nat) (X : Nat) : List (List (List Nat)) → Nat
  | [] => 0
  | G :: t => Nat.lor (sat n j G X) (stay n j X t)

/-- Half the number of non-1 cyclic digits in block `j`. -/
def mOf (j : Nat) : Nat := (j + 1) / 2

/-- Removed words of block `j` (stacked coordinates): in `X`, not in any stay set. -/
def remBlk (gt : Nat → List (List (List Nat))) (n j X : Nat) : Nat :=
  let Xb := getBlk n j X
  match Nat.beq Xb 0 with
  | true => 0
  | false => Nat.shiftLeft (diff Xb (stay n j Xb (gt (mOf j)))) (off n j)

def remAll (gt : Nat → List (List (List Nat))) (n X : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => Nat.lor (remAll gt n X j) (remBlk gt n (j + 1) X)

/-- One round: transport to stacked coordinates, Kempe step for color 1 in every block,
transport back, close under relabelings, remove. -/
def round (gt : Nat → List (List (List Nat))) (n : Nat) (B : List (Nat × Nat)) (L : Nat) : Nat :=
  let R := net B.reverse (remAll gt n (net B L) n)
  diff L (clos n R)

/-! ### Good set by gluing triangles (product coordinates over `W` slots) -/

namespace Glue

/-- Codes of digits: `d ↦ d - 1`. Pairs of distinct digits `(a, b)` with `a ⊕ b`. -/
def pairs : List (Nat × Nat) := [(1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)]

/-- Transport: the words of `S` with code `a` in slot `p` and code `b` in slot `q` get codes `a'`
and `b'` there. -/
def gmv (W p a q b a' b' S : Nat) : Nat :=
  Nat.shiftLeft
    (Nat.shiftRight (Nat.land (Nat.land S (plane W p a)) (plane W q b)) (a * 3 ^ p + b * 3 ^ q))
    (a' * 3 ^ p + b' * 3 ^ q)

/-- Transport in one slot. -/
def gmv1 (W p a a' S : Nat) : Nat :=
  Nat.shiftLeft (Nat.shiftRight (Nat.land S (plane W p a)) (a * 3 ^ p)) (a' * 3 ^ p)

/-- Y step: the boundary edge in slot `p` (digit `d`) is replaced by two edges, digits `d'` in slot
`p` and `d ⊕ d'` in the dead slot `p2`. -/
def stepY (W p p2 S : Nat) : Nat :=
  pairs.foldl (fun acc ab =>
    Nat.lor acc (gmv W p (ab.1 - 1) p2 0 (ab.2 - 1) ((ab.1 ^^^ ab.2) - 1) S)) 0

/-- H step: the consecutive edges in slots `p`, `p2` (distinct digits) merge into one edge with
digit their xor in slot `p`; slot `p2` becomes dead. -/
def stepH (W p p2 S : Nat) : Nat :=
  pairs.foldl (fun acc ab =>
    Nat.lor acc (gmv W p (ab.1 - 1) p2 (ab.2 - 1) ((ab.1 ^^^ ab.2) - 1) 0 S)) 0

/-- The digits of two edges at a face `v`, and the digits of the two edges at a face `x` that takes the place of `v`: `d` is the digit between
`v` and `x`. -/
def corners : List (Nat × Nat × Nat × Nat) := [
  (2, 2, 3, 3), (2, 3, 3, 2), (3, 2, 2, 3), (3, 3, 2, 2), (1, 1, 3, 3), (1, 3, 3, 1),
  (3, 1, 1, 3), (3, 3, 1, 1), (1, 1, 2, 2), (1, 2, 2, 1), (2, 1, 1, 2), (2, 2, 1, 1)]

/-- X step: the consecutive edges in slots `p`, `p2` meet at a face `v` that two triangles join to a new face `x`; the edges at `x` take their
slots. It is a Y step and an H step in one, which needs no slot more. -/
def stepX (W p p2 S : Nat) : Nat :=
  corners.foldl (fun acc c => Nat.lor acc (gmv W p (c.1 - 1) p2 (c.2.1 - 1) (c.2.2.1 - 1) (c.2.2.2 - 1) S)) 0

/-- Dead slots: code 0 in every slot `≥ 3`. -/
def deadFrom (W : Nat) : Nat → Nat → Nat
  | 0, _ => ones (3 ^ W)
  | f + 1, q => match Nat.ble W q with
    | true => ones (3 ^ W)
    | false => Nat.land (plane W q 0) (deadFrom W f (q + 1))

/-- Start triangle: slots 0, 1, 2 hold the three edge digits (xor 0, all nonzero). -/
def init (W : Nat) : Nat :=
  let D := deadFrom W W 3
  pairs.foldl (fun acc ab => Nat.lor acc
    (Nat.land (Nat.land (Nat.land D (plane W 0 (ab.1 - 1))) (plane W 1 (ab.2 - 1)))
      (plane W 2 ((ab.1 ^^^ ab.2) - 1)))) 0

/-- Run the steps: `(0, p, p2)` = Y, `(1, p, p2)` = H. -/
def run (W : Nat) : List (Nat × Nat × Nat) → Nat → Nat
  | [], S => S
  | (t, p, p2) :: L, S => run W L (match t with | 0 => stepY W p p2 S | 1 => stepH W p p2 S | _ => stepX W p p2 S)

/-- All pairs of codes. -/
def codes9 : List (Nat × Nat) := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

/-- Exchange slots `p ≠ q`. -/
def swapS (W p q S : Nat) : Nat :=
  codes9.foldl (fun acc ab => Nat.lor acc (gmv W p ab.1 q ab.2 ab.2 ab.1 S)) 0

def swaps (W : Nat) : List (Nat × Nat) → Nat → Nat
  | [], S => S
  | (p, q) :: L, S => swaps W L (swapS W p q S)

/-- Forget slot `q` (its digit is determined by the others). -/
def proj (W q S : Nat) : Nat :=
  Nat.lor (gmv1 W q 0 0 S) (Nat.lor (gmv1 W q 1 0 S) (gmv1 W q 2 0 S))

/-- Good set in product coordinates for a ring of size `k`. -/
def good (W k : Nat) (st : List (Nat × Nat × Nat)) (sw : List (Nat × Nat)) : Nat :=
  proj W (k - 1) (swaps W sw (run W st (init W)))

/-- The four sets of words of length `n` whose first `r` digits have xor `0, 1, 2, 3`. -/
def xorPl (n : Nat) : Nat → Nat × Nat × Nat × Nat
  | 0 => (ones (3 ^ n), 0, 0, 0)
  | r + 1 =>
    match xorPl n r with
    | (a0, a1, a2, a3) =>
      let p0 := plane n r 0
      let p1 := plane n r 1
      let p2 := plane n r 2
      -- digit 1 = code 0 swaps xor x ↔ x ⊕ 1, digit 2 = code 1: x ↔ x ⊕ 2, digit 3: x ↔ x ⊕ 3
      (Nat.lor (Nat.land a1 p0) (Nat.lor (Nat.land a2 p1) (Nat.land a3 p2)),
       Nat.lor (Nat.land a0 p0) (Nat.lor (Nat.land a3 p1) (Nat.land a2 p2)),
       Nat.lor (Nat.land a3 p0) (Nat.lor (Nat.land a0 p1) (Nat.land a1 p2)),
       Nat.lor (Nat.land a2 p0) (Nat.lor (Nat.land a1 p1) (Nat.land a0 p2)))

/-- Proper words (closing digit nonzero). -/
def valid (n : Nat) : Nat := diff (ones (3 ^ n)) (xorPl n n).1

end Glue

/-! ### Plane identities for the stacked layout (checked once per ring size) -/

/-- Block `j` region of the stacked coordinates. -/
def region (n j : Nat) : Nat := Nat.shiftLeft (ones (bsize n j)) (off n j)

/-- `tog` on the full stacked bitset (block `j` only). -/
def togF (n j s X : Nat) : Nat :=
  Nat.lor (diff X (region n j)) (Nat.shiftLeft (tog n j s (getBlk n j X)) (off n j))

/-- Counting planes over a plane provider `pl q c`: entry `t` of `cntPl pl all r` holds the words
with exactly `t` digits `≠ 0` among the first `r`. -/
def cntPl (pl : Nat → Nat → Nat) (all : Nat) : Nat → List Nat
  | 0 => [all]
  | r + 1 =>
    let prev := cntPl pl all r
    let z := pl r 0
    let nz := Nat.lor (pl r 1) (pl r 2)
    (List.range (r + 2)).map (fun t => Nat.lor (Nat.land (prev.getD t 0) z)
      (if t = 0 then 0 else Nat.land (prev.getD (t - 1) 0) nz))

def swapc (c : Nat) : Nat := match c with | 1 => 2 | 2 => 1 | _ => c

/-- Expected image of plane `(q, c)` under the toggle of the `s`-th nonzero digit in block `j`. -/
def eform (pl : Nat → Nat → Nat) (all n j s q c : Nat) : Nat :=
  let Z := Nat.land (Nat.lor (pl q 1) (pl q 2)) ((cntPl pl all q).getD (s - 1) 0)
  let M := Nat.land ((cntPl pl all n).getD j 0) Z
  Nat.lor (diff (pl q c) M) (Nat.land (pl q (swapc c)) M)

/-- All plane identities for block `j`, toggle `s`. -/
def togOK (pl : Nat → Nat → Nat) (all n j s : Nat) : Bool :=
  Nat.ble 1 s && Nat.ble s j &&
  Nat.beq (Nat.land (ymask n j s) (Nat.shiftLeft (ymask n j s) (ch n j * 2 ^ (s - 1)))) 0 &&
  Nat.blt (Nat.shiftLeft (ymask n j s) (ch n j * 2 ^ (s - 1))) (2 ^ bsize n j) &&
  Nat.beq (togF n j s all) all &&
  (List.range n).all (fun q => (List.range 3).all (fun c =>
    Nat.beq (togF n j s (pl q c)) (eform pl all n j s q c)))

/-- The block regions are the counting planes. -/
def regOK (pl : Nat → Nat → Nat) (all n j : Nat) : Bool :=
  Nat.beq (Nat.land all (region n j)) ((cntPl pl all n).getD j 0)

/-! ### Checks for the relabelings (once per ring size) -/

def swp (a b c : Nat) : Nat := if c = a then b else if c = b then a else c

def trOK (n a b : Nat) : Bool :=
  (List.range n).all (fun q => Nat.beq (Nat.land (plane n q a)
    (Nat.shiftLeft (plane n q a) ((b - a) * 3 ^ q))) 0) &&
  Nat.beq (trAll n a b n (ones (3 ^ n))) (ones (3 ^ n)) &&
  (List.range n).all (fun q => (List.range 3).all (fun c =>
    Nat.beq (trAll n a b n (plane n q c)) (plane n q (swp a b c))))

def closOK (n : Nat) : Bool := trOK n 1 2 && trOK n 0 1 && trOK n 0 2

theorem closOK_of {n : Nat} (h : trOK n 1 2 = true) (h' : trOK n 0 1 = true) (h'' : trOK n 0 2 = true) : closOK n = true := by
  rw [closOK, h, h', h'']; rfl

/-! ### Labellings and generators (the table `gt`) -/

/-- Signature value of block `L` after A-run `g`. -/
def svalB (l : List Nat) (g L : Nat) : Nat :=
  if l.getD L 0 == L &&
      (List.range l.length).any (fun J => decide (J ≤ g) && l.getD J 0 == L) &&
      (List.range l.length).any (fun J => decide (g < J) && l.getD J 0 == L)
    then ((List.range l.length).filter (fun J => decide (J ≤ g) && l.getD J 0 == L)).length else 0

/-- Signature code of the B-run after A-run `g`. -/
def sigC (l : List Nat) (g : Nat) : Nat :=
  (List.range l.length).foldr (fun L acc => svalB l g L + (l.length + 1) * acc) 0

/-- Class key of cyclic run `r` (A-runs even: their label; B-runs odd: `m + 1 +` signature). -/
def clsKey (l : List Nat) (r : Nat) : Nat :=
  if r % 2 = 0 then l.getD (r / 2) 0 else l.length + 1 + sigC l (r / 2)

/-- Distinct keys in order of first appearance. -/
def dedupL : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: t, acc => dedupL t (if acc.contains x then acc else acc ++ [x])

/-- Keys of the runs `0 … 2m-1`. -/
def runKeys (m : Nat) (l : List Nat) : List Nat := (List.range (2 * m)).map (clsKey l)

/-- Edges toggled by flipping class `K`: edge `s` lies between runs `s - 1` and `s mod 2m`. -/
def tglK (m : Nat) (ks : List Nat) (K : Nat) : List Nat :=
  (List.range (2 * m)).filterMap (fun r =>
    if (ks.getD r 0 == K) != (ks.getD ((r + 1) % (2 * m)) 0 == K) then some (r + 1) else none)

/-- Generators of labeling `l`: one per class (distinct keys), the last class dropped. -/
def gensOf (m : Nat) (l : List Nat) : List (List Nat) :=
  let ks := runKeys m l
  ((dedupL ks []).map (tglK m ks)).dropLast

/-- Extension test for min-form non-crossing labelings. -/
def okExt (l : List Nat) (x : Nat) : Bool :=
  (x == l.length || (decide (x < l.length) && l.getD x 0 == x)) &&
  (List.range l.length).all (fun j1 => (List.range l.length).all (fun j2 =>
    (List.range l.length).all (fun j3 =>
      !(decide (j1 < j2) && decide (j2 < j3) && l.getD j1 0 == l.getD j3 0 &&
        l.getD j2 0 == x && l.getD j1 0 != l.getD j2 0))))

def ncAux : Nat → List (List Nat)
  | 0 => [[]]
  | t + 1 => (ncAux t).flatMap (fun l =>
      (List.range (t + 1)).filterMap (fun x => if okExt l x then some (l ++ [x]) else none))

end FCT.Bulk
