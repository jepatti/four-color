module

public import FanCStar.Auto

@[expose] public section

/-!
# The n−4 fan is C*-irreducible: packed relations and the closure check

A relation on automaton states is one natural number: the pair `(a, b)` (with `b < 64`) is bit
`64 * a + b`.  Products are bit-parallel (`prodJ`): for each middle state `j` (from a list `js`,
any list is sound), column `j` of `A` is spread over its rows and row `j` of `B` is copied into
every row.

An *item* is a tree value: a segment (`seg = true`, three relations, one per edge color
`c1, c2, c3`) or a loop (`seg = false`, one relation `r1`), with its kind (seam count, size capped
at `WM`).  `closedB` checks, using the hint list stored with each item, that every combination
of two items is dominated (contained, same kind) by an item of the list; `rootsB` checks that
every loop of the root kind has a fixed point.
-/

namespace FanCStar

open Traces

/-! ### Packed relations -/

/-- Bits `64 * i` for `i < 57`. -/
def MM : ℕ := (List.range 57).foldl (fun a i => a ||| (1 <<< (64 * i))) 0
def ONES : ℕ := 2 ^ 64 - 1

/-- One middle state `j`. -/
def prodOne (A B j : ℕ) : ℕ :=
  if j < 64 then (((A >>> j) &&& MM) * ONES) &&& (((B >>> (64 * j)) &&& ONES) * MM) else 0

def prodJ (A B : ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: js => prodOne A B j ||| prodJ A B js

/-- `A ⊆ B`. -/
def subN (A B : ℕ) : Bool := (A ||| B) == B

/-! ### Items -/

def WM : ℕ := 7

/-- A value with its kind. -/
structure Val where
  seg : Bool
  seam : ℕ
  size : ℕ
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ

/-- A stored item: a value, the middle states to use when it is the right factor, and the
indices of the items that dominate its combinations as the left factor. -/
structure Item where
  seg : Bool
  seam : ℕ
  size : ℕ
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ
  js : List ℕ
  hint : List ℕ
deriving Inhabited

def Item.val (a : Item) : Val := ⟨a.seg, a.seam, a.size, a.r1, a.r2, a.r3⟩

/-- Chord: color `d` of the new edge comes from `e, f` with `{d, e, f} = {c1, c2, c3}`. -/
def nodeV (a b : Item) (s z : ℕ) : Val :=
  ⟨true, s, z, prodJ a.r2 b.r3 b.js ||| prodJ a.r3 b.r2 b.js,
    prodJ a.r1 b.r3 b.js ||| prodJ a.r3 b.r1 b.js, prodJ a.r1 b.r2 b.js ||| prodJ a.r2 b.r1 b.js⟩

/-- Merge: the two edges have the same color. -/
def edgeV (a b : Item) (s z : ℕ) : Val :=
  ⟨false, s, z, prodJ a.r1 b.r1 b.js ||| prodJ a.r2 b.r2 b.js ||| prodJ a.r3 b.r3 b.js, 0, 0⟩

def rfoldV (a g : Item) (s z : ℕ) : Val :=
  ⟨true, s, z, prodJ a.r1 g.r1 g.js, prodJ a.r2 g.r1 g.js, prodJ a.r3 g.r1 g.js⟩

def mulV (g h : Item) (s z : ℕ) : Val := ⟨false, s, z, prodJ g.r1 h.r1 h.js, 0, 0⟩

def combine (a b : Item) : List Val :=
  if a.seam + b.seam ≤ 1 then
    let s := a.seam + b.seam
    let z := min WM (a.size + b.size)
    match a.seg, b.seg with
    | true, true => [nodeV a b s z, edgeV a b s z]
    | true, false => [rfoldV a b s z]
    | false, false => [mulV a b s z]
    | false, true => []
  else []

/-- `y` dominates `x`: same kind, contained letter by letter. -/
def domV (y : Item) (x : Val) : Bool :=
  y.seg == x.seg && y.seam == x.seam && y.size == x.size &&
    subN y.r1 x.r1 && subN y.r2 x.r2 && subN y.r3 x.r3

def chkOuts (S : List Item) : List Val → List ℕ → Option (List ℕ)
  | [], hs => some hs
  | _ :: _, [] => none
  | x :: xs, h :: hs =>
    match S[h]? with
    | some y => if domV y x then chkOuts S xs hs else none
    | none => none

def chkRow (S : List Item) (a : Item) : List Item → List ℕ → Bool
  | [], _ => true
  | b :: bs, hs =>
    match chkOuts S (combine a b) hs with
    | some hs' => chkRow S a bs hs'
    | none => false

def chkItem (S : List Item) (a : Item) : Bool := chkRow S a S a.hint

/-- Items `lo, …, lo + n - 1` pass. -/
def chkRange (S : List Item) (lo n : ℕ) : Bool := ((S.drop lo).take n).all (chkItem S)

/-- Diagonal bits `65 * i`, `i < 57`. -/
def DIAG : ℕ := (List.range 57).foldl (fun a i => a ||| (1 <<< (65 * i))) 0

def rootsB (S : List Item) : Bool :=
  S.all (fun a => a.seg || a.seam != 1 || decide (a.size < WM) || a.r1 &&& DIAG != 0)

/-! ### Leaves -/

/-- Packed relation from a successor function on state indices. -/
def packRel (succ : ℕ → List ℕ) : ℕ :=
  (List.range sts.length).foldl
    (fun acc a => (succ a).foldl (fun acc b => acc ||| (1 <<< (64 * a + b))) acc) 0

def leafRel (d : Color) (seam : Bool) : ℕ :=
  packRel (fun a => match sts[a]? with
    | some q => ((vstep q (vcol q + d)).filter (fun p => p.2 == seam)).map (fun p => sts.idxOf p.1)
    | none => [])

def idRel : ℕ := DIAG

/-! The items of a single edge and of the empty word -/

def rowsNZ (r : ℕ) : List ℕ := (List.range 57).filter (fun j => (r >>> (64 * j)) &&& ONES != 0)

def mkItem (v : Val) : Item :=
  ⟨v.seg, v.seam, v.size, v.r1, v.r2, v.r3, rowsNZ (v.r1 ||| v.r2 ||| v.r3), []⟩

def leafItem (seam : Bool) : Item :=
  mkItem ⟨true, if seam then 1 else 0, 1, leafRel c1 seam, leafRel c2 seam, leafRel c3 seam⟩

def idItem : Item := mkItem ⟨false, 0, 0, idRel, 0, 0⟩

end FanCStar
