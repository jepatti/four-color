module

public import Bernhart.Feet

@[expose] public section

/-!
# The words of the contractions

Round the hub, legs and feet alternate. A *stretch* is a row of blocks, a block is a hexagon (`true`) or two pentagons (`false`): the first
ring place of a block is a foot, and it has one other place, tagged for a hexagon. A hexagon changes on which side of a foot the leg lies, two pentagons
do not. So with an even number of changes the row closes up round the hub.

`oneSixK` and `twoGapK` are the automata of the ring words, with the first two free colors renamed to `1`, `2`.
-/

namespace Bernhart
open List Fam Fam.Color Fam.Sym Wheels

/-- the sizes of the neighbors in a row of blocks -/
def blocks (A : List Bool) : List ℕ := A.flatMap fun b => if b then [6] else [5, 5]

/-- a stretch; `p`: the neighbor before it is a leg -/
def stretch : Bool → List Bool → List Nb
  | _, [] => []
  | p, true :: A => ⟨true, !p, true, false⟩ :: stretch (!p) A
  | p, false :: A => ⟨false, !p, true, false⟩ :: ⟨false, p, false, false⟩ :: stretch p A

/-- the side after a row of blocks -/
def side (p : Bool) (A : List Bool) : Bool := A.foldl Bool.xor p

theorem side_eq (p : Bool) (A : List Bool) : side p A = (p ^^ decide (A.count true % 2 = 1)) := by
  induction A generalizing p with
  | nil => simp [side]
  | cons b A ih =>
    have := ih (p ^^ b)
    simp only [side, foldl_cons] at this ⊢
    rw [this]
    cases b
    · simp
    · rw [count_cons_self]
      rcases Nat.mod_two_eq_zero_or_one (A.count true) with h | h
      · have h' : (A.count true + 1) % 2 = 1 := by omega
        simp [h, h']
      · have h' : (A.count true + 1) % 2 = 0 := by omega
        simp [h, h']

theorem go_stretch : ∀ (p : Bool) (A : List Bool), go (p, false) (stretch p A) = some (side p A, false)
  | p, [] => rfl
  | p, true :: A => by
    have := go_stretch (!p) A
    cases p <;> simpa [stretch, go, Nb.ok, Nb.out, side] using this
  | p, false :: A => by
    have := go_stretch p A
    cases p <;> simpa [stretch, go, Nb.ok, Nb.out, side] using this

theorem sizes_stretch : ∀ (p : Bool) (A : List Bool), sizes (stretch p A) = blocks A
  | _, [] => rfl
  | p, true :: A => by have := sizes_stretch (!p) A; simp only [sizes, blocks] at this; simp [stretch, sizes, blocks, Nb.size, this]
  | p, false :: A => by have := sizes_stretch p A; simp only [sizes, blocks] at this; simp [stretch, sizes, blocks, Nb.size, this]

theorem places_stretch : ∀ (p : Bool) (A : List Bool), places (stretch p A) = A.flatMap fun b => [(false, true), (b, false)]
  | _, [] => rfl
  | p, true :: A => by have := places_stretch (!p) A; simp only [places] at this; simp [stretch, places, Nb.pl, this]
  | p, false :: A => by have := places_stretch p A; simp only [places] at this; simp [stretch, places, Nb.pl, this]

theorem sizes_append (M N : List Nb) : sizes (M ++ N) = sizes M ++ sizes N := map_append
theorem places_append (M N : List Nb) : places (M ++ N) = places M ++ places N := flatMap_append
theorem blocks_append (A B : List Bool) : blocks (A ++ B) = blocks A ++ blocks B := flatMap_append

/-! ### Automata -/

/-- the key of a phase `ph`, the parity `p` of the tags, a mark `h` and the number `s` of the stretch; `0` is the start -/
def key (ph : ℕ) (p h s : Bool) : ℕ := 1 + ph + 8 * p.toNat + 16 * h.toNat + 32 * s.toNat

/-- the words `0 1 0* x (0 l)*`, `x = 1` or `2`, with an odd number of tags at the letters `l` -/
def oneSixK : Auto where
  acc k := k == 5 + 8
  step k c t :=
    let c := cn c; let p := k / 8 % 2 == 1
    match k % 8 with
    | 0 => bif c == 0 && !t then [1] else []
    | 1 => bif c == 1 && !t then [2] else []
    | 2 => bif c == 0 && t then [3] else []
    | 3 => bif (c == 1 || c == 2) && !t then [5] else []
    | 5 => bif c == 0 && !t then [6 + 8 * p.toNat] else []
    | 6 => bif c == 0 then [] else [5 + 8 * (p ^^ t).toNat]
    | _ => []

/-- the words `0 1 2 (0 l)* 0 a b (0 l)*` with an even number of tags; `b` is tagged if `tg`. The mark says whether the stretch has a hexagon, or if
`tg` whether its last block is one; both stretches must end with the mark -/
def twoGapK (tg : Bool) : Auto where
  acc k := k == key 3 false true true
  step k c t :=
    let c := cn c; let j := k - 1; let p := j / 8 % 2 == 1; let h := j / 16 % 2 == 1; let s := j / 32 == 1
    bif k == 0 then bif c == 0 && !t then [key 0 false false false] else []
    else match j % 8 with
    | 0 => bif c == 1 && !t then [key 1 false false false] else []
    | 1 => bif c == 2 && !t then [key 3 false false false] else []
    | 3 => bif c == 0 && !t then [key 4 p h s] else []
    | 4 => bif c == 0 then [] else key 3 (p ^^ t) (t || (h && !tg)) s :: bif h && !s && !t then [key (4 + c) p false false] else []
    | a => bif t == tg && !(c == 0 || c == a - 4) then [key 3 (p ^^ t) false true] else []

/-- both runs have three pentagons or more: a second gap of two corners -/
abbrev longRunsK : Auto := twoGapK false
/-- one run is a single pentagon: the second gap is a corner and the private place of a hexagon -/
abbrev onePentK : Auto := twoGapK true

end Bernhart
