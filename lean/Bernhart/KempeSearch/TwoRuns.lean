module

public import KempeSearch.Class

public section

/-!
# Classes of colorings for wheels with two odd runs of pentagons

All wheels here have an even hub and exactly two odd runs of pentagons, any even runs and any hexagons. The feet of the contraction have the color
`0`, and between two gaps every second ring place is a foot. The other letters of such a *stretch*, one for each hexagon (tagged) or pair of
pentagons, decide everything. A class says what the colors at the gaps are and puts a test on each stretch. Each `Fam` lists its
classes; class `i` is repaired by one Kempe step with skip letter `skip`, and lands in a coloring that extends or in one of the classes `land`.
Nothing here is trusted: the kernel checks the steps and that the classes contain all words of the contraction.
-/

namespace KempeSearch

/-- a test of the letters of a stretch -/
structure Test where
  init : Nat
  step : Nat → Nat → Bool → Option Nat
  acc : Nat → Bool

def flip (p : Nat) (t : Bool) : Nat := if t then 1 - p else p

/-- the words `0 1 2 (0 l)* 0 a b (0 l)*` with an even number of tags; `b` is tagged if `tg`; the stretches pass the tests `T`, `U`.
Keys: `0` start, `1` accepted, else phase, parity, stretch, state of the test -/
def twoGap (a b : Nat) (tg : Bool) (T U : Test) : Raw where
  acc k := k == 1
  step k c t := Id.run do
    let key := fun (ph par sg e : Nat) => 2 + ph + 8 * (par + 2 * (sg + 2 * e))
    if k == 0 then return if c == 0 && !t then [key 0 0 0 0] else []
    if k == 1 then return []
    let k := k - 2; let ph := k % 8; let par := k / 8 % 2; let sg := k / 16 % 2; let e := k / 32
    if ph == 0 then return if c == 1 && !t then [key 1 0 0 0] else []
    if ph == 1 then return if c == 2 && !t then [key 2 0 0 T.init] else []
    if ph == 2 then return if c == 0 && !t then [key 3 par sg e] else []
    if ph == 4 then return if c == b && t == tg then [key 2 (flip par t) 1 U.init] else []
    if c == 0 then return []
    let V := if sg == 0 then T else U
    let es := (V.step e c t).toList
    return es.map (key 2 (flip par t) sg) ++ (if sg == 0 && c == a && !t && T.acc e then [key 4 par 0 0] else []) ++
      (if sg == 1 && flip par t == 0 && es.any U.acc then [1] else [])

structure ClassDef where
  raw : Raw
  skip : Nat
  land : List Nat
  deriving Inhabited

abbrev Fam := Array ClassDef

/-! ### A single hexagon between the two runs, on one side of the wheel -/

/-- the words `0 z p f (0 l)*`, `p` tagged, with a test of the letters `l` -/
def oneSix (z p f : Nat) (T : Test) : Raw where
  acc k := k ≥ 5 && k % 2 == 1 && T.acc (k / 2 - 2)
  step k c t :=
    if k == 0 then (if c == 0 && !t then [1] else [])
    else if k == 1 then (if c == z && !t then [2] else [])
    else if k == 2 then (if c == p && t then [3] else [])
    else if k == 3 then (if c == f && !t then [5 + 2 * T.init] else [])
    else if k % 2 == 1 then (if c == 0 && !t then [k - 1] else [])
    else if c == 0 then [] else (T.step (k / 2 - 2) c t).toList.map (5 + 2 * ·)

/-- an odd number of tags -/
def odd : Test := ⟨0, fun q _ t => some (flip q t), (· == 1)⟩

/-- an odd number of tags, and a condition on the walk of the state `s`, which starts at `1`: a tagged letter `l` moves it to `s xor l`, and a letter
that equals it is a *hit*. If `hits` is false, there is no hit and the walk ends in `2`; else this is what must not happen -/
def walk (hits : Bool) : Test where
  init := 1
  step q l t :=
    let s := q % 4; let h := if l == s then 1 else q / 4 % 2
    if !hits && h == 1 then none else some ((if t then s ^^^ l else s) + 4 * h + 8 * flip (q / 8) t)
  acc q := q / 8 == 1 && ((q % 8 == 2) != hits)

def oneHex : Fam := #[
  ⟨oneSix 2 3 2 odd, 2, []⟩,
  ⟨oneSix 1 3 2 (walk true), 3, [0]⟩,
  ⟨oneSix 1 3 2 (walk false), 2, [1]⟩,
  ⟨oneSix 1 0 2 odd, 3, [2]⟩,
  ⟨oneSix 2 0 2 odd, 1, []⟩]

/-! ### Both runs have three pentagons or more -/

/-- the kinds of tests of a walk as above from `s`, with a color `t`: any letters; no hit and the end is `t`; the opposite of this; and the
walks without a hit that return to `s`: after a visit to `t`, after a tag, with all tagged letters `t` (at least one) and the other letters
arbitrary, not all `t`, all `t` -/
inductive Kind | any | bad | good | visit | tag | same | mixed | const

def seg (kd : Kind) (s t : Nat) : Test where
  init := if kd matches .any then 0 else s
  step e l tg :=
    let s := e % 4; let v := e / 4 % 2; let h := e / 8; let s' := if tg then s ^^^ l else s
    let go := fun (b : Bool) (k : Nat) => if b then none else some k
    match kd with
    | .any => some 0
    | .bad => go (l == s) s'
    | .good => some (if s == 0 || l == s then 0 else s')
    | .visit => go (l == s) (s' + 4 * (if v == 1 || (tg && s' == t) then 1 else 0))
    | .tag => go (l == s) (s' + 4 * (if v == 1 || tg then 1 else 0))
    | .const => go (l == s || l != t) (s' + 8 * (if h == 1 || tg then 1 else 0))
    | .mixed => go (l == s || (tg && l != t)) (s' + 4 * (if v == 1 || l != t then 1 else 0) + 8 * (if h == 1 || tg then 1 else 0))
    | .same => go (l == s || (tg && l != t)) (s' + 8 * (if h == 1 || tg then 1 else 0))
  acc e := match kd with
    | .any => true
    | .bad => e == t
    | .good => e != t
    | .visit | .tag => e == s + 4
    | .mixed => e == s + 12
    | .same | .const => e == s + 8

def longRuns : Fam := #[
  ⟨twoGap 1 2 false (seg .any 0 0) (seg .any 0 0), 1, []⟩,
  ⟨twoGap 1 3 false (seg .any 0 0) (seg .any 0 0), 1, []⟩,
  ⟨twoGap 3 2 false (seg .any 0 0) (seg .any 0 0), 2, []⟩,
  ⟨twoGap 2 1 false (seg .any 0 0) (seg .good 2 2), 2, []⟩,
  ⟨twoGap 2 1 false (seg .good 1 1) (seg .any 0 0), 1, []⟩,
  ⟨twoGap 2 3 false (seg .any 0 0) (seg .good 2 2), 2, []⟩,
  ⟨twoGap 3 1 false (seg .good 1 1) (seg .any 0 0), 1, []⟩,
  ⟨twoGap 2 3 false (seg .visit 1 2) (seg .bad 2 2), 1, []⟩,
  ⟨twoGap 3 1 false (seg .bad 1 1) (seg .visit 3 1), 3, []⟩,
  ⟨twoGap 2 3 false (seg .good 1 1) (seg .bad 2 2), 3, [1, 5]⟩,
  ⟨twoGap 3 1 false (seg .bad 1 1) (seg .good 3 3), 2, [1, 6]⟩,
  ⟨twoGap 2 1 false (seg .visit 1 2) (seg .bad 2 2), 2, [4]⟩,
  ⟨twoGap 2 1 false (seg .bad 1 1) (seg .visit 2 1), 1, [3]⟩,
  ⟨twoGap 2 1 false (seg .mixed 1 2) (seg .same 2 1), 2, [4]⟩,
  ⟨twoGap 2 1 false (seg .same 1 2) (seg .mixed 2 1), 1, [3]⟩,
  ⟨twoGap 2 1 false (seg .const 1 2) (seg .const 2 1), 1, [11, 13]⟩,
  ⟨twoGap 2 3 false (seg .same 1 2) (seg .tag 2 2), 2, [9, 12, 14]⟩,
  ⟨twoGap 3 1 false (seg .tag 1 1) (seg .same 3 1), 1, [10, 11, 13]⟩]

/-! ### One run is a single pentagon, the other has three pentagons or more -/

/-- digits of the *summary* of a stretch: digits 0, 1, 2 are the images of the colors 1, 2, 3, where a letter `l` sends `l` to `0` and a tagged letter
`l` also exchanges the two other colors; digit 3 is the last letter that is not a `2`, up to tagged `2`s (0 none, 1, or 2 for the letter `3`); digit 4 says
whether the last letter is tagged. The test `on ds vs` reads the digits `ds` and accepts the values `vs`, in base 4 with the first digit lowest -/
def on (ds vs : List Nat) : Test where
  init := 57
  step D l t :=
    let mv := fun x => if x == 0 || x == l then 0 else if t then x ^^^ l else x
    let z := D / 64 % 4
    let z := if l == 1 then 1 else if l == 3 then 2 else if t && z != 0 then 3 - z else z
    some (mv (D % 4) + 4 * mv (D / 4 % 4) + 16 * mv (D / 16 % 4) + 64 * z + (if t then 256 else 0))
  acc D := vs.contains (ds.foldr (fun k v => D / 4 ^ k % 4 + 4 * v) 0)

def onePent : Fam :=
  let any := on [] [0]
  let cls := fun (A B : Nat) (T U : Test) (skip : Nat) (land : List Nat) => ClassDef.mk (twoGap (6 - A - B) B true T U) skip land
  #[
    cls 2 3 any any 1 [],
    cls 3 2 any any 1 [],
    cls 3 1 any (on [2] [0, 1, 3]) 2 [],
    cls 1 3 any (on [0] [0, 1, 3]) 2 [],
    cls 3 1 (on [1, 3] [6, 7, 9]) any 1 [],
    cls 2 1 any (on [1, 2] [1, 4, 8, 12]) 2 [],
    cls 1 2 any (on [0] [1]) 2 [],
    cls 2 1 any (on [1, 2] [3]) 3 [],
    cls 3 1 (on [0, 3] [6, 7, 10]) any 1 [],
    cls 1 2 any (on [0] [3]) 3 [],
    cls 1 3 (on [0, 2] [1, 4, 8]) any 1 [],
    cls 2 1 any (on [0, 1] [1, 3]) 3 [],
    cls 2 1 any (on [0] [2]) 2 [],
    cls 1 2 any (on [1] [2]) 2 [],
    cls 3 1 (on [0, 1] [8]) any 1 [],
    cls 1 2 any (on [0, 1] [4]) 3 [],
    cls 1 2 any (on [1, 2] [3]) 3 [],
    cls 1 3 (on [0] [2, 3]) (on [0] [2]) 1 [3, 9],
    cls 2 1 (on [2] [0, 2, 3]) (on [0, 1, 2] [9, 56]) 1 [2, 7, 11],
    cls 3 1 (on [3] [1]) any 1 [],
    cls 1 2 (on [0, 2] [0, 1, 3, 4, 7, 12, 13]) any 1 [3],
    cls 1 2 any (on [2] [2]) 2 [1],
    cls 3 1 (on [0] [1]) (on [1, 2] [8]) 1 [2, 7],
    cls 1 2 (on [0] [2]) (on [0, 1] [6]) 1 [3, 9, 15],
    cls 2 1 any (on [0, 1] [0]) 2 [0],
    cls 1 2 any (on [0, 1] [0]) 2 [1],
    cls 1 3 (on [2] [0]) (on [0] [2]) 1 [3, 9],
    cls 2 1 (on [0, 2] [0, 2, 3, 8, 12]) any 1 [2],
    cls 1 3 (on [0, 2] [13]) any 2 [22],
    cls 3 1 (on [0, 2] [7]) any 2 [17],
    cls 1 2 (on [1, 2] [11]) any 3 [20, 27],
    cls 1 3 (on [0, 2] [12]) any 2 [19, 26],
    cls 1 2 (on [0] [2]) (on [0, 1] [2]) 3 [20, 27],
    cls 3 1 (on [0] [1]) (on [1] [3]) 2 [19, 22, 26, 28],
    cls 2 1 (on [0] [1]) (on [0, 1, 2] [8]) 3 [20, 27],
    cls 3 1 (on [0, 2] [4]) any 2 [14, 19, 22, 26],
    cls 3 1 (on [0, 1, 3] [32]) (on [1] [3]) 2 [19, 26],
    cls 2 1 any (on [1, 2] [11]) 1 [33, 36],
    cls 1 2 (on [1, 2] [8]) any 2 [1, 20, 23, 30, 32],
    cls 2 1 (on [2] [1]) (on [4] [1, 3]) 2 [0, 18, 27, 34],
    cls 3 1 (on [2] [0, 2]) (on [1, 2] [8]) 1 [2, 7]]

end KempeSearch
