module

@[expose] public section

/-!
# The small tables, found by search

The tables behind the closed sets of the Pentagon, the Triad and the hexagon, and the tables that replace the first edges of a
trace in the 2-extension and subdivision lemmas. Each row is found by a plain search. Nothing here is trusted: the kernel checks
every table where it is used.

Colors and symbols are numbers here, and colors are added with `^^^`.
-/

namespace Gen

abbrev W := List Nat

/-- the four symbols: `0` opens a bracket, `1` is an edge of sum `c1`, `2` and `3` close a bracket of equal or different sums -/
def allSyms : List Nat := [0, 1, 2, 3]
def nz : List Nat := [1, 2, 3]

def words : Nat → List W
  | 0 => [[]]
  | k + 1 => nz.flatMap fun c => (words k).map (c :: ·)

def gwords : Nat → List W
  | 0 => [[]]
  | k + 1 => allSyms.flatMap fun s => (gwords k).map (s :: ·)

def step : Nat → Nat → List Bool → Option (List Bool)
  | 1, 1, bs => some bs
  | 2, 0, bs => some (false :: bs)
  | 2, 2, false :: bs => some bs
  | 2, 3, true :: bs => some bs
  | 3, 0, bs => some (true :: bs)
  | 3, 2, true :: bs => some bs
  | 3, 3, false :: bs => some bs
  | _, _, _ => none

def run : List Bool → W → W → Option (List Bool)
  | S, [], [] => some S
  | S, e :: es, s :: u => (step e s S).bind fun S' => run S' es u
  | _, _, _ => none

def fits (x : W) (w : W) : Bool := run [] x w == some []

def xsum (t : W) : Nat := t.foldl (· ^^^ ·) 0
def prefixes (t : W) : W := t.foldl (fun c e => c ++ [c.getLast! ^^^ e]) [0]
def proper (n : Nat) (t : W) : Bool := t.length == n && t.all (· != 0) && xsum t == 0
def allFour (vs : W) : Bool := [0, 1, 2, 3].all (vs.contains ·)

/-- Permutations of the nonzero colors. -/
def perms : List (Nat → Nat) :=
  [[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]].map fun p c =>
    if c == 0 then 0 else p[c - 1]!

/-! ### Sets -/

def wpB (t : W) : Bool := proper 5 t && allFour ((prefixes t).take 5)
def hexB (t : W) : Bool := proper 6 t && allFour ((prefixes t).take 6)
def h1B (t : W) : Bool :=
  proper 6 t && allFour ((prefixes t).take 5) && (prefixes t)[4]! != 0

def triadB (t : W) : Bool :=
  proper 6 t &&
    let r := (prefixes t).take 6
    [0, 1, 2, 3].any fun x => [0, 1, 2, 3].any fun y => [0, 1, 2, 3].any fun z =>
      x != y && y != z && x != z && x != r[0]! && x != r[1]! && x != r[5]! && y != r[1]! &&
        y != r[2]! && y != r[3]! && z != r[3]! && z != r[4]! && z != r[5]!

/-- A word for `x` all of whose matches lie in `S`. -/
def witness (n : Nat) (S : W → Bool) (x : W) : Option W :=
  (gwords n).find? fun w => fits x w && (words n).all fun y => !fits y w || S y

/-- The largest closed set of proper `n`-traces avoiding `ext`. -/
partial def residual (n : Nat) (ext : W → Bool) : List W :=
  let rec go (S : List W) : List W :=
    let mem := fun y => S.contains y
    let S' := S.filter fun x => perms.all (fun g => mem (x.map g)) && (witness n mem x).isSome
    if S'.length == S.length then S else go S'
  go ((words n).filter fun x => proper n x && !ext x)

def setTable (n : Nat) (S : W → Bool) : List (W × W) :=
  (words n).filterMap fun x => if S x then (witness n S x).map (x, ·) else none

/-! ### Prefix-replacement tables -/

def xorS : List Bool → List Bool → List Bool
  | m :: M, s :: S => (m ^^ s) :: xorS M S
  | _, _ => []

def ins : Nat → Bool → Bool → List Bool → List Bool
  | 0, x, y, S => x :: y :: S
  | d + 1, x, y, s :: S => s :: ins d x y S
  | _ + 1, x, y, [] => [x, y]

structure Xf where
  M : List Bool
  mg : Option (Nat × Bool)

def bigStack (X : Xf) (S : List Bool) (x : Bool) : List Bool :=
  match X.mg with
  | none => xorS X.M S
  | some (d, c) => ins d x (x ^^ c) (xorS X.M S)

def stackOK (X : Xf) (S : List Bool) : Bool :=
  X.M.length == S.length && (match X.mg with | none => true | some (d, _) => d ≤ S.length)

def caseOK (kB kS : Nat) (rel : W → W → Bool) (eB eS : W) (uB uS : W) (X : Xf) : Bool :=
  match run [] eB uB with
  | none => true
  | some SB =>
    uS.length == kS &&
    (match run [] eS uS with
     | none => false
     | some SS => stackOK X SS && [false, true].any (fun x => bigStack X SS x == SB)) &&
    (words kS).all (fun eS2 => match run [] eS2 uS with
      | none => true
      | some SS2 => stackOK X SS2 && [false, true].all (fun x => (words kB).any
          (fun eB2 => rel eB2 eS2 && run [] eB2 uB == some (bigStack X SS2 x))))

def bools : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => [false, true].flatMap fun b => (bools k).map (b :: ·)

def xfs (L : Nat) : List Xf :=
  (bools L).flatMap fun M =>
    ⟨M, none⟩ :: ((List.range (L + 1)).flatMap fun d => [false, true].map fun c => ⟨M, some (d, c)⟩)

def findPair (kS : Nat) (rel : W → W → Bool) (kB : Nat) (eB eS : W) (uB : W) :
    Option (W × Xf) :=
  (gwords kS).findSome? fun uS => match run [] eS uS with
    | none => none
    | some SS => ((xfs SS.length).find? fun X => caseOK kB kS rel eB eS uB uS X).map (uS, ·)

def swapTable (kB kS : Nat) (rel : W → W → Bool) : List ((W × W × W) × (W × Xf)) :=
  (words kB).flatMap fun eB => (words kS).flatMap fun eS => if !rel eB eS then [] else
    (gwords kB).filterMap fun uB => match run [] eB uB with
      | none => none
      | some _ => (findPair kS rel kB eB eS uB).map ((eB, eS, uB), ·)

def p5 (a b p q r : Nat) : Bool :=
  [a, b, p, q, r].all (· != 0) && (a ^^^ b) == (p ^^^ q ^^^ r) &&
    [0, 1, 2, 3].all fun c => [0, p, p ^^^ q, p ^^^ q ^^^ r, a].contains c
def r0 (a b p q r : Nat) : Bool :=
  [a, b, p, q, r].all (· != 0) && a != p && a != (p ^^^ q) && (a ^^^ b) == (p ^^^ q ^^^ r)
def rel1 : W → W → Bool
  | [a, b], [p, q, r] => p5 a b p q r
  | _, _ => false
def rel2 : W → W → Bool
  | [p, q, r], [a, b] => r0 a b p q r
  | _, _ => false
def relS : W → W → Bool
  | [e], [e1, e2] => e != 0 && e1 != 0 && e2 != 0 && (e1 ^^^ e2) == e
  | _, _ => false

/-! ### The tables -/

/-- the rows, with the change of the stack as a pair -/
def rows (l : List ((W × W × W) × (W × Xf))) : List ((W × W × W) × (W × List Bool × Option (Nat × Bool))) :=
  l.map fun (a, (v, X)) => (a, (v, X.M, X.mg))

def pentagon := setTable 5 wpB
def triad := let W := residual 6 triadB; setTable 6 fun y => W.contains y
def hexagon := setTable 6 hexB
def hexagon1 := setTable 6 h1B
def ext1 := rows (swapTable 2 3 rel1)
def ext2 := rows (swapTable 3 2 rel2)
def subdivision := rows (swapTable 1 2 relS)

end Gen
