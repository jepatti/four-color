/-!
# Generator for the small witness tables

Writes the Lean module `FourColorGeometry.GenTables`: the chromogram tables behind the Pentagon's,
the Triad's and the hexagon's open sets, and the prefix-replacement tables of the 2-extension and
subdivision lemmas. Each row is found by a plain search; nothing here is trusted, since the kernel
re-checks every table (`wpCheck_true`, `wtCheck_true`, `hexCheck`, `h1Check`, `fc1`, `fc2`, `fcS`).
The Triad's open set itself is computed here as the largest Kempe-closed set of non-extending traces.

Run: `lake exe gentables > FourColorGeometry/GenTables.lean`.
Colors are 0..3 with addition = xor (`c1 = 1`, `c2 = 2`, `c3 = 3`).
-/

abbrev W := List Nat

inductive Sym where
  | push | skip | pop0 | pop1
deriving BEq, Inhabited

def allSyms : List Sym := [.push, .skip, .pop0, .pop1]
def nz : List Nat := [1, 2, 3]

def words : Nat → List W
  | 0 => [[]]
  | k + 1 => nz.flatMap fun c => (words k).map (c :: ·)

def gwords : Nat → List (List Sym)
  | 0 => [[]]
  | k + 1 => allSyms.flatMap fun s => (gwords k).map (s :: ·)

def matchStep : Nat → Sym → List Bool → Option (List Bool)
  | 1, .skip, bs => some bs
  | 2, .push, bs => some (false :: bs)
  | 2, .pop0, false :: bs => some bs
  | 2, .pop1, true :: bs => some bs
  | 3, .push, bs => some (true :: bs)
  | 3, .pop0, true :: bs => some bs
  | 3, .pop1, false :: bs => some bs
  | _, _, _ => none

def run : List Bool → W → List Sym → Option (List Bool)
  | S, [], [] => some S
  | S, e :: es, s :: u => (matchStep e s S).bind fun S' => run S' es u
  | _, _, _ => none

def matchg (x : W) (w : List Sym) : Bool := run [] x w == some []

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

/-- A chromogram for `x` all of whose matches lie in `S`. -/
def witness (n : Nat) (S : W → Bool) (x : W) : Option (List Sym) :=
  (gwords n).find? fun w => matchg x w && (words n).all fun y => !matchg y w || S y

/-- Largest Kempe-closed set of proper `n`-traces avoiding `ext`. -/
partial def residual (n : Nat) (ext : W → Bool) : List W :=
  let rec go (S : List W) : List W :=
    let mem := fun y => S.contains y
    let S' := S.filter fun x => perms.all (fun g => mem (x.map g)) && (witness n mem x).isSome
    if S'.length == S.length then S else go S'
  go ((words n).filter fun x => proper n x && !ext x)

def setTable (n : Nat) (S : W → Bool) : List (W × List Sym) :=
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

def caseOK (kB kS : Nat) (rel : W → W → Bool) (eB eS : W) (uB uS : List Sym) (X : Xf) : Bool :=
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


-- `findSome?` returning the pair
def findPair (kS : Nat) (rel : W → W → Bool) (kB : Nat) (eB eS : W) (uB : List Sym) :
    Option (List Sym × Xf) :=
  (gwords kS).findSome? fun uS => match run [] eS uS with
    | none => none
    | some SS => ((xfs SS.length).find? fun X => caseOK kB kS rel eB eS uB uS X).map (uS, ·)

def fcTable' (kB kS : Nat) (rel : W → W → Bool) : List ((W × W × List Sym) × (List Sym × Xf)) :=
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

/-! ### Output -/

def colL (w : W) : String := "[" ++ ", ".intercalate (w.map fun c => ".c" ++ toString c) ++ "]"
def symL (u : List Sym) : String :=
  "[" ++ ", ".intercalate (u.map fun s => match s with
    | .push => ".push" | .skip => ".skip" | .pop0 => ".pop0" | .pop1 => ".pop1") ++ "]"
def boolL (M : List Bool) : String := "[" ++ ", ".intercalate (M.map toString) ++ "]"

def setDef (name : String) (rows : List (W × List Sym)) : String :=
  "def " ++ name ++ " : List (List Color × Chromogram) := [\n" ++
    ",\n".intercalate (rows.map fun (x, w) => "  (" ++ colL x ++ ", " ++ symL w ++ ")") ++ "]\n\n"

def fcDef (name : String) (rows : List ((W × W × List Sym) × (List Sym × Xf))) : String :=
  "def " ++ name ++
    " : List ((List Color × List Color × Chromogram) × (Chromogram × (List Bool × Option (ℕ × Bool)))) := [\n" ++
    ",\n".intercalate (rows.map fun ((eB, eS, uB), (uS, X)) =>
      "  ((" ++ colL eB ++ ", " ++ colL eS ++ ", " ++ symL uB ++ "), (" ++ symL uS ++ ", (" ++
        boolL X.M ++ ", " ++ (match X.mg with
          | none => "none"
          | some (d, c) => "some (" ++ toString d ++ ", " ++ toString c ++ ")") ++ ")))") ++ "]\n\n"

def main : IO Unit := do
  let wt := residual 6 triadB
  let wtSet := fun y => wt.contains y
  let wp := setTable 5 wpB
  let wtT := setTable 6 wtSet
  let hx := setTable 6 hexB
  let h1 := setTable 6 h1B
  let f1 := fcTable' 2 3 rel1
  let f2 := fcTable' 3 2 rel2
  let fS := fcTable' 1 2 relS
  IO.eprintln s!"W_P {wp.length}, W_T {wtT.length} (residual {wt.length}), hex {hx.length}, h1 {h1.length}, fc1 {f1.length}, fc2 {f2.length}, fcS {fS.length}"
  IO.print ("import FourColor.Chromogram\n\n" ++
    "/-! Witness tables written by `GenTables` at build time; the kernel re-checks each one where it is\n" ++
    "used. -/\n\nnamespace FourColor\nnamespace Stromquist\nnamespace Gen\n\nopen Color\n\n" ++
    setDef "wpTable" wp ++ setDef "wtTable" wtT ++ setDef "hexTable" hx ++ setDef "h1Table" h1 ++
    fcDef "wit1Raw" f1 ++ fcDef "wit2Raw" f2 ++ fcDef "witSRaw" fS ++
    "end Gen\nend Stromquist\nend FourColor\n")
