/-! # Class automata of the odd-hub game (wheel `5 6^m`, `m` even `≥ 4`), on `Nat` keys

Ring positions in the A9 frame: `(corner inner)^m a`, one syllable per block: a hexagon block's inner position is
its private (tagged); a pentagon pair's is the pair's middle corner (untagged), read as TWO syllables `c x v x`
with a virtual corner `v` of any color (`bernhart78a/odd/pairs/PLAN_PAIRS.md`). Corners and `a` are untagged
(colors: feet `0`, `a = 1`). Each class is a *syllable automaton* written in GAME colors (`xor 1` of the frame
colors; the game frame reads `a` first, see `bernhart78a/odd/final/game.py`), wrapped into the frame by `wrapRaw`:
key `0` = start, key `1` = accepted (after `a`), `2 + 8 q` = before a corner in syllable state `q`,
`3 + 2 (cc + 4 q)` = after corner color `cc`.

Classes (index, name, round): 0 A1 1, 1 B 1, 2 K1 1, 3 F1 1, 4 TZ2 1, 5 K2 2, 6 P21n 2, 7 P21q 2, 8 D1 3,
9 E 3, 10 Dm 4. The contract classes 0, 1, 8, 10 share the automaton `Wc` (privates' run structure) and differ
in acceptance; their live states are given by `handLive`. The other classes are trimmed by a generated live
list. Nothing here is trusted: the kernel checks the generated certificates and labels against these
definitions, and the cover of the contract words is proved by hand (`SymT.OddWord`). -/
namespace OddCls

/-! ### The frame wrapper -/

def okCorner (delta : Nat → Nat → Nat → List Nat) (q c : Nat) : Bool :=
  (List.range 4).any fun pc => !(delta q (c ^^^ 1) pc).isEmpty

def ph0 (delta : Nat → Nat → Nat → List Nat) (acc : Nat → Bool) (q c : Nat) (t : Bool) : List Nat :=
  if t then [] else
    (if okCorner delta q c then [3 + 2 * (c + 4 * q)] else []) ++ (if c == 1 && acc q then [1] else [])

def wrapRaw (delta : Nat → Nat → Nat → List Nat) (acc : Nat → Bool) (k c : Nat) (t : Bool) : List Nat :=
  if k == 1 then [] else
  if k == 0 then ph0 delta acc 0 c t else
  let m := k - 2
  if m % 2 == 0 then ph0 delta acc (m / 8) c t
  else if t then (delta (m / 8) (m / 2 % 4 ^^^ 1) (c ^^^ 1)).map (fun q2 => 2 + 8 * q2)
  else (((delta (m / 8) (m / 2 % 4 ^^^ 1) (c ^^^ 1)).flatMap fun q1 =>
      (List.range 4).flatMap fun v => delta q1 v (c ^^^ 1)).map (fun q2 => 2 + 8 * q2)).eraseDups

/-! ### `Wc`: the contract words; `q = cnt + 6 d`

`cnt` counts syllables (`0 … 5`, then `4, 5, 4, …`), `d` the shape of the private colors `y` (frame colors):
0 start, 1 `1` (one), 2 `1^j` (j odd ≥ 3), 3 `1^j` (j even ≥ 2), 4 other,
`5 + (v - 2) + 2 (vc - 1) + 8 jb` = `1^j v^vc` with `j` odd (`jb = 1` iff `j ≥ 3`), `vc` = 1, 2, odd ≥ 3, even ≥ 4. -/

def incv (v : Nat) : Nat := if v == 4 then 3 else v + 1
def vkey (v vc jb : Nat) : Nat := 5 + (v - 2) + 2 * (vc - 1) + 8 * jb

def wcD (d y : Nat) : Nat :=
  if d == 0 then (if y == 1 then 1 else 4)
  else if d == 1 || d == 2 then (if y == 1 then 3 else if y == 2 || y == 3 then vkey y 1 (d - 1) else 4)
  else if d == 3 then (if y == 1 then 2 else 4)
  else if d == 4 then 4
  else
    let e := d - 5
    if y == 2 + e % 2 then vkey (2 + e % 2) (incv (1 + e / 2 % 4)) (e / 8) else 4

def wcDelta (q cc pc : Nat) : List Nat :=
  if cc != 1 then [] else
  let y := pc ^^^ 1
  if y == 0 then [] else [(if q % 6 < 5 then q % 6 + 1 else 4) + 6 * wcD (q / 6) y]

/-- acceptance of the contract classes: kind 0 A1, 1 B, 2 D1, 3 Dm -/
def wcAcc (kind q : Nat) : Bool :=
  q % 6 == 4 &&
  (let d := q / 6
   if d < 5 then kind == 0 else
   let e := d - 5; let v := 2 + e % 2; let vc := 1 + e / 2 % 4; let jb := e / 8
   if kind == 0 then !(vc == 1 || vc == 3)
   else if kind == 1 then v == 3 && vc == 1
   else if kind == 2 then v == 3 && vc == 3 && jb == 0
   else v == 3 && vc == 3 && jb == 1)

/-- the `d` values a run of an accepted word may visit (B, D1, Dm) -/
def dLive (kind d : Nat) : Bool :=
  if kind == 1 then d ≤ 3 || d == vkey 3 1 0 || d == vkey 3 1 1
  else if kind == 2 then d ≤ 1 || (5 ≤ d && d < 13 && (d - 5) % 2 == 1)
  else d ≤ 3 || (13 ≤ d && d < 21 && (d - 5) % 2 == 1)

/-! ### Landing classes (game colors) -/

/-- K1 (`first = 2`) and K2 (`first = 0`): syllables `(1,first) (1,2) ((0,2)(0,2))^+` -/
def kD (first q cc pc : Nat) : List Nat :=
  if q == 0 then (if cc == 1 && pc == first then [1] else [])
  else if q == 1 then (if cc == 1 && pc == 2 then [2] else [])
  else if q == 2 || q == 4 then (if cc == 0 && pc == 2 then [3] else [])
  else if q == 3 then (if cc == 0 && pc == 2 then [4] else [])
  else []

/-- the Phi words: corners `1, 3, 3, …`, privates `0^j` (j odd ≥ 3), then a suffix over `{1, 2}` of odd length ≥ 3
read by a suffix automaton; `q < 4`: `u n`, else `4 + (k - 1) + 3 ps` -/
def phiDelta (ps0 : Nat) (pstep : Nat → Nat → Nat) (q cc pc : Nat) : List Nat :=
  if q < 4 then
    if cc != (if q == 0 then 1 else 3) then []
    else if pc == 0 then [if q < 3 then q + 1 else 2]
    else if (pc == 1 || pc == 2) && q == 3 then [4 + 3 * pstep ps0 pc]
    else []
  else
    let k := 1 + (q - 4) % 3
    if cc != 3 || !(pc == 1 || pc == 2) then [] else
    [4 + ((if k < 3 then k + 1 else 2) - 1) + 3 * pstep ((q - 4) / 3) pc]

def phiAcc (pacc : Nat → Bool) (q : Nat) : Bool := decide (4 ≤ q) && (q - 4) % 3 == 2 && pacc ((q - 4) / 3)

/-- E: the suffix is all 2s -/
def eStep (s y : Nat) : Nat := if s == 1 || y == 1 then 1 else 0
/-- first and last letter, `s = first + 3 last` -/
def p21Step (s y : Nat) : Nat := (if s % 3 == 0 then y else s % 3) + 3 * y
/-- parity-pure runs: `0` start, `1` dead, `2 + par` first run of 2s, `4 + 2 (cur - 1) + par` later runs -/
def qStep (s y : Nat) : Nat :=
  if s == 0 then (if y == 2 then 3 else 1)
  else if s == 1 then 1
  else if s == 2 || s == 3 then (if y == 2 then 2 + ((s - 2) ^^^ 1) else if s == 3 then 5 else 1)
  else
    let cur := 1 + (s - 4) / 2; let par := (s - 4) % 2
    if y == cur then 4 + 2 * (cur - 1) + (par ^^^ 1) else if par == 0 then 4 + 2 * (y - 1) + 1 else 1
def pqStep (s y : Nat) : Nat := p21Step (s % 9) y + 9 * qStep (s / 9) y
def p21Acc (s : Nat) : Bool := s == 5
def qAcc (s : Nat) : Bool := s == 4

/-- the level-1 suffixes (minimal DFA, 10 states, from exact levels; `bernhart78a/odd/c/dfasat.py`) -/
def f1Step (s y : Nat) : Nat :=
  match s, y with
  | 0, 1 => 7 | 0, _ => 1 | 1, 1 => 9 | 1, _ => 4 | 2, 1 => 7 | 2, _ => 6 | 3, 1 => 5 | 3, _ => 7
  | 4, 1 => 8 | 4, _ => 7 | 5, 1 => 8 | 5, _ => 3 | 6, 1 => 8 | 6, _ => 6 | 7, 1 => 2 | 7, _ => 4
  | 8, 1 => 8 | 8, _ => 6 | 9, 1 => 7 | _, _ => 3
def f1Acc (s : Nat) : Bool := s == 0 || s == 1 || s == 4 || s == 5 || s == 6 || s == 9

/-- TZ2: zones of `{0,2}` and of `1`s; `0` start, `1 … 5` first zone, `6 + par` a `1` zone, `8 + par` a later zone -/
def tzD (q cc pc : Nat) : List Nat :=
  if q == 0 then (if cc == 1 && pc == 2 then [1] else []) else
  if cc != 3 then [] else
  if q ≤ 5 then
    (if pc == 0 || pc == 2 then [if q == 5 then 4 else q + 1] else if pc == 1 && q == 4 then [7] else [])
  else if q ≤ 7 then
    (if pc == 1 then [6 + ((q - 6) ^^^ 1)] else if (pc == 0 || pc == 2) && q == 6 then [9] else [])
  else if q ≤ 9 then
    (if pc == 0 || pc == 2 then [8 + ((q - 8) ^^^ 1)] else if pc == 1 && q == 8 then [7] else [])
  else []

/-! ### The classes -/

def delta (i : Nat) : Nat → Nat → Nat → List Nat :=
  if i == 0 || i == 1 || i == 8 || i == 10 then wcDelta
  else if i == 2 then kD 2 else if i == 5 then kD 0
  else if i == 3 then phiDelta 0 f1Step
  else if i == 4 then tzD
  else if i == 6 || i == 7 then phiDelta 0 pqStep
  else phiDelta 0 eStep

def sacc (i q : Nat) : Bool :=
  if i == 0 then wcAcc 0 q else if i == 1 then wcAcc 1 q else if i == 8 then wcAcc 2 q
  else if i == 10 then wcAcc 3 q
  else if i == 2 || i == 5 then q == 4
  else if i == 3 then phiAcc f1Acc q
  else if i == 4 then q == 6
  else if i == 6 then phiAcc (fun s => p21Acc (s % 9) && !qAcc (s / 9)) q
  else if i == 7 then phiAcc (fun s => p21Acc (s % 9) && qAcc (s / 9)) q
  else phiAcc (· == 0) q

def isContract (i : Nat) : Bool := i == 0 || i == 1 || i == 8 || i == 10

/-- live keys of the contract classes -/
def handLive (i k : Nat) : Bool :=
  k == 1 || i == 0 || dLive (if i == 1 then 1 else if i == 8 then 2 else 3) ((k - 2) / 8 / 6)

def rawStep (i k c : Nat) (t : Bool) : List Nat := wrapRaw (delta i) (sacc i) k c t

/-- the class automaton: raw steps into live keys (`live i` = generated live list of a landing class) -/
def cstepN (live : Nat → List Nat) (i k c : Nat) (t : Bool) : List Nat :=
  (rawStep i k c t).filter fun k' => if isContract i then handLive i k' else (live i).contains k'

def NCLS : Nat := 11
def land (i : Nat) : List Nat :=
  if i == 5 then [2] else if i == 6 then [3] else if i == 7 then [4] else if i == 8 then [5]
  else if i == 9 then [6, 7] else if i == 10 then [9] else []
def round (i : Nat) : Nat :=
  if i ≤ 4 then 1 else if i ≤ 7 then 2 else if i ≤ 9 then 3 else 4
/-- the pairing of the class step: skip letter `skip i + 1` -/
def skip (i : Nat) : Nat :=
  if i == 0 || i == 2 || i == 8 then 0 else if i == 4 || i == 6 || i == 9 then 2 else 1

/-- the color permutation (index) that renames the class's skip letter to `c1` (the solver's renaming) -/
def rho (i : Nat) : Nat := if skip i == 0 then 0 else if skip i == 1 then 2 else 3

/-! ### Color permutations on `Nat` (order of `FourColor.EdgePerm`: e123 e132 e213 e231 e312 e321) -/

def permN (p c : Nat) : Nat :=
  if c == 0 then 0 else
  match p with
  | 1 => if c == 1 then 1 else if c == 2 then 3 else 2
  | 2 => if c == 1 then 2 else if c == 2 then 1 else 3
  | 3 => if c == 1 then 2 else if c == 2 then 3 else 1
  | 4 => if c == 1 then 3 else if c == 2 then 1 else 2
  | 5 => if c == 1 then 3 else if c == 2 then 2 else 1
  | _ => c
def invP (p : Nat) : Nat := if p == 3 then 4 else if p == 4 then 3 else p

/-- keys of the copies in a target automaton -/
def OFF : Nat := 1024
def ckey (p j q : Nat) : Nat := OFF + p + 6 * (j + 16 * q)

end OddCls
