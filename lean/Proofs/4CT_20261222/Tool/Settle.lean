module

public section

/-!
# Search for the second round of a share rule

A code excludes classes: five bits for every letter. `Tool.settle` finds for a code `J` a way to split letters until every set of words is
settled: no pattern of `R` can fit, or the patterns `P` that can fit are at most `T` more than the patterns `G` that do, or a pattern of
`C` fits. Nothing here is trusted.
-/
namespace Tool

inductive STree where
  | quiet
  | low
  | red
  | split (u : Nat) (a b c d e : STree)
deriving Inhabited

/-- a code in four pieces of twelve letters -/
structure Code where
  (a b c d : UInt64)
deriving Inhabited

def codeOf (K : Nat) : Code :=
  let p (i : Nat) := ((K >>> (60 * i)) % 2 ^ 60).toUInt64
  ⟨p 0, p 1, p 2, p 3⟩

/-- some letter has all five classes excluded -/
@[inline] def full (x : UInt64) : Bool :=
  (0x0084210842108421 : UInt64) &&& x &&& (x >>> 1) &&& (x >>> 2) &&& (x >>> 3) &&& (x >>> 4) != 0

/-- some word fits both codes -/
@[inline] def meets (J K : Code) : Bool := !(full (J.a ||| K.a) || full (J.b ||| K.b) || full (J.c ||| K.c) || full (J.d ||| K.d))

/-- every word that fits `J` fits `K` -/
@[inline] def fits (J K : Code) : Bool := K.a ||| J.a == J.a && K.b ||| J.b == J.b && K.c ||| J.c == J.c && K.d ||| J.d == J.d

/-- one more for every letter where `K` excludes a class that `J` does not -/
def asks (J K : UInt64) (o : Nat) (cnt : Array Nat) : Array Nat := Id.run do
  let mut x := K &&& (J ^^^ 0xffffffffffffffff)
  let mut u := o
  let mut cnt := cnt
  while x != 0 do
    if x &&& 31 != 0 then cnt := cnt.modify u (· + 1)
    x := x >>> 5
    u := u + 1
  return cnt

partial def settle (n T : Nat) (J : Nat) (R P G C : Array Code) : Option STree := Id.run do
  let j := codeOf J
  let R := R.filter (meets j)
  if R.isEmpty then return some .quiet
  let C := C.filter (meets j)
  if C.any (fits j) then return some .red
  let P := P.filter (meets j)
  let G := G.filter (meets j)
  let sure := G.foldl (fun x K => if fits j K then x + 1 else x) 0
  if P.size ≤ sure + T then return some .low
  -- the letter that most patterns still ask for
  let mut cnt := Array.replicate 48 0
  for A in [P, G] do
    for K in A do
      cnt := asks j.d K.d 36 (asks j.c K.c 24 (asks j.b K.b 12 (asks j.a K.a 0 cnt)))
  let mut m := 0
  for u in [0:5 * n] do if cnt[u]! > cnt[m]! then m := u
  if cnt[m]! == 0 then return none
  let mut o := #[]
  for k in [0:5] do
    if J.testBit (5 * m + k) then o := o.push .quiet
    else match settle n T (J ||| ((31 ^^^ (1 <<< k)) <<< (5 * m))) R P G C with
      | none => return none
      | some t => o := o.push t
  return some (.split m o[0]! o[1]! o[2]! o[3]! o[4]!)

partial def STree.size : STree → Nat
  | .split _ a b c d e => 1 + a.size + b.size + c.size + d.size + e.size
  | _ => 1
end Tool
