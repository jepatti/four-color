module

public section

/-!
# Weights for the counting step

When Kempe rounds stop, a counting step can remove more words (`FCT.Bulk.Kit.count`). It needs a weight: a number for every word, such that

* no chain has a negative sum (chains are taken for color 1, and only those whose words are all live),
* no live word has a positive sum over its relabelings,
* some unwanted word has a negative sum. This is the one that is removed.

This is a linear program. `weight` solves it approximately, by steps that only multiply by the matrix (a primal-dual method with restarts).
The costs are perturbed, so that there is a single best solution, a corner with small denominators; rounding a multiple of it gives whole numbers,
and these are tested exactly. Nothing here is trusted: the kernel checks the weight that comes out.

A word of `n + 1` edges is the number with base-3 digits `color - 1` of the first `n` edges; the last color follows from the others.
-/
namespace Plan

/-- What the weights have to satisfy. The unknowns are the live words, taken up to an exchange of colors 2 and 3. -/
structure Prog where
  /-- the word of an unknown, and the same word with colors 2 and 3 exchanged -/
  word : Array (Nat × Nat)
  /-- row `i`, a chain, has the unknowns `ix[ptr[i]], …, ix[ptr[i + 1] - 1]` -/
  ptr : Array Nat
  ix : Array Nat
  /-- the class of an unknown under relabeling, and how often it counts there -/
  orb : Array Nat
  mult : Array Nat
  /-- the classes of unwanted words -/
  want : Array Bool

/-- all non-crossing pairings of `a, …, b - 1` -/
partial def pairings (a b : Nat) : List (List (Nat × Nat)) :=
  if a ≥ b then [[]] else (List.range ((b - a) / 2)).flatMap fun i =>
    let j := a + 1 + 2 * i
    (pairings (a + 1) j).flatMap fun x => (pairings (j + 1) b).map fun y => (a, j) :: (x ++ y)

def bitsOf (N X : Nat) : ByteArray := Id.run do
  let mut o := ByteArray.emptyWithCapacity N
  for b in [0:N / 512 + 1] do
    let x := (X >>> (512 * b)) &&& (2 ^ 512 - 1)
    for i in [0:min 512 (N - 512 * b)] do o := o.push (if x.testBit i then 1 else 0)
  return o

def prog (n live unwanted : Nat) : Prog := Id.run do
  let N := 3 ^ n
  let L := bitsOf N live; let U := bitsOf N unwanted
  let pow := (Array.range n).map (3 ^ ·)
  let relabel (w : Nat) (p : Array Nat) : Nat := Id.run do
    let mut r := 0; let mut w := w
    for q in pow do r := r + p[w % 3]! * q; w := w / 3
    return r
  let mut id := Array.replicate N N
  let mut word := #[]
  for w in [0:N] do
    if L.get! w == 1 && id[w]! == N then
      let v := relabel w #[0, 2, 1]
      id := (id.set! w word.size).set! v word.size; word := word.push (w, v)
  let mut orb := Array.replicate word.size word.size
  let mut mult := Array.replicate word.size 0
  let mut want := #[]
  for x in [0:word.size] do
    if orb[x]! == word.size then
      let six := #[#[0, 1, 2], #[1, 0, 2], #[1, 2, 0]].map fun p => relabel word[x]!.1 p
      let mut u := false
      for w in six do
        let y := id[w]!
        orb := orb.set! y want.size; mult := mult.modify y (· + 1); u := u || U.get! w == 1
      want := want.push u
  let pr := (Array.range ((n + 1) / 2 + 1)).map fun m => (pairings 0 (2 * m)).toArray.map List.toArray
  let mut ptr := #[0]; let mut ix := #[]
  for x in [0:word.size] do
    -- the change of the word when an edge of color 2 or 3 gets the other one
    let mut d : Array Int := #[]; let mut w := word[x]!.1; let mut last := 0
    for q in pow do
      let c := w % 3; w := w / 3; last := last ^^^ (c + 1)
      if c == 1 then d := d.push q else if c == 2 then d := d.push (-(q : Int))
    if last != 1 then d := d.push 0
    let m := d.size / 2
    for M in pr[m]! do
      let mut S : Array Int := #[(word[x]!.1 : Int)]; let mut ok := true
      for j in [0:m - 1] do
        if ok then
          let (a, b) := M[j]!; let e := d[a]! + d[b]!
          for s in S do
            let y := id[(s + e).toNat]!
            if y == N || y < x then ok := false; break
            S := S.push (s + e)
      if ok then
        for s in S do ix := ix.push id[s.toNat]!
        ptr := ptr.push ix.size
  return ⟨word, ptr, ix, orb, mult, want⟩

/-! The loops that take the time, written as recursions so that they run without allocating. -/

partial def rowSum (ix : Array Nat) (t : FloatArray) (j e : Nat) (s : Float) : Float :=
  if j < e then rowSum ix t (j + 1) e (s + t.get! ix[j]!) else s

partial def rowAdd (ix : Array Nat) (v : Float) (j e : Nat) (t : FloatArray) : FloatArray :=
  if j < e then let y := ix[j]!; rowAdd ix v (j + 1) e (t.set! y (t.get! y + v)) else t

/-- adds the chains with prices `u` -/
partial def scatter (P : Prog) (r u : FloatArray) (i : Nat) (t : FloatArray) : FloatArray :=
  if i < u.size then
    let v := u.get! i
    scatter P r u (i + 1) (if v == 0 then t else rowAdd P.ix (v * r.get! i) P.ptr[i]! P.ptr[i + 1]! t)
  else t

/-- the new prices of the chains -/
partial def prices (P : Prog) (r t : FloatArray) (si : Float) (i : Nat) (u us : FloatArray) : FloatArray × FloatArray :=
  if i < u.size then
    let v := max 0 (u.get! i - si * (r.get! i * rowSum P.ix t P.ptr[i]! P.ptr[i + 1]! 0))
    prices P r t si (i + 1) (u.set! i v) (us.set! i (us.get! i + v))
  else (u, us)

/-- the new weight, its running sum, and twice the new weight less the old one, scaled back -/
partial def move (t c cs : FloatArray) (ta : Float) (y : Nat) (x xs z : FloatArray) : FloatArray × FloatArray × FloatArray :=
  if y < x.size then
    let w := x.get! y; let v := w + ta * t.get! y; let h := ta * c.get! y
    let v := if v > h then v - h else if v < -h then v + h else 0
    move t c cs ta (y + 1) (x.set! y v) (xs.set! y (xs.get! y + v)) (z.set! y ((2 * v - w) * cs.get! y))
  else (x, xs, z)

/-- `D` times the weight in whole numbers, if all of it is within `tol` of whole numbers -/
partial def whole (x cs : FloatArray) (D tol : Float) (j : Nat) (y : Array Int) : Option (Array Int) :=
  if j < x.size then
    let v := x.get! j * cs.get! j * D; let r := v.round
    if (v - r).abs > tol then none else whole x cs D tol (j + 1) (y.push r.toInt64.toInt)
  else some y

/-- the exact test -/
def Prog.ok (P : Prog) (y : Array Int) (goal : Nat → Bool) : Bool := Id.run do
  let mut o : Array Int := Array.replicate P.want.size 0
  for x in [0:y.size] do
    if y[x]! != 0 then o := o.modify P.orb[x]! (· + P.mult[x]! * y[x]!)
  unless o.all (· ≤ 0) && (Array.range o.size).any (fun k => o[k]! < 0 && goal k) do return false
  for i in [0:P.ptr.size - 1] do
    let mut s : Int := 0
    for j in [P.ptr[i]!:P.ptr[i + 1]!] do s := s + y[P.ix[j]!]!
    if s < 0 then return false
  return true

/-- A weight that removes a word of a class in `goal`, after at most `maxIt` steps. `seed` varies the costs. -/
def Prog.solve (P : Prog) (goal : Nat → Bool) (seed maxIt : Nat) : Option (Array Int) := Id.run do
  let N := P.word.size; let K := P.ptr.size - 1; let O := P.want.size
  let zero (k : Nat) := FloatArray.mk (Array.replicate k (0 : Float))
  let one (k : Nat) := FloatArray.mk (Array.replicate k (1 : Float))
  let g := (Array.range O).map goal
  let mu := FloatArray.mk (P.mult.map Nat.toFloat)
  -- row and column factors that bring the norm of the matrix down to 1
  let mut rk := one K; let mut ro := one O; let mut rg := 1.0; let mut cs := one N
  for z in [0:8] do
    let add (a b : Float) := if z == 7 then a + b else max a b
    let mut mk := zero K; let mut mo := zero O; let mut mg := 0.0; let mut mc := zero N
    for i in [0:K] do
      let r := rk.get! i; let mut s := 0.0
      for j in [P.ptr[i]!:P.ptr[i + 1]!] do
        let x := P.ix[j]!; let v := r * cs.get! x
        s := add s v; mc := mc.set! x (add (mc.get! x) v)
      mk := mk.set! i s
    for x in [0:N] do
      let o := P.orb[x]!; let v := mu.get! x * cs.get! x
      mo := mo.set! o (add (mo.get! o) (v * ro.get! o)); mc := mc.set! x (add (mc.get! x) (v * ro.get! o))
      if g[o]! then mg := add mg (v * rg); mc := mc.set! x (add (mc.get! x) (v * rg))
    for i in [0:K] do rk := rk.set! i (rk.get! i / (mk.get! i).sqrt)
    for i in [0:O] do ro := ro.set! i (ro.get! i / (mo.get! i).sqrt)
    rg := rg / mg.sqrt
    for x in [0:N] do cs := cs.set! x (cs.get! x / (mc.get! x).sqrt)
  let mut c := zero N; let mut rnd := seed + 1
  for x in [0:N] do
    rnd := (rnd * 1103515245 + 12345) % 2147483648
    c := c.set! x (cs.get! x * (1 + (rnd / 65536).toFloat / 65536))
  -- `x` is the scaled weight, `u` the prices of the rows; both also averaged since the last restart
  let mut x := zero N; let mut uk := zero K; let mut uo := zero O; let mut ug := 0.0
  let mut xs := x; let mut ks := uk; let mut os := uo; let mut gs := 0.0
  let mut x0 := x; let mut k0 := uk; let mut o0 := uo; let mut g0 := 0.0
  let mut om := 1.0; let mut last := 0.0; let mut prev := 0.0; let mut k := 0
  -- the transpose of the matrix times the prices, and the class sums of a weight that is scaled back
  let mulT (uk uo : FloatArray) (ug : Float) (t : FloatArray) : FloatArray := Id.run do
    let mut t := scatter P rk uk 0 t
    let w := Id.run do
      let mut w := uo
      for o in [0:O] do w := w.set! o (uo.get! o * ro.get! o + if g[o]! then ug * rg else 0)
      return w
    for y in [0:N] do t := t.set! y (cs.get! y * (t.get! y - mu.get! y * w.get! P.orb[y]!))
    return t
  let sums (t : FloatArray) : FloatArray := Id.run do
    let mut b := zero O
    for y in [0:N] do let o := P.orb[y]!; b := b.set! o (b.get! o - mu.get! y * t.get! y)
    return b
  let goalSum (b : FloatArray) : Float := Id.run do
    let mut e := 0.0
    for o in [0:O] do if g[o]! then e := e + b.get! o
    return e * rg
  let err (x uk uo : FloatArray) (ug om : Float) : Float := Id.run do
    let mut z := zero N
    for y in [0:N] do z := z.set! y (x.get! y * cs.get! y)
    let b := sums z; let e := goalSum b; let t := mulT uk uo ug (zero N)
    let mut p := 0.0; let mut d := 0.0; let mut v := 0.0
    for i in [0:K] do
      let s := rk.get! i * rowSum P.ix z P.ptr[i]! P.ptr[i + 1]! 0
      if s < 0 then p := p + s * s
    for o in [0:O] do
      let s := ro.get! o * b.get! o
      if s < 0 then p := p + s * s
    if e < rg then p := p + (rg - e) * (rg - e)
    for y in [0:N] do
      let q := (t.get! y).abs - c.get! y
      if q > 0 then d := d + q * q
      v := v + c.get! y * (x.get! y).abs
    return (om * p + d / om + (v - rg * ug) * (v - rg * ug)).sqrt
  for it in [1:maxIt + 1] do
    k := k + 1
    let t := mulT uk uo ug (zero N); let si := 0.95 * om
    let (x', xs', z) := move t c cs (0.95 / om) 0 x xs t
    x := x'; xs := xs'
    let b := sums z; let e := goalSum b
    let (uk', ks') := prices P rk z si 0 uk ks
    uk := uk'; ks := ks'
    for i in [0:O] do
      let v := max 0 (uo.get! i - si * (ro.get! i * b.get! i)); uo := uo.set! i v; os := os.set! i (os.get! i + v)
    ug := max 0 (ug + si * (rg - e)); gs := gs + ug
    if it % 100 == 0 then
      let f := 1 / k.toFloat; let sc (a : FloatArray) := FloatArray.mk (a.data.map (· * f))
      let xa := sc xs; let ka := sc ks; let oa := sc os; let ga := gs * f
      let e1 := err xa ka oa ga om; let e2 := err x uk uo ug om
      let avg := e1 < e2; let e := min e1 e2
      if last == 0 then last := e
      -- a multiple of the weight that is close to whole numbers
      let w := if avg then xa else x
      for D in [1:61] do
        if let some y := whole w cs D.toFloat 0.2 0 (Array.emptyWithCapacity N) then
          if P.ok y goal then return some y
      if e < 0.2 * last || (e < 0.8 * last && e > prev && prev > 0) || k.toFloat > 0.36 * it.toFloat then
        if avg then x := xa; uk := ka; uo := oa; ug := ga
        let dist (s : Float) (a b : FloatArray) : Float := Id.run do
          let mut s := s
          for i in [0:a.size] do let v := a.get! i - b.get! i; s := s + v * v
          return s
        let dx := dist 0 x x0; let du := dist (dist ((ug - g0) * (ug - g0)) uk k0) uo o0
        if dx > 1e-20 && du > 1e-20 then om := ((du / dx).sqrt * om).sqrt
        x0 := x; k0 := uk; o0 := uo; g0 := ug
        xs := zero N; ks := zero K; os := zero O; gs := 0; k := 0; last := e; prev := 0
      else prev := e
  return none

/-- A weight for one counting step, as a list of words with their numbers; all others have 0. Tries in turn one unwanted
class and all of them together, each time from other costs. -/
def weight (n live unwanted : Nat) : Option (List (Nat × Int)) := Id.run do
  let P := prog n live unwanted
  let W := (Array.range P.want.size).filter (P.want[·]!)
  if W.isEmpty then return none
  for i in [0:24] do
    let t := W[(i * 7919 + 13) % W.size]!
    let r := if i % 2 == 0 then P.solve (· == t) i 8000 else P.solve (P.want[·]!) i 20000
    if let some y := r then
      return some <| (List.range y.size).flatMap fun x =>
        let v : Int := y[x]!; let (a, b) := P.word[x]!
        if v == 0 then [] else if a == b then [(a, v)] else [(a, v), (b, v)]
  return none

end Plan
