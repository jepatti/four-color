/-!
# Core-only copy of the checker's computable definitions (for the compiled generator)

Verbatim copies of the definitions in `Heesch/Dis/*.lean` that the case-tree generator runs
(fast patches, deductions, the rule's view programs, the leaf bound, the canonical-root test),
without Mathlib so that they compile to native code.  Nothing here is trusted: the generator only
writes certificate text, and the kernel checks that text with the original definitions.
-/

namespace HG

local notation "ℕ" => Nat
local notation "ℚ" => Rat

/-- `List.rotate` -/
def rot {α : Type} (l : List α) (n : Nat) : List α :=
  let k := n % l.length
  l.drop k ++ l.take k

-- from Patch.lean
inductive L3 | e | f | fi
  deriving DecidableEq, Repr

-- from Patch.lean
def L3.inv : L3 → L3 | .e => .e | .f => .fi | .fi => .f

-- from Patch.lean
def nodeRel : List L3 := [.fi, .e, .fi, .e, .fi, .e]

-- from Patch.lean
def invRev (w : List L3) : List L3 := (w.reverse).map L3.inv

-- from Rule.lean
inductive Q (α : Type) where
  | pure : α → Q α
  | ask : List L3 → (ℕ → Q α) → Q α

-- from Rule.lean
def Q.bind {α β : Type} : Q α → (α → Q β) → Q β
  | .pure a, f => f a
  | .ask w k, f => .ask w fun n => (k n).bind f

instance : Monad Q where
  pure := .pure
  bind := Q.bind

-- from Rule.lean
def askQ (w : List L3) : Q ℕ := .ask w .pure

-- from Rule.lean
def Q.run {α : Type} (O : List L3 → Option ℕ) : Q α → Option α
  | .pure a => some a
  | .ask w k => (O w).bind fun n => (k n).run O

-- from Rule.lean
/-- Ask everything relative to the dart reached by `p`. -/
def Q.shift {α : Type} (p : List L3) : Q α → Q α
  | .pure a => .pure a
  | .ask w k => .ask (p ++ w) fun n => (k n).shift p

-- from RuleDef.lean
def nW (k : ℕ) : List L3 := (List.replicate k [L3.fi, L3.e]).flatten

-- from RuleDef.lean
def nbW (i : ℕ) : List L3 := List.replicate i .f ++ [.e]

-- from RuleDef.lean
def wA (k : ℕ) : List L3 := nW k ++ [.e]

-- from RuleDef.lean
def anyQ {α : Type} : List α → (α → Q Bool) → Q Bool
  | [], _ => pure false
  | a :: l, p => do if ← p a then pure true else anyQ l p

-- from RuleDef.lean
def allQ {α : Type} : List α → (α → Q Bool) → Q Bool
  | [], _ => pure true
  | a :: l, p => do if ← p a then allQ l p else pure false

-- from RuleDef.lean
def isQ (w : List L3) (a : ℕ) : Q Bool := do let b ← askQ w; pure (b == a)

-- from RuleDef.lean
/-- A 5-face with two 5-neighbours, or a 5-neighbour with a further 5-neighbour. -/
def bigFiveQ : Q Bool := do
  if ← isQ [] 5 then
    anyQ (List.range 5) fun i => do
      if ← isQ (nbW i) 5 then
        if ← anyQ ((List.range 5).filter (i < ·)) (fun j => isQ (nbW j) 5) then pure true
        else anyQ [1, 2, 3, 4] (fun j => isQ (nbW i ++ nbW j) 5)
      else pure false
  else pure false

-- from RuleDef.lean
def posQ : Q Bool := anyQ [0, 1, 2] fun k => bigFiveQ.shift (nW k)

-- from RuleDef.lean
def tri777Q : Q Bool := allQ [0, 1, 2] fun k => isQ (nW k) 7

-- from RuleDef.lean
/-- Position BFS over 5-faces: one route per face of the cluster, `[]` if five or more faces. -/
def bfsQ : ℕ → List (List L3) → List (List L3 × List ℕ) → Q (List (List L3))
  | 0, _, _ => pure []
  | fuel + 1, R, frontier => do
    let step : List (List L3) × List (List L3 × List ℕ) → (List L3 × List ℕ) →
        Q (List (List L3) × List (List L3 × List ℕ)) := fun acc rp => do
      let mut acc := acc
      for i in rp.2 do
        if acc.1.length < 5 then
          let w := rp.1 ++ nbW i
          if ← isQ w 5 then acc := (acc.1 ++ [w], acc.2 ++ [(w, [2, 3])])
      pure acc
    let (R', nf) ← frontier.foldlM step (R, [])
    if 5 ≤ R'.length then pure []
    else if nf = [] then pure R' else bfsQ fuel R' nf

-- from RuleDef.lean
def routesQ : Q (List (List L3)) := do
  if ← isQ [] 5 then bfsQ 5 [[]] [([], List.range 5)] else pure []

-- from RuleDef.lean
def fam : List (List L3) :=
  [] :: (List.range 5).flatMap fun i => nbW i :: ([2, 3].flatMap fun j =>
    (nbW i ++ nbW j) :: ([2, 3].map fun k => nbW i ++ nbW j ++ nbW k))

-- from RuleDef.lean
def allFiveQ (r : List L3) : Q Bool := allQ (List.range (r.length + 1)) fun j => isQ (r.take j) 5

-- from FTab.lean
inductive NT where
  | nil
  | node (v : Option ℕ) (z o : NT)
  deriving DecidableEq, Repr

namespace NT
open NT

-- from FTab.lean
def val : NT → Option ℕ | nil => none | node v _ _ => v

-- from FTab.lean
def zer : NT → NT | nil => nil | node _ z _ => z

-- from FTab.lean
def one : NT → NT | nil => nil | node _ _ o => o

-- from FTab.lean
/-- Lookup, by structural recursion on the trie (stops at once on an empty subtrie).  Written with
`Nat.beq`, `Nat.mod`, `Nat.div` and `cond` so that the kernel evaluates it with few steps. -/
def get : NT → ℕ → Option ℕ
  | nil, _ => none
  | node v z o, x => cond (Nat.beq x 0) v
      (cond (Nat.beq (Nat.mod x 2) 0) (get z (Nat.div x 2)) (get o (Nat.div x 2)))

-- from FTab.lean
/-- Insertion as evaluated (same function as `setF`, kernel-friendly form). -/
def setB : ℕ → NT → ℕ → ℕ → NT
  | 0, t, _, v => node (some v) t.zer t.one
  | f + 1, t, x, v => cond (Nat.beq x 0) (node (some v) t.zer t.one)
      (cond (Nat.beq (Nat.mod x 2) 0) (node t.val (setB f t.zer (Nat.div x 2) v) t.one)
        (node t.val t.zer (setB f t.one (Nat.div x 2) v)))

-- from FTab.lean
def set (t : NT) (x v : ℕ) : NT := setB x t x v

end NT

-- from FTab.lean
structure FT where
  n : ℕ
  E : NT
  F : NT
  Fi : NT
  A : NT
  P : NT
  deriving DecidableEq, Repr

namespace FT

-- from FTab.lean
def T (t : FT) : L3 → NT | .e => t.E | .f => t.F | .fi => t.Fi

-- from FTab.lean
def setT (t : FT) : L3 → ℕ → ℕ → FT
  | .e, x, y => { t with E := t.E.set x y }
  | .f, x, y => { t with F := t.F.set x y }
  | .fi, x, y => { t with Fi := t.Fi.set x y }

-- from FTab.lean
def setA (t : FT) (x a : ℕ) : FT := { t with A := t.A.set x a }

-- from FTab.lean
def setP (t : FT) (x y : ℕ) : FT := { t with P := t.P.set x y }

end FT

open FT

-- from FTab.lean
def findF (t : FT) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => match t.P.get x with
    | some y => findF t k y
    | none => x

-- from FTab.lean
def ffind (t : FT) (x : ℕ) : ℕ := findF t (x + 1) x

-- from FTab.lean
def fstep (t : FT) (l : L3) (x : ℕ) : Option ℕ :=
  match (t.T l).get (ffind t x) with
  | some y => some (ffind t y)
  | none => none

-- from FTab.lean
def fwalk (t : FT) : List L3 → ℕ → Option ℕ
  | [], x => some x
  | l :: w, x => (fstep t l x).bind (fwalk t w)

-- from FTab.lean
def farOf (t : FT) (x : ℕ) : Option ℕ := t.A.get (ffind t x)

-- from FTab.lean
/-- Merge the classes of `a` and `b` (the larger root forwards to the smaller one); entries of the
larger root fill empty slots of the smaller.  Entries are never deleted. -/
def fmerge (t : FT) (a b : ℕ) : FT :=
  let a := ffind t a
  let b := ffind t b
  if a = b then t else
  let hi := max a b
  let lo := min a b
  let cp : NT → NT := fun m => match m.get lo, m.get hi with
    | none, some v => m.set lo v
    | _, _ => m
  { t with P := t.P.set hi lo, E := cp t.E, F := cp t.F, Fi := cp t.Fi, A := cp t.A }

-- from FTab.lean
/-- Set a slot only if it is empty. -/
def setIf (m : NT) (x y : ℕ) : NT := match m.get x with
  | none => m.set x y
  | some _ => m

-- from FTab.lean
def faddLink (t : FT) (l : L3) (p q : ℕ) : FT :=
  match l with
  | .e => { t with E := setIf (setIf t.E p q) q p }
  | .f => { t with F := setIf t.F p q, Fi := setIf t.Fi q p }
  | .fi => { t with Fi := setIf t.Fi p q, F := setIf t.F q p }

-- from FTab.lean
/-- The relator at a dart: the node relator, or the face relator when the arity is known. -/
def relW (t : FT) (face : Bool) (x : ℕ) : Option (List L3) :=
  if face then (farOf t x).map fun a => List.replicate a .f else some nodeRel

-- from FTab.lean
inductive FAct where
  /-- fresh dart `y` with `x --l--> y` -/
  | nw (l : L3) (x : ℕ)
  /-- relator at `x`: the letter at position `i` links the two partial walks -/
  | lk (face : Bool) (x i : ℕ)
  /-- relator at `x`: the two walks to position `i` end at the same dart -/
  | mg (face : Bool) (x i : ℕ)
  /-- congruence: `a`, `b` in one class, their `l`-images merge -/
  | cg (l : L3) (a b : ℕ)
  /-- arity copied along a face step -/
  | ap (l : L3) (x : ℕ)
  deriving DecidableEq, Repr

-- from FTab.lean
def fapply (t : FT) : FAct → FT
  | .nw l x => if x < t.n then
    let x := ffind t x
    match (t.T l).get x with
    | some _ => t
    | none =>
      let t1 : FT := { (faddLink t l x t.n) with n := t.n + 1 }
      if l = .e then t1 else match t.A.get x with
      | some a => t1.setA t.n a
      | none => t1
    else t
  | .lk face x i => if x < t.n then match relW t face x with
    | none => t
    | some r => match r[i]?, fwalk t (r.take i) (ffind t x),
        fwalk t (invRev (r.drop (i + 1))) (ffind t x) with
      | some l, some p, some q => faddLink t l p q
      | _, _, _ => t
    else t
  | .mg face x i => if x < t.n then match relW t face x with
    | none => t
    | some r => match fwalk t (r.take i) (ffind t x), fwalk t (invRev (r.drop i)) (ffind t x) with
      | some p, some q => fmerge t p q
      | _, _ => t
    else t
  | .cg l a b =>
    if ffind t a = ffind t b then
      match (t.T l).get a, (t.T l).get b with
      | some u, some v => fmerge t u v
      | _, _ => t
    else t
  | .ap l x => if l = .e then t else if x < t.n then
    match farOf t x, fstep t l x with
    | some a, some y => match farOf t y with
      | none => t.setA (ffind t y) a
      | some _ => t
    | _, _ => t
    else t

-- from FTab.lean
/-- Contradiction witnesses. -/
inductive Wit where
  /-- two arity facts of one class differ -/
  | ar (x y : ℕ)
  /-- the arity changes along a face step -/
  | al (l : L3) (x : ℕ)
  /-- an edge fixes a dart -/
  | ed (x : ℕ)
  /-- a face closes before its arity -/
  | sf (x k : ℕ)
  deriving DecidableEq, Repr

-- from FTab.lean
def wit (t : FT) : Wit → Bool
  | .ar x y => decide (x < t.n) && decide (y < t.n) && ffind t x == ffind t y && match t.A.get x, t.A.get y with
    | some a, some b => a != b
    | _, _ => false
  | .al l x => l != .e && decide (x < t.n) && match farOf t x, fstep t l x with
    | some a, some y => match farOf t y with
      | some b => a != b
      | none => false
    | _, _ => false
  | .ed x => decide (x < t.n) && match fstep t .e x with
    | some y => y == ffind t x
    | none => false
  | .sf x k => decide (x < t.n) && match farOf t x with
    | some a => decide (0 < k) && decide (k < a) &&
        fwalk t (List.replicate k .f) (ffind t x) == some (ffind t x)
    | none => false

-- from FTab.lean
/-- Close the face of `x` with arity `d`, then run the certificate's deductions.
`none`: the patch already gives that face another arity. -/
def fclose (t : FT) (x d : ℕ) (acts : List FAct) : Option FT :=
  if x < t.n then
  let x' := ffind t x
  match t.A.get x' with
  | some a => if a = d then some (acts.foldl fapply t) else none
  | none => some (acts.foldl fapply (t.setA x' d))
  else some t

-- from FTab.lean
def finit : FT := ⟨1, .nil, .nil, .nil, .nil, .nil⟩

-- from FUB.lean
/-- The oracle of a patch dart: walk, then read a known arity. -/
def OP (t : FT) (d : ℕ) (w : List L3) : Option ℕ := (fwalk t w (ffind t d)).bind (farOf t)

-- from FUB.lean
def qrun {α : Type} (t : FT) (d : ℕ) (q : Q α) : Option α := q.run (OP t d)

-- from FUB.lean
def walkD (t : FT) (d : ℕ) (w : List L3) : Option ℕ := fwalk t w (ffind t d)

-- from FUB.lean
def arQ (t : FT) (d : ℕ) : Option ℕ := qrun t d (askQ [])

-- from FUB.lean
def pU (t : FT) (y : ℕ) : ℕ :=
  ((List.range 3).filter fun k => match walkD t y (wA k) with
    | none => true
    | some z => qrun t z posQ != some false).length

-- from FUB.lean
def c0P (a : ℕ) : ℚ := if a = 5 then 42 else -30

-- from FUB.lean
def c1step (t : FT) (y : ℕ) (v : ℚ) (k : ℕ) : Option ℚ :=
  match walkD t y (invRev (wA k)) with
  | none => some v
  | some z => if qrun t z tri777Q = some true then some (v - 30 / (pU t z : ℚ)) else some v

-- from FUB.lean
/-- Upper bound of `c1` at a dart that is not a corner of a 777 triangle. -/
def c1ub (t : FT) (y : ℕ) : Option ℚ :=
  if qrun t y tri777Q = some false then
    match arQ t y with
    | none => none
    | some a =>
      if qrun t y posQ = some true then (List.range 3).foldlM (c1step t y) (c0P a)
      else some (c0P a)
  else none

-- from FUB.lean
def mcntQ : Q ℕ := do
  let a ← askQ (nW 1); let b ← askQ (nW 2)
  pure ((if a = 5 then 1 else 0) + (if b = 5 then 1 else 0))

-- from FUB.lean
def c2step (t : FT) (y : ℕ) (v : ℚ) (k : ℕ) : Option ℚ := do
  let z ← walkD t y (invRev (nW (k + 1)))
  let a ← arQ t z
  if a = 7 then
    let m ← qrun t z mcntQ
    let u ← c1ub t z
    pure (v + u / (m : ℚ))
  else pure v

-- from FUB.lean
/-- Upper bound of `c2` at a dart of a 5-face. -/
def c2ub (t : FT) (y : ℕ) : Option ℚ := do
  let a ← arQ t y
  if a = 5 then
    let v ← c1ub t y
    (List.range 2).foldlM (c2step t y) v
  else none

-- from FUB.lean
def avstep (f : FT → ℕ → Option ℚ) (t : FT) (y : ℕ) (v : ℚ) (k : ℕ) : Option ℚ := do
  let z ← walkD t y (invRev (List.replicate (k + 1) .f))
  let u ← f t z
  pure (v + u / 5)

-- from FUB.lean
def c3ub (t : FT) (y : ℕ) : Option ℚ := do
  let v ← c2ub t y
  (List.range 4).foldlM (avstep c2ub t y) (v / 5)

-- from FUB.lean
/-- `some false` if a known face on the inverse route is not a 5, `some true` if all are 5s. -/
def invFive (t : FT) (y : ℕ) (r : List L3) : Option Bool :=
  (List.range (r.length + 1)).foldlM (fun b j => if b then
      (qrun t y (askQ ((invRev r).take j))).map (· == 5) else some false) true

-- from FUB.lean
def guardQ (r : List L3) : Q Bool := do
  if ← isQ [] 5 then
    if ← allFiveQ r then
      let R ← routesQ
      pure (r ∈ R)
    else pure false
  else pure false

-- from FUB.lean
def c4step (t : FT) (y : ℕ) (v : ℚ) (r : List L3) : Option ℚ := do
  let ok ← invFive t y r
  if ok then
    let z ← walkD t y (invRev r)
    let g ← qrun t z (guardQ r)
    if g then
      let Rz ← qrun t z routesQ
      let u ← c3ub t z
      pure (v + u / (Rz.length : ℚ))
    else pure v
  else pure v

-- from FUB.lean
def c4ub (t : FT) (y : ℕ) : Option ℚ := do
  let R ← qrun t y routesQ
  let gs ← fam.mapM fun r => qrun t y (guardQ r)
  if R ≠ [] ∧ (gs.filter id).length = R.length then fam.foldlM (c4step t y) 0 else none

-- from FUB.lean
def c5ub (t : FT) (y : ℕ) : Option ℚ := do
  let v ← c4ub t y
  (List.range 4).foldlM (avstep c4ub t y) (v / 5)

-- from Fit.lean
def nodeW (mir : Bool) : List L3 := if mir then [.e, .f] else [.fi, .e]

-- from Fit.lean
def edgeW (mir : Bool) : List L3 := if mir then [.fi, .e, .f] else [.e]

-- from Canon.lean
/-- Code of an arity list: binary number with a 1 for every arity 5 (first entry most significant). -/
def codeL (l : List ℕ) : ℕ := l.foldl (fun a b => 2 * a + if b = 5 then 1 else 0) 0

-- from FTree.lean
/-- Arity of the edge neighbour of the `k`-th dart of the root face, if the table knows it. -/
def nbA (t : FT) (k : ℕ) : Option ℕ := (walkD t 0 (List.replicate k .f ++ [.e])).bind (farOf t)

-- from FTree.lean
/-- The root is visibly not canonical: some rotation of its neighbour arities has a larger code. -/
def kOK (t : FT) : Bool :=
  match nbA t 0, nbA t 1, nbA t 2, nbA t 3, nbA t 4 with
  | some a, some b, some c, some d, some e =>
    (List.range 5).any fun j => codeL [a, b, c, d, e] < codeL (rot [a, b, c, d, e] j)
  | _, _, _, _, _ => false

end HG
