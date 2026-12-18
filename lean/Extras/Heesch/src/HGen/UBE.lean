import HGen.Close
/-!
# Generator, part 2a: the leaf bound `c5ub`, reporting what it could not see (untrusted)

Same computation as `F.c5ub` (FUB.lean), in the `Except` monad: where `c5ub` gives `none` because a
face it asks about is unknown, `c5ubE` names a dart of that face (the face to split next).
`NOD` marks a `none` that no split can change at this node.  The generator checks
`c5ubE` against `c5ub` (`agree`).
-/

namespace HG

open FT
local notation "ℕ" => Nat
local notation "ℚ" => Rat

def NOD : ℕ := 1000000000

abbrev E := ExceptT ℕ (StateM (Array ℕ))

/-- record a dart of an unknown face the bound tolerated (a payment it could not count) -/
def note (p : ℕ) : E Unit := modify (·.push p)

/-- walk from `x`, failing at the dart whose step is unknown -/
def walkE (t : FT) : List L3 → ℕ → E ℕ
  | [], x => pure x
  | l :: w, x => match fstep t l x with
    | some y => walkE t w y
    | none => throw x

def opE (t : FT) (d : ℕ) (w : List L3) : E ℕ := do
  let p ← walkE t w (ffind t d)
  match farOf t p with
  | some a => pure a
  | none => throw p

def qrunE {α : Type} (t : FT) (d : ℕ) : Q α → E α
  | .pure a => pure a
  | .ask w k => do let a ← opE t d w; qrunE t d (k a)

def walkDE (t : FT) (d : ℕ) (w : List L3) : E ℕ := walkE t w (ffind t d)
def arQE (t : FT) (d : ℕ) : E ℕ := opE t d []

def pUE (t : FT) (z : ℕ) : E ℕ := do
  let mut c := 0
  for k in List.range 3 do
    let w? ← tryCatch (some <$> walkDE t z (wA k)) (fun p => do note p; pure none)
    match w? with
    | none => c := c + 1
    | some z' =>
      let b? ← tryCatch (some <$> qrunE t z' posQ) (fun p => do note p; pure none)
      if b? != some false then c := c + 1
  return c

def c1stepE (t : FT) (y : ℕ) (v : ℚ) (k : ℕ) : E ℚ := do
  let z? ← tryCatch (some <$> walkDE t y (invRev (wA k))) (fun p => do note p; pure none)
  match z? with
  | none => pure v
  | some z =>
    let tri? ← tryCatch (some <$> qrunE t z tri777Q) (fun p => do note p; pure none)
    if tri? = some true then
      let u ← pUE t z
      pure (v - 30 / (u : ℚ))
    else pure v

def c1ubE (t : FT) (y : ℕ) : E ℚ := do
  let tri ← qrunE t y tri777Q
  if tri then throw NOD
  let a ← arQE t y
  let pos? ← tryCatch (some <$> qrunE t y posQ) (fun p => do note p; pure none)
  if pos? = some true then (List.range 3).foldlM (c1stepE t y) (c0P a)
  else pure (c0P a)

def c2stepE (t : FT) (y : ℕ) (v : ℚ) (k : ℕ) : E ℚ := do
  let z ← walkDE t y (invRev (nW (k + 1)))
  let a ← arQE t z
  if a = 7 then
    let m ← qrunE t z mcntQ
    let u ← c1ubE t z
    pure (v + u / (m : ℚ))
  else pure v

def c2ubE (t : FT) (y : ℕ) : E ℚ := do
  let a ← arQE t y
  if a = 5 then
    let v ← c1ubE t y
    (List.range 2).foldlM (c2stepE t y) v
  else throw NOD

def avstepE (f : FT → ℕ → E ℚ) (t : FT) (y : ℕ) (v : ℚ) (k : ℕ) : E ℚ := do
  let z ← walkDE t y (invRev (List.replicate (k + 1) .f))
  let u ← f t z
  pure (v + u / 5)

def c3ubE (t : FT) (y : ℕ) : E ℚ := do
  let v ← c2ubE t y
  (List.range 4).foldlM (avstepE c2ubE t y) (v / 5)

def invFiveE (t : FT) (y : ℕ) (r : List L3) : E Bool :=
  (List.range (r.length + 1)).foldlM (fun b j => if b then
      (qrunE t y (askQ ((invRev r).take j))).map (· == 5) else pure false) true

def c4stepE (t : FT) (y : ℕ) (v : ℚ) (r : List L3) : E ℚ := do
  let ok ← invFiveE t y r
  if ok then
    let z ← walkDE t y (invRev r)
    let g ← qrunE t z (guardQ r)
    if g then
      let Rz ← qrunE t z routesQ
      let u ← c3ubE t z
      pure (v + u / (Rz.length : ℚ))
    else pure v
  else pure v

def c4ubE (t : FT) (y : ℕ) : E ℚ := do
  let R ← qrunE t y routesQ
  let gs ← fam.mapM fun r => qrunE t y (guardQ r)
  if R ≠ [] ∧ (gs.filter id).length = R.length then fam.foldlM (c4stepE t y) 0 else throw NOD

def c5ubE (t : FT) (y : ℕ) : E ℚ := do
  let v ← c4ubE t y
  (List.range 4).foldlM (avstepE c4ubE t y) (v / 5)

/-- `c5ubE` and the checker's `c5ub` give the same verdict -/
def runE {α : Type} (m : E α) : Except ℕ α × Array ℕ := (m.run).run #[]

def agree (t : FT) : Bool :=
  match (runE (c5ubE t 0)).1, c5ub t 0 with
  | .ok v, some u => v == u
  | .error _, none => true
  | _, _ => false

end HG
