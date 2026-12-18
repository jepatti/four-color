import HGen.Core
import Std.Data.HashMap
import Std.Data.HashSet
/-!
# Generator, part 1: closing a face and saturating (untrusted)

The search half of the fast patches: it proposes the deductions (`FAct`) that the checker
`fclose` replays.  Every act is applied with the checker's own `fapply`, so the table built here is
exactly the table the checker builds; nothing here is trusted, the kernel re-checks every act.
Steps: define, relator scans, congruences, arity copies, contradiction witnesses.
-/

namespace HG

open FT
local notation "ℕ" => Nat
local notation "ℚ" => Rat

/-- All `(key, value)` pairs of a trie. -/
partial def ntList : NT → List (ℕ × ℕ)
  | .nil => []
  | .node v z o =>
    (match v with | some a => [(0, a)] | none => []) ++
    ((ntList z).filterMap fun (k, a) => if k = 0 then none else some (2 * k, a)) ++
    ((ntList o).map fun (k, a) => (2 * k + 1, a))

def ntKeys (t : NT) : Array ℕ := ((ntList t).map (·.1)).toArray.qsort (· < ·)

instance : Inhabited L3 := ⟨.e⟩

structure GS where
  t : FT
  acts : Array FAct := #[]
  W : Std.HashMap ℕ (List L3) := {}
  dirty : Std.HashSet ℕ := {}
  merged : Bool := false

inductive Res where
  | ok (g : GS)
  | none_                 -- the face already has another arity
  | imp (g : GS) (w : Wit)

abbrev GM := ExceptT Wit (StateM GS)

def tbl : GM FT := do return (← get).t
def find (x : ℕ) : GM ℕ := do return ffind (← tbl) x
def stepG (x : ℕ) (l : L3) : GM (Option ℕ) := do return fstep (← tbl) l x
def walkG (w : List L3) (x : ℕ) : GM (Option ℕ) := do return fwalk (← tbl) w x
def arOf (x : ℕ) : GM (Option ℕ) := do return farOf (← tbl) x
def isRoot (t : FT) (x : ℕ) : Bool := (t.P.get x).isNone

def markDirty (x : ℕ) : GM Unit := modify fun g => { g with dirty := g.dirty.insert x }

/-- the merge bookkeeping of `fmerge` (dirty = new root, merged flag) -/
def noteMerge (a b : ℕ) : GM Unit := do
  let t ← tbl
  let a := ffind t a; let b := ffind t b
  if a ≠ b then
    markDirty (min a b); modify fun g => { g with merged := true }

def noteLink (p q : ℕ) : GM Unit := do markDirty p; markDirty q

/-- apply an act with the checker's `fapply`, recording it and its bookkeeping -/
def doAct (a : FAct) : GM Unit := do
  let t ← tbl
  match a with
  | .nw _ x => if x < t.n then noteLink (ffind t x) t.n
  | .lk face x i => if x < t.n then match relW t face x with
    | none => pure ()
    | some r => match r[i]?, fwalk t (r.take i) (ffind t x), fwalk t (invRev (r.drop (i + 1))) (ffind t x) with
      | some _, some p, some q => noteLink p q
      | _, _, _ => pure ()
  | .mg face x i => if x < t.n then match relW t face x with
    | none => pure ()
    | some r => match fwalk t (r.take i) (ffind t x), fwalk t (invRev (r.drop i)) (ffind t x) with
      | some p, some q => noteMerge p q
      | _, _ => pure ()
  | .cg l a b => if ffind t a = ffind t b then
      match (t.T l).get a, (t.T l).get b with
      | some u, some v => noteMerge u v
      | _, _ => pure ()
  | .ap l x => if l ≠ .e ∧ x < t.n then
      match fstep t l x with
      | some y => markDirty (ffind t y)
      | none => pure ()
  modify fun g => { g with t := fapply g.t a, acts := g.acts.push a }

def roots : GM (Array ℕ) := do
  let t ← tbl
  return (Array.range t.n).filter (isRoot t)

/-- darts whose node or face relator path may meet a dirty dart -/
def near : GM (Array ℕ) := do
  let g ← get
  let t := g.t
  let mut out : Std.HashSet ℕ := {}
  for d0 in g.dirty do
    let d := ffind t d0
    out := out.insert d
    for l in [L3.f, L3.fi] do
      let mut p := d
      for _ in [0:8] do
        match fstep t l p with
        | none => break
        | some q =>
          p := q
          if p == d then break
          out := out.insert p
    for w in [[L3.fi, L3.e], [L3.e, L3.f]] do
      let mut p := d
      for _ in [0:3] do
        match fwalk t w p with
        | none => break
        | some q => p := q; out := out.insert p
  set { g with dirty := {} }
  return (out.toArray.filter (isRoot t)).qsort (· < ·)

def findWit (cand : Option (Array ℕ)) : GM (Option Wit) := do
  let g ← get
  let t := g.t
  if cand.isNone || g.merged then
    let mut seen : Std.HashMap ℕ (ℕ × ℕ) := {}
    for (x, a) in ((ntList t.A).toArray.qsort (fun p q => p.1 < q.1)) do
      let r := ffind t x
      match seen[r]? with
      | some (y, b) => if b ≠ a then return some (.ar y x)
      | none => seen := seen.insert r (x, a)
  let cs := match cand with | some c => c | none => (Array.range t.n).filter (isRoot t)
  for x in cs do
    if !isRoot t x then continue
    if fstep t .e x == some x then return some (.ed x)
    match t.A.get x with
    | none => pure ()
    | some a =>
      for l in [L3.f, L3.fi] do
        match fstep t l x with
        | some y => match farOf t y with
          | some b => if b ≠ a then return some (.al l x)
          | none => pure ()
        | none => pure ()
      let mut p := x
      for kk in [1:a] do
        match fstep t .f p with
        | none => break
        | some q =>
          p := q
          if p == x then return some (.sf x kk)
  return none

def scanAt (x : ℕ) : GM Bool := do
  let mut ch := false
  for face in [false, true] do
    let t ← tbl
    if !isRoot t x then break
    match relW t face x with
    | none => continue
    | some r =>
      let rA := r.toArray
      let mut p := x; let mut i := 0
      while i < rA.size do
        match fstep t rA[i]! p with
        | none => break
        | some q => p := q; i := i + 1
      if i == rA.size then
        if p ≠ x then doAct (.mg face x i); ch := true
        continue
      let mut q := x; let mut j := rA.size
      while j > i do
        match fstep t (rA[j - 1]!).inv q with
        | none => break
        | some y => q := y; j := j - 1
      if j == i then
        if p ≠ q then doAct (.mg face x i); ch := true
      else if j == i + 1 then
        doAct (.lk face x i); ch := true
  return ch

def satRound (cand : Array ℕ) : GM Bool := do
  let mut ch := false
  for x in cand do
    if !isRoot (← tbl) x then continue
    if ← scanAt x then ch := true
  if (← get).merged then
    modify fun g => { g with merged := false }
    for l in [L3.e, L3.f, L3.fi] do
      let mut grp : Std.HashMap ℕ ℕ := {}
      for a in ntKeys ((← tbl).T l) do
        let t ← tbl
        let r := ffind t a
        match grp[r]? with
        | some b =>
          match (t.T l).get a, (t.T l).get b with
          | some u, some v => if ffind t u ≠ ffind t v then doAct (.cg l b a); ch := true
          | _, _ => pure ()
        | none => grp := grp.insert r a
  for x in cand do
    let t ← tbl
    if !isRoot t x then continue
    if (t.A.get x).isSome then
      for l in [L3.f, L3.fi] do
        let t ← tbl
        match fstep t l x with
        | some y => if (farOf t y).isNone then doAct (.ap l x); ch := true
        | none => pure ()
  return ch

def saturate (full0 : Bool := false) : GM Unit := do
  let mut full := full0
  repeat
    let cand ← if full then roots else near
    let mg := (← get).merged
    if let some w ← findWit (some cand) then throw w
    modify fun g => { g with merged := mg }
    let ch ← satRound cand
    if !ch && (← get).dirty.isEmpty then break
    full := false
  let c ← if full then pure none else some <$> near
  if let some w ← findWit c then throw w

def saturateFull : GM Unit := do
  repeat
    modify fun g => { g with dirty := {}, merged := true }
    let n0 := (← get).acts.size
    saturate true
    if (← get).acts.size == n0 then break

def define (l : L3) (x : ℕ) : GM ℕ := do
  match ← stepG x l with
  | some y => return y
  | none =>
    let x ← find x
    doAct (.nw l x)
    let t ← tbl
    let y := t.n - 1
    modify fun g => { g with W := g.W.insert y ((g.W.getD x []) ++ [l]) }
    find y

def closeM (x0 d : ℕ) : GM Unit := do
  let mut x := x0
  saturate
  for _ in [0:d] do x ← define .f x; saturate
  for _ in [0:d] do
    let z ← find x
    let ez ← define .e z; saturate
    let w ← define .fi ez; saturate
    let _ ← define .e w; saturate
    x := (← stepG x .f).getD x
  saturateFull

/-- Close the face of `x` with arity `d` (as the checker's `fclose`, then the deductions). -/
def close (t : FT) (W : Std.HashMap ℕ (List L3)) (x d : ℕ) : Res :=
  if x < t.n then
    let x' := ffind t x
    let t1? : Option FT := match t.A.get x' with
      | some a => if a = d then some t else none
      | none => some (t.setA x' d)
    match t1? with
    | none => .none_
    | some t1 =>
      let g0 : GS := { t := t1, W := W, dirty := ({} : Std.HashSet ℕ).insert x' }
      match ((closeM x d).run).run g0 with
      | (.ok _, g) => .ok g
      | (.error w, g) => .imp g w
  else .ok { t := t, W := W }

end HG
