import HGen.UBE
import HGen.QData
/-!
# Generator, part 2b: the case-tree search (untrusted)

Splits the arity of one unknown face at a time (5 or 7) until each case ends in a leaf the
checker accepts: a contradiction witness (`I`), a closing clash (`X`), a non-canonical root (`K`),
a Heesch configuration that fits (`R`), or a non-positive bound on the root's final charge (`P`).
Split choice: an unknown root neighbour first (canonical rotation), else the face `c5ubE` could not
see, plus nearby unknown faces; among up to `LOOK` candidates the first whose two cases both end
at once wins, else the one with most ended cases.
-/

namespace HG

open FT
local notation "ℕ" => Nat
local notation "ℚ" => Rat

inductive GT where
  | B (w : List L3) (a5 a7 : Array FAct) (c5 c7 : GT)
  | P
  | R (i : ℕ) (w : List L3) (mir : Bool)
  | I (w : Wit)
  | X
  | K
  deriving Inhabited

/-- quiz index, mirror, words, answers (the configurations used: all but R11 and R15) -/
structure QW where
  i : ℕ
  mir : Bool
  ws : Array (List L3)
  as : Array ℕ

def qws : Array QW := qdata.map fun (i, mir, ws, as) => ⟨i, mir, ws, as⟩

/-- the quiz fits at dart `d` (as the checker's `fitP`, stopping at the first mismatch) -/
def fitAt (t : FT) (d : ℕ) (q : QW) : Bool := Id.run do
  let d := ffind t d
  for k in [0:q.ws.size] do
    match fwalk t q.ws[k]! d with
    | none => return false
    | some p => if farOf t p != some q.as[k]! then return false
  return true

def findFit (t : FT) : Option (ℕ × ℕ × Bool) := Id.run do
  for x in [0:t.n] do
    if !isRoot t x then continue
    match t.A.get x with
    | none => continue
    | some a =>
      for q in qws do
        if q.as.size > 0 && q.as[0]! == a && fitAt t x q then return some (q.i, x, q.mir)
  return none

/-- unknown faces met first in a breadth-first walk from the root dart (one dart per face) -/
def bfsUnknown (t : FT) (lim : ℕ) : Array ℕ := Id.run do
  let r0 := ffind t 0
  let mut seen : Std.HashSet ℕ := ({} : Std.HashSet ℕ).insert r0
  let mut q : Array ℕ := #[r0]
  let mut i := 0
  let mut faceSeen : Std.HashSet ℕ := {}
  let mut out := #[]
  while i < q.size && out.size < lim do
    let x := q[i]!; i := i + 1
    if (farOf t x).isNone && !faceSeen.contains x then
      out := out.push x
      -- mark the known part of this face
      for l in [L3.f, L3.fi] do
        let mut p := x
        for _ in [0:12] do
          faceSeen := faceSeen.insert p
          match fstep t l p with
          | none => break
          | some y => p := y
    for l in [L3.e, L3.f, L3.fi] do
      match fstep t l x with
      | some y => if !seen.contains y then seen := seen.insert y; q := q.push y
      | none => pure ()
  return out

structure Stats where
  nodes : ℕ := 0
  B : ℕ := 0
  P : ℕ := 0
  R : ℕ := 0
  I : ℕ := 0
  X : ℕ := 0
  K : ℕ := 0
  fail : ℕ := 0
  acts : ℕ := 0
  maxn : ℕ := 0
  disagree : ℕ := 0
  cNb : ℕ := 0
  cErr : ℕ := 0
  cPos : ℕ := 0
  cNod : ℕ := 0
  deriving Repr

def finished : GT → Bool
  | .B .. => false
  | _ => true

/-- one case: close face `d0` with arity `d`; the leaf if it ends at once, else the open table -/
def child (t : FT) (W : Std.HashMap ℕ (List L3)) (d0 d : ℕ) : Array FAct × GT × Option GS :=
  match close t W d0 d with
  | .none_ => (#[], .X, none)
  | .imp g w => (g.acts, .I w, none)
  | .ok g =>
    if kOK g.t then (g.acts, .K, none) else
    match findFit g.t with
    | some (i, x, mir) => (g.acts, .R i (g.W.getD x []) mir, none)
    | none =>
      match (runE (c5ubE g.t 0)).1 with
      | .ok v => if v ≤ 0 then (g.acts, .P, none) else (g.acts, .X, some g)
      | .error _ => (g.acts, .X, some g)

def LOOK : ℕ := 8

partial def search (st : IO.Ref Stats) (t : FT) (W : Std.HashMap ℕ (List L3)) (chk : Bool) (path : String := "") : IO GT := do
  st.modify fun s => { s with nodes := s.nodes + 1, maxn := max s.maxn t.n }
  let s ← st.get
  if s.nodes % 500 == 0 then IO.eprintln s!"progress {path.take 8} {repr s} {(← IO.monoMsNow)}"
  if chk && !agree t then st.modify fun s => { s with disagree := s.disagree + 1 }
  let (ev, notes) := runE (c5ubE t 0)
  if let .ok v := ev then
    if v ≤ 0 then st.modify (fun s => { s with P := s.P + 1 }); return .P
  -- candidates
  let nb := (List.range 5).filterMap fun k =>
    match fwalk t (List.replicate k .f ++ [.e]) (ffind t 0) with
    | some x => if (farOf t x).isNone then some x else none
    | none => none
  let cands : Array ℕ := match nb with
    | x :: _ => #[x]
    | [] =>
      let b := bfsUnknown t LOOK
      let unk := fun (p : ℕ) => p < t.n && (farOf t p).isNone
      let first : Array ℕ := match ev with
        | .error p => if unk p then #[ffind t p] else #[]
        | .ok _ => #[]
      let ns := (first ++ (notes.filter unk).map (ffind t)).foldl
        (fun acc x => if acc.contains x then acc else acc.push x) #[]
      (ns ++ b.filter (fun x => !ns.contains x)).extract 0 LOOK
  let kind : ℕ := match nb, ev with
    | _ :: _, _ => 0
    | [], .error p => if p < t.n then 1 else 2
    | [], .ok _ => 3
  st.modify fun s => match kind with
    | 0 => { s with cNb := s.cNb + 1 }
    | 1 => { s with cErr := s.cErr + 1 }
    | 2 => { s with cNod := s.cNod + 1 }
    | _ => { s with cPos := s.cPos + 1 }
  if cands.isEmpty then
    st.modify fun s => { s with fail := s.fail + 1 }
    IO.eprintln s!"FAIL: no candidate, n {t.n}, bound {match ev with | .ok v => toString v | .error p => s!"err {p}"}"
    return .X
  let mut best : Option (ℕ × ℕ × Array (Array FAct × GT × Option GS)) := none
  for c in cands do
    let d0 := ffind t c
    let res := #[child t W d0 5, child t W d0 7]
    let k := (res.filter fun r => r.2.2.isNone).size
    match best with
    | none => best := some (k, d0, res)
    | some (kb, _, _) => if k > kb then best := some (k, d0, res)
    if k == 2 then break
  let some (_, d0, res) := best | return .X
  let w := W.getD d0 []
  if fwalk t w (ffind t 0) != some d0 then
    IO.eprintln s!"word mismatch at {d0}"
    st.modify fun s => { s with fail := s.fail + 1 }
  let mut kids : Array GT := #[]
  for ((a, leaf, open_), dd) in res.zip #["5", "7"] do
    st.modify fun s => { s with acts := s.acts + a.size }
    match open_ with
    | some g => kids := kids.push (← search st g.t g.W chk (path ++ dd))
    | none =>
      match leaf with
      | .P => st.modify fun s => { s with P := s.P + 1, nodes := s.nodes + 1 }
      | .R .. => st.modify fun s => { s with R := s.R + 1 }
      | .I _ => st.modify fun s => { s with I := s.I + 1 }
      | .K => st.modify fun s => { s with K := s.K + 1 }
      | _ => st.modify fun s => { s with X := s.X + 1 }
      kids := kids.push leaf
  st.modify fun s => { s with B := s.B + 1 }
  return .B w res[0]!.1 res[1]!.1 kids[0]! kids[1]!

/-- the root: close dart 0 as a 5, then search -/
def run (chk : Bool := false) : IO (Array FAct × GT × Stats) := do
  match close finit {} 0 5 with
  | .ok g =>
    let st ← IO.mkRef ({} : Stats)
    let tree ← search st g.t g.W chk
    return (g.acts, tree, ← st.get)
  | _ => throw (IO.userError "root close failed")

end HG
