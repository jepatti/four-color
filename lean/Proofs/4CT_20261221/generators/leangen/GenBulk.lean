import GenCore
/-! Group A, first part: the port's bulk reducibility certificates (tools/cpc.py + tools/planes.c depth-1 closure +
scripts/gen_bulk_jobs.py), in Lean. From a configuration's construction program it computes the ring traces that
color the configuration (`good`) and its contract (`ctr`), runs the Kempe-closure ranking over all 3^(n-1) traces,
and writes the rank planes `R` and choice planes `C` exactly as gen_bulk_jobs.py does. Untrusted: the kernel checks
`goodCheck`, `choiceCheck`, `contractCheck` and the pair checks. -/
namespace GenBulk

/-! ### construction programs (cpc.py) -/
inductive St where
  | R (k : Nat) | R' | U | Y | K | H | A
deriving BEq, Inhabited, Repr

structure Cfg where
  sym : Bool
  cci : List Nat
  prog : List St
deriving Inhabited

def e231 (c : Nat) : Nat := #[0, 2, 3, 1][c]!
def e312 (c : Nat) : Nat := #[0, 3, 1, 2][c]!
def e132 (c : Nat) : Nat := #[0, 1, 3, 2][c]!
def rotTo (c : Nat) (x : Nat) : Nat := if c == 2 then e312 x else if c == 3 then e231 x else x
def rotate (l : List Nat) (k : Nat) : List Nat := if l.isEmpty then l else let k := k % l.length; l.drop k ++ l.take k

def step1 : St → List Nat → Array (List Nat)
  | .R k, et => #[rotate et k]
  | .R', et => if et.length ≤ 1 then #[] else #[rotate et (et.length - 1)]
  | .U, et => #[1 :: 1 :: et, 2 :: 2 :: et, 3 :: 3 :: et]
  | .Y, [] => #[]
  | .Y, e1 :: r => #[e231 e1 :: e312 e1 :: r, e312 e1 :: e231 e1 :: r]
  | .K, e1 :: e2 :: r => if e1 == e2 then #[] else #[(e1 ^^^ e2) :: r]
  | .H, e1 :: e2 :: r => if e1 == e2 then #[e231 e1 :: e231 e1 :: r, e312 e1 :: e312 e1 :: r] else #[e2 :: e1 :: r]
  | .A, e1 :: e2 :: r => if e1 != e2 then #[] else #[if r.isEmpty then [e1, e2] else r]
  | _, _ => #[]

def fold (steps : List St) (base : List Nat) : Std.HashSet (List Nat) := Id.run do
  let mut cur : Std.HashSet (List Nat) := ({} : Std.HashSet _).insert base
  for s in steps do
    let mut nxt : Std.HashSet (List Nat) := {}
    for et in cur do
      for e in step1 s et do nxt := nxt.insert e
    cur := nxt
  return cur

partial def cpcolor0 : List St → Std.HashSet (List Nat)
  | .R _ :: cp => cpcolor0 cp
  | .Y :: cp => fold cp [1, 2, 3]
  | .U :: cp => (fold cp [1, 1, 2, 2]).fold (·.insert ·) (fold cp [1, 1, 1, 1])
  | cp => fold cp [1, 1]

def evenize (l : List Nat) : List Nat :=
  match l.find? (fun c => c == 2 || c == 3) with
  | some 3 => l.map e132
  | _ => l

/-- the stored partial traces of `cpcolor cp`, as base-3 indices over the first m digits (digit d ↦ d - 1) -/
def cpcolorStored (cp : List St) : Std.HashSet (List Nat) := Id.run do
  let fin := cpcolor0 cp.reverse
  let mut inner : Std.HashSet (List Nat) := {}
  for et in fin do
    match et with
    | _ :: e :: rest => if e != 0 then inner := inner.insert (evenize (rest.map (rotTo e)))
    | _ => pure ()
  let inv := fun (c x : Nat) => if c == 2 then e231 x else if c == 3 then e312 x else x
  let mut out : Std.HashSet (List Nat) := {}
  for key in inner do
    for c in [1, 2, 3] do out := out.insert (c :: key.map (inv c))
  return out

def ctrmsize : List St → Nat
  | [] => 0
  | .R _ :: cp => ctrmsize cp
  | [.Y] => 0
  | .Y :: cp => ctrmsize cp + 1
  | .H :: cp => ctrmsize cp + 3
  | _ => 0

def cprsize : List St → Int
  | [] => 2
  | s :: cp => let r := cprsize cp
    match s with
    | .R _ | .R' | .H => r
    | .Y => r + 1
    | .U => r + 2
    | .K => r - 1
    | .A => if r > 2 then r - 2 else r

def notSparse (b1 b2 b3 : Bool) : Bool := if b1 then b2 || b3 else b2 && b3
def rotrMask (n : Nat) (m : List Bool) : List Bool :=
  if m.isEmpty then m else let k := (m.length - n % m.length) % m.length; m.drop k ++ m.take k

partial def cfctr : List St → List Bool → List Bool → Option (List St)
  | [], _, _ => none
  | .R i :: cp, mr, mc =>
    let mr2 := rotrMask i mr
    match cfctr cp mr2 mc with
    | none => none
    | some r =>
      let cnt := ((mr2.take (if mr.isEmpty then 0 else i % mr.length)).filter (!·)).length
      some (.R cnt :: r)
  | [.Y], mr, _ =>
    match mr with
    | b1 :: b2 :: b3 :: _ => if notSparse b1 b2 b3 then none else if b1 || b2 || b3 then some [] else some [.Y]
    | _ => none
  | .Y :: cp, mr, mc =>
    match mr, mc with
    | b1 :: b2 :: mr2, b3 :: mc2 =>
      if notSparse b1 b2 b3 then none else
      match cfctr cp (b3 :: mr2) mc2 with
      | none => none
      | some r => if b1 || b2 then some r else some ((if b3 then St.U else St.Y) :: r)
    | _, _ => none
  | .H :: cp, mr, mc =>
    match mr, mc with
    | b1 :: b2 :: mr2, b3 :: b4 :: b5 :: mc2 =>
      if notSparse b3 b1 b4 || notSparse b3 b2 b5 then none
      else if b1 && b2 && mr2.all id then none else
      match cfctr cp (b4 :: b5 :: mr2) mc2 with
      | none => none
      | some r =>
        if b3 then some r
        else if b1 then (if b2 then some (.A :: r) else if b5 then some r else some (.K :: r))
        else if b2 then (if b4 then some r else some (.K :: r))
        else if b4 then some ((if b5 then St.U else St.Y) :: r)
        else some ((if b5 then St.Y else St.H) :: r)
    | _, _ => none
  | _, _, _ => none

def contractProg (cf : Cfg) : Option (List St) :=
  let n := (cprsize cf.prog).toNat
  cfctr cf.prog (List.replicate n false) ((List.range (ctrmsize cf.prog)).map (cf.cci.contains ·))

/-! ### parsing Configurations.lean (as cpc.parse_configs) -/
def parseSteps (s : String) : List St := Id.run do
  let mut out := #[]
  for tok in (s.splitOn ",").map String.trim do
    if tok == ".H" then out := out.push St.H
    else if tok == ".Y" then out := out.push St.Y
    else if tok == ".U" then out := out.push St.U
    else if tok == ".K" then out := out.push St.K
    else if tok == ".A" then out := out.push St.A
    else if tok == ".R'" then out := out.push St.R'
    else if tok.startsWith ".R " then out := out.push (St.R (tok.drop 3).toString.toNat!)
  return out.toList

/-- configurations in file order of `def cfNNN : Config := ⟨sym, [cci], [prog]⟩` -/
def parseConfigs (txt : String) : Array Cfg := Id.run do
  let mut out := #[]
  for part in (txt.splitOn " : Config :=").drop 1 do
    let body := (part.splitOn "⟩")[0]!
    let body := (body.splitOn "⟨")[1]!
    let sym := body.trim.startsWith "true"
    let a := ((body.splitOn "[")[1]!.splitOn "]")[0]!
    let b := ((body.splitOn "[")[2]!.splitOn "]")[0]!
    let cci := ((a.splitOn ",").map String.trim).filter (· ≠ "") |>.map String.toNat!
    out := out.push ⟨sym, cci, parseSteps b⟩
  return out

/-! ### planes.c, depth-1 closure -/
structure Planes where
  n : Nat
  rank : Array Nat      -- per trace: rank (127 = not certified); emitted value
  choice : Array Nat
  good : Array Bool     -- proper ∧ good (closed under the six permutations)

def perm6 : Array (Array Nat) := #[#[0,1,2,3], #[0,1,3,2], #[0,2,1,3], #[0,2,3,1], #[0,3,1,2], #[0,3,2,1]]

/-- the digit positions `p ≥ p0` of trace `idx` that are not 1, with their flip steps (plus part, minus part) -/
def stepsFill (dg : ByteArray) (pw3 : Array Nat) (n m idx p : Nat) (nz pl mi : Array Nat) :
    Array Nat × Array Nat × Array Nat :=
  if h : p < n then
    let d := dg[idx * n + p]!
    if d != (1 : UInt8) then
      let (a, b) := if p < m then (if d == (2 : UInt8) then (pw3[p]!, 0) else (0, pw3[p]!)) else (0, 0)
      stepsFill dg pw3 n m idx (p + 1) (nz.push p) (pl.push a) (mi.push b)
    else stepsFill dg pw3 n m idx (p + 1) nz pl mi
  else (nz, pl, mi)
termination_by n - p

/-- the closure test of trace `idx` from its `a`-th nonzero digit (planes.c inner loop), as a tail-recursive loop
(no per-iteration allocation): every odd `b` needs one of the three flip targets in `Kh` -/
def flipTestB (Kh : ByteArray) (pl mi : Array Nat) (k idx a : Nat) (b iaP iaM : Nat) : Bool :=
  if h : b < k then
    let q := (a + b) % k
    let icP := pl[a]! + pl[q]!; let icM := mi[a]! + mi[q]!
    if Kh[idx + icP - icM]! == (1 : UInt8) || Kh[idx + iaP - iaM]! == (1 : UInt8)
        || Kh[idx + icP + iaP - icM - iaM]! == (1 : UInt8) then
      let q2 := (a + b + 1) % k
      flipTestB Kh pl mi k idx a (b + 2) (iaP + pl[q]! + pl[q2]!) (iaM + mi[q]! + mi[q2]!)
    else false
  else true
termination_by k - b

/-- the first `a` (from `a0`) whose test passes, as `a + 1` (0 = none) -/
def flipFindA (Kh : ByteArray) (pl mi : Array Nat) (k idx a : Nat) : Nat :=
  if h : a < k then
    if flipTestB Kh pl mi k idx a 1 0 0 then a + 1 else flipFindA Kh pl mi k idx (a + 1)
  else 0
termination_by k - a

/-- mark the depth-1 flip targets of trace `t` from digit `a` (the targets of `flipTestB`) as dirty -/
def flipMarkB (pl mi : Array Nat) (k t a : Nat) (b iaP iaM : Nat) (inq : ByteArray) (work : Array Nat) :
    ByteArray × Array Nat :=
  if h : b < k then
    let q := (a + b) % k
    let icP := pl[a]! + pl[q]!; let icM := mi[a]! + mi[q]!
    let x1 := t + icP - icM; let x2 := t + iaP - iaM; let x3 := t + icP + iaP - icM - iaM
    let (inq, work) := if inq[x1]! == (0 : UInt8) then (inq.set! x1 1, work.push x1) else (inq, work)
    let (inq, work) := if inq[x2]! == (0 : UInt8) then (inq.set! x2 1, work.push x2) else (inq, work)
    let (inq, work) := if inq[x3]! == (0 : UInt8) then (inq.set! x3 1, work.push x3) else (inq, work)
    let q2 := (a + b + 1) % k
    flipMarkB pl mi k t a (b + 2) (iaP + pl[q]! + pl[q2]!) (iaM + mi[q]! + mi[q2]!) inq work
  else (inq, work)
termination_by k - b

/-- the digit positions of trace `idx` that are not 1, with the index step of flipping each one, split into a
plus part and a minus part (so every target index is computed in `Nat`: idx + plus - minus ≥ 0) -/
@[inline] def stepsOf (dg : ByteArray) (pw3 : Array Nat) (n m idx : Nat) (nz pl mi : Array Nat) :
    Array Nat × Array Nat × Array Nat := Id.run do
  let mut nz := nz.shrink 0; let mut pl := pl.shrink 0; let mut mi := mi.shrink 0
  for p in [0:n] do
    let d := dg[idx * n + p]!
    if d != (1 : UInt8) then
      nz := nz.push p
      if p < m then
        if d == (2 : UInt8) then pl := pl.push pw3[p]!; mi := mi.push 0
        else pl := pl.push 0; mi := mi.push pw3[p]!
      else pl := pl.push 0; mi := mi.push 0
  return (nz, pl, mi)

/-- one closure round's test pass over the worklist: clear its flags, test every proper trace not yet in `Kh` -/
def testPhase (dg Kh : ByteArray) (pw3 : Array Nat) (n m : Nat) (work : Array Nat) (i : Nat)
    (inq : ByteArray) (newc choice : Array Nat) : ByteArray × Array Nat × Array Nat :=
  if h : i < work.size then
    let idx := work[i]
    let inq := inq.set! idx 0
    if dg[idx * n + m]! == (0 : UInt8) || Kh[idx]! == (1 : UInt8) then testPhase dg Kh pw3 n m work (i + 1) inq newc choice
    else
      let (nz, pl, mi) := stepsFill dg pw3 n m idx 0 (Array.mkEmpty 16) (Array.mkEmpty 16) (Array.mkEmpty 16)
      let r := flipFindA Kh pl mi nz.size idx 0
      if r != 0 then testPhase dg Kh pw3 n m work (i + 1) inq (newc.push idx) (choice.set! idx nz[r - 1]!)
      else testPhase dg Kh pw3 n m work (i + 1) inq newc choice
  else (inq, newc, choice)
termination_by work.size - i

def markA (pl mi : Array Nat) (k b a : Nat) (inq : ByteArray) (work : Array Nat) : ByteArray × Array Nat :=
  if h : a < k then
    let (inq, work) := flipMarkB pl mi k b a 1 0 0 inq work
    markA pl mi k b (a + 1) inq work
  else (inq, work)
termination_by k - a

/-- put the six permutation images of a new trace into `Kh`, marking the depth-1 targets of each new one -/
def markG (dg : ByteArray) (pw3 : Array Nat) (n m : Nat) (pidx : Array (Array Nat)) (idx g : Nat)
    (Kh inq : ByteArray) (work : Array Nat) : ByteArray × ByteArray × Array Nat :=
  if h : g < 6 then
    let b := (pidx[g]!)[idx]!
    if Kh[b]! == (0 : UInt8) then
      let Kh := Kh.set! b 1
      let (inq, work) := if dg[b * n + m]! != (0 : UInt8) then
          let (nz, pl, mi) := stepsFill dg pw3 n m b 0 (Array.mkEmpty 16) (Array.mkEmpty 16) (Array.mkEmpty 16)
          markA pl mi nz.size b 0 inq work
        else (inq, work)
      markG dg pw3 n m pidx idx (g + 1) Kh inq work
    else markG dg pw3 n m pidx idx (g + 1) Kh inq work
  else (Kh, inq, work)
termination_by 6 - g

/-- index of the trace whose digits are those of `idx` under the color permutation `pg` -/
def permIdx (dg : ByteArray) (pg pw3 : Array Nat) (n m idx p acc : Nat) : Nat :=
  if h : p < m then permIdx dg pg pw3 n m idx (p + 1) (acc + (pg[dg[idx * n + p]!.toNat]! - 1) * pw3[p]!)
  else acc
termination_by m - p

def planes (n : Nat) (goodT ctrT : Std.HashSet (List Nat)) : Planes := Id.run do
  let m := n - 1
  let pw3 := (Array.range 20).map (3 ^ ·)
  let N := pw3[m]!
  -- digit table: trace idx has digits dg[idx*n + p] (p < m stored, p = m the parity digit), values 1..3
  let mut dg := ByteArray.mk (Array.replicate (N * n) 0)
  for idx in [0:N] do
    let mut t := idx; let mut x := 0
    for p in [0:m] do
      let d := t % 3 + 1
      dg := dg.set! (idx * n + p) d.toUInt8; x := x ^^^ d; t := t / 3
    dg := dg.set! (idx * n + m) x.toUInt8
  let proper := fun (idx : Nat) => dg[idx * n + m]! != (0 : UInt8)
  let pidx : Array (Array Nat) := perm6.map fun pg => Array.ofFn (n := N) fun i => permIdx dg pg pw3 n m i 0 0
  let toIdx := fun (t : List Nat) => (t.take m).zipIdx.foldl (fun a (dg, p) => a + (dg - 1) * pw3[p]!) 0
  let mut good := ByteArray.mk (Array.replicate N 0)
  for t in goodT do
    let i := toIdx t
    for g in [0:6] do good := good.set! ((pidx[g]!)[i]!) 1
  let mut Kh := good
  let mut K := ByteArray.mk (Array.replicate N 0)
  let mut rnk : Array Nat := (Array.range N).map fun i => if good[i]! == (1 : UInt8) then 0 else 127
  let mut choice : Array Nat := Array.replicate N 0
  let mut round := 1
  let mut nz : Array Nat := Array.mkEmpty n
  let mut pl : Array Nat := Array.mkEmpty n
  let mut mi : Array Nat := Array.mkEmpty n
  -- incremental: re-test a trace only when one of its depth-1 targets entered Kh last round
  -- (the target relation is symmetric: the same flips lead back), so rounds, ranks and choices are unchanged
  -- worklist: the traces marked last round, each once (flag inq); round 1 = every trace
  let mut inq := ByteArray.mk (Array.replicate N 0)
  let mut work : Array Nat := Array.range N
  while round ≤ 126 do
    let (inq', newc, choice') := testPhase dg Kh pw3 n m work 0 inq #[] choice
    inq := inq'; choice := choice'
    if newc.isEmpty then break
    work := #[]
    for idx in newc do
      K := K.set! idx 1; rnk := rnk.set! idx round
      let (Kh', inq', work') := markG dg pw3 n m pidx idx 0 Kh inq work
      Kh := Kh'; inq := inq'; work := work'
    round := round + 1
  let rank := (Array.range N).map fun i => if proper i && K[i]! == (1 : UInt8) then rnk[i]! else 127
  let ch := (Array.range N).map fun i => if K[i]! == (1 : UInt8) then choice[i]! else 0
  let gd := (Array.range N).map fun i => proper i && good[i]! == (1 : UInt8)
  return ⟨n, rank, ch, gd⟩

/-! ### gen_bulk_jobs.py text -/
def CHUNK : Nat := 16384
/-- one plane as hex chunks of 2^14 bits, least significant chunk first, each as Python `%x` text
(written nibble by nibble: no big numbers are built) -/
def planeChunks (N : Nat) (bit : Nat → Bool) : Array String := Id.run do
  let nch := (N + CHUNK - 1) / CHUNK
  let hd := "0123456789abcdef".toList.toArray
  let mut out := #[]
  for c in [0:nch] do
    let mut str := ""
    let mut started := false
    for k' in [0:CHUNK / 4] do
      let k := CHUNK / 4 - 1 - k'
      let mut v := 0
      for t in [0:4] do
        let i := c * CHUNK + 4 * k + t
        if i < N && bit i then v := v + (1 <<< t)
      if v != 0 then started := true
      if started then str := str.push hd[v]!
    out := out.push (if started then str else "0")
  return out
def lit (chunks : Array String) : String := Id.run do
  let mut c := chunks
  while c.size > 1 && c.back! == "0" do c := c.pop
  return "bignat% [" ++ ", ".intercalate (c.toList.map ("0x" ++ ·)) ++ "]"

def body (idx : Nat) (P : Planes) (pg : Nat := 8) : String := Id.run do
  let n := P.n; let m := n - 1; let N := 3 ^ m
  let R := (Array.range 7).map fun b => planeChunks N fun i => !P.good[i]! && (P.rank[i]! >>> b) % 2 == 1
  let C := (Array.range 4).map fun b => planeChunks N fun i => (P.choice[i]! >>> b) % 2 == 1
  let SEP := ",\n  "
  let pairs := Id.run do
    let mut ps := #[]
    for q in [0:n] do
      for p in [0:q] do ps := ps.push (p, q)
    return ps
  let groups := (Array.range ((pairs.size + pg - 1) / pg)).map fun g => pairs.extract (pg*g) (pg*g+pg)
  let pl := fun (grp : Array (Nat × Nat)) => ", ".intercalate (grp.toList.map fun (p, q) => s!"({p}, {q})")
  let mut lines := #[s!"/-- The configuration. -/
def cf : Config := theConfigs[{idx}]!

/-- The number of stored digits: the ring size less one. -/
def m : ℕ := {m}

/-- Rank planes: bit `b` of the rank of trace `i`; all bits set means \"not certified\". -/
def R : List ℕ := [
  {SEP.intercalate (R.toList.map lit)}]

/-- Witness planes: the least rank among the six colour permutations of each trace. -/
def H : List ℕ := minPerm m R

/-- Choice planes: the position each certified trace is argued with. -/
def C : List ℕ := [
  {SEP.intercalate (C.toList.map lit)}]

theorem hcf : cprsize cf.prog = m + 1 := by decide +kernel

theorem hH : H = minPerm m R := rfl

theorem hgood : goodCheck m R cf.prog = true := by decide +kernel

theorem hchoice : choiceCheck m R C = true := by decide +kernel

theorem hctr : contractCheck cf m R = true := by decide +kernel
"]
  for g in [0:groups.size] do
    let grp := groups[g]!
    lines := lines.push s!"/-- Pair checks {grp[0]!} to {grp.back!}. -/
theorem pairs_{g} : [{pl grp}].all
    (fun pq => pairOk m pq.1 pq.2 R H (pairChoice m R C pq.1 pq.2)) = true := by
  decide +kernel
"
  let pls := " ++ ".intercalate (groups.toList.map fun grp => "[" ++ pl grp ++ "]")
  lines := lines.push s!"/-- All {pairs.size} pair checks, assembled without recomputation. -/
theorem hpairs : allPairs m R H C = true := by
  rw [allPairs, show pairList m = {pls} from by decide]
  simp only [List.all_append, Bool.and_true, Bool.true_and,
    {", ".intercalate ((List.range groups.size).map (s!"pairs_{·}"))}]

/-- **Configuration {idx + 1} is C-reducible.** -/
theorem reducible : ReducibleInRange {idx} ({idx} + 1) theConfigs :=
  reducible_range_one
    (cfReducible_of_bulkChecks cf m hcf R H C (by rw [hH, length_minPerm]) (by decide) hH hgood hchoice hpairs hctr)
"
  return "\n".intercalate lines.toList

def pad3 (i : Nat) : String := let s := toString i; String.ofList (List.replicate (3 - s.length) '0') ++ s

/-- the planes of configuration `idx` (0-based) -/
def planesOf (cfs : Array Cfg) (idx : Nat) : Planes :=
  let cf := cfs[idx]!
  let n := (cprsize cf.prog).toNat
  let good := cpcolorStored cf.prog
  let ctr := match contractProg cf with | some c => cpcolorStored c | none => {}
  planes n good ctr

/-- emit_group from precomputed parts: (configuration index, ring size, `body` text) -/
def groupTextOf (name : String) (ents : Array (Nat × Nat × String)) : String := Id.run do
  let doc := #[s!"# Configurations {", ".intercalate (ents.toList.map (toString <| ·.1 + 1))} are C-reducible", "",
    s!"Group `{name}`, argued in bulk.  Generated by `scripts/gen_bulk_jobs.py`;",
    "every declaration below is one kernel computation.", ""] ++
    ents.map fun (i, n, _) => s!"* configuration {i + 1} (`Cfg{pad3 i}`): ring size {n}, {3 ^ (n - 1)} traces"
  let hdr := s!"import FourColor.Bulk.Reducible
import FourColor.Bulk.Lit
import FourColor.Configurations

/-!
{"\n".intercalate doc.toList}
-/

set_option Elab.async false
set_option maxRecDepth 100000
"
  let mut lines := #[hdr]
  for (i, _, b) in ents do
    lines := lines.push s!"namespace FourColor.Bulk.Cfg{pad3 i}\n"
    lines := lines.push b
    lines := lines.push s!"end FourColor.Bulk.Cfg{pad3 i}\n"
  return "\n".intercalate lines.toList

/-- emit_group: one module for several configurations -/
def groupText (name : String) (cfs : Array Cfg) (idxs : Array Nat) : String :=
  groupTextOf name (idxs.map fun i => let P := planesOf cfs i; (i, P.n, body i P))


/-- `emit`: one module `Cfg<idx>.lean` for one configuration (gen_bulk_jobs.py, single form) -/
def singleText (idx : Nat) (cf : Cfg) (pg : Nat := 8) : String :=
  let n := (cprsize cf.prog).toNat
  let good := cpcolorStored cf.prog
  let ctr := match contractProg cf with | some c => cpcolorStored c | none => {}
  let P := planes n good ctr
  let doc := s!"# Configuration {idx + 1} is C-reducible

Ring size {n}: {3 ^ (n - 1)} traces, argued in bulk.  Generated by
`scripts/gen_bulk_jobs.py`; every declaration below is one kernel computation."
  "\n".intercalate [s!"import FourColor.Bulk.Reducible
import FourColor.Bulk.Lit
import FourColor.Configurations

/-!
{doc}
-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor
namespace Bulk
namespace Cfg{pad3 idx}
", body idx P pg, s!"end Cfg{pad3 idx}
end Bulk
end FourColor
"]

end GenBulk
