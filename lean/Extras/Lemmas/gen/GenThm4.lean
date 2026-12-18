import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Generator for the Theorem 4 game certificate

Solves Stromquist's two-sided simulation game (window moves, right/left/double anchors and the
wrap move on the B side; chord/merge replies on the A side, up to two per move, A window at most
3), extracts a winning strategy and prints it as the Lean module `StromquistGameCert2`. The output
is not trusted: the kernel checks it with `certOK2` (`cert7_ok`).

Run: `lake exe genthm4 > FourColorGeometry/StromquistGameCert2.lean`.
-/

open Std

abbrev W := List Nat

def xs (t : W) : Nat := t.foldl (· ^^^ ·) 0
def nz : List Nat := [1, 2, 3]

def words : Nat → List W
  | 0 => [[]]
  | k + 1 => nz.flatMap fun c => (words k).map (c :: ·)

def lexLt : W → W → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => a < b || (a == b && lexLt s t)

def lexLtL : List W → List W → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => lexLt a b || (a == b && lexLtL s t)

def dedupSorted {α} [BEq α] : List α → List α
  | a :: b :: t => if a == b then dedupSorted (b :: t) else a :: dedupSorted (b :: t)
  | l => l

def normSet (l : List W) : List W := dedupSorted (l.mergeSort (fun a b => !lexLt b a))

def subsetS (a b : List W) : Bool := a.all (b.contains ·)

def minfam (fam : List (List W)) : List (List W) :=
  let f := dedupSorted ((fam.map normSet).mergeSort (fun a b => !lexLtL b a))
  f.filter fun g => !(f.any fun h => h != g && subsetS h g)

structure St where
  kA : Nat
  kB : Nat
  P : List W
  G : List (W × List (List W))
deriving BEq, Hashable, Inhabited

def mk (kA kB : Nat) (P : List W) (G : List (W × List (List W))) : St :=
  let G1 := (G.filter (fun p => !p.2.isEmpty)).map (fun p => (p.1, minfam p.2))
  { kA, kB, P := normSet P, G := G1.mergeSort (fun a b => !lexLt b.1 a.1) }

def gget (s : St) (a : W) : List (List W) :=
  match s.G.find? (fun p => p.1 == a) with
  | some p => p.2
  | none => []

def chord (t : W) (i : Nat) : Option W :=
  let d := t[i]! ^^^ t[i+1]!
  if d == 0 then none else some (t.take i ++ [d] ++ t.drop (i + 2))

def merge (t : W) (i : Nat) : Option W :=
  if t[i]! == t[i+1]! then some (t.take i ++ t.drop (i + 2)) else none

def unchord (t : W) (i : Nat) : List W :=
  (nz.filter (· != t[i]!)).map fun a => t.take i ++ [a, a ^^^ t[i]!] ++ t.drop (i + 1)

def unmerge (t : W) (i : Nat) : List W := nz.map fun a => t.take i ++ [a, a] ++ t.drop i

def opK (k : Bool) : W → Nat → Option W := if k then chord else merge
def kname (k : Bool) : String := if k then "c" else "m"
def dl (k : Bool) : Nat := if k then 1 else 2

/-- B-side moves (game6 window steps and right anchor, then game7 left/double anchor and wrap). -/
def bMoves (s : St) : List (String × St) := Id.run do
  let mut out : List (String × St) := []
  for i in List.range (s.kB - 1) do
    for k in [true, false] do
      let op := opK k
      let P1 := s.P.filterMap (op · i)
      let G1 := s.G.map fun (a, fam) => (a, fam.map fun g => g.filterMap (op · i))
      out := out ++ [("B" ++ kname k ++ toString i, mk s.kA (s.kB - dl k) P1 G1)]
  if s.kB ≥ 1 then
    let P1 := s.P.flatMap fun w => (nz.filter (· != w.getLast!)).map fun d => w.dropLast ++ [d]
    let G1 := s.G.flatMap fun (a, fam) => nz.map fun e =>
      (a ++ [e], fam.map fun g => (g.filter (·.getLast! != e)).map fun w =>
        w.dropLast ++ [w.getLast! ^^^ e])
    out := out ++ [("Bac", mk (s.kA + 1) s.kB P1 G1)]
    let P1 := s.P.map (·.dropLast)
    let G1 := s.G.flatMap fun (a, fam) => nz.map fun e =>
      (a ++ [e], fam.map fun g => (g.filter (·.getLast! == e)).map (·.dropLast))
    out := out ++ [("Bam", mk (s.kA + 1) (s.kB - 1) P1 G1)]
  if s.kB ≥ 1 then
    for k in [true, false] do
      let op := opK k
      let P1 := s.P.flatMap fun w => nz.filterMap fun e => op (e :: w) 0
      let G1 := s.G.flatMap fun (a, fam) => nz.map fun e =>
        (e :: a, fam.map fun g => g.filterMap fun w => op (e :: w) 0)
      out := out ++ [("Bl" ++ kname k, mk (s.kA + 1) (s.kB - (if k then 0 else 1)) P1 G1)]
  else
    for k in [true, false] do
      let op := opK k
      let P1 := s.P.flatMap fun _ => nz.flatMap fun eL => nz.filterMap fun eR => op [eL, eR] 0
      let G1 := s.G.flatMap fun (a, fam) => nz.flatMap fun eL => nz.map fun eR =>
        let w2 := op [eL, eR] 0
        ([eL] ++ a ++ [eR], fam.map fun g =>
          match w2 with
          | some w => if g.contains [] then [w] else []
          | none => [])
      out := out ++ [("Bd" ++ kname k, mk (s.kA + 2) (if k then 1 else 0) P1 G1)]
  if s.kB ≥ 2 then
    for k in [true, false] do
      let op := opK k
      let rot := fun (w : W) => op (w.drop 1 ++ w.take 1) (s.kB - 2)
      let P1 := (s.P.filter (xs · == 0)).filterMap rot
      let G1 := (s.G.filter (xs ·.1 == 0)).map fun (a, fam) => (a, fam.map fun g => g.filterMap rot)
      out := out ++ [("Bw" ++ kname k, mk s.kA (s.kB - dl k) P1 G1)]
  return out

def aMoves (s : St) : List (String × St) := Id.run do
  let mut out : List (String × St) := []
  for j in List.range (s.kA - 1) do
    for k in [true, false] do
      let k2 := s.kA - dl k
      let un := if k then unchord else unmerge
      let mut G2 : List (W × List (List W)) := []
      for a2 in words k2 do
        let fam := (un a2 j).flatMap (gget s ·)
        if !fam.isEmpty then G2 := G2 ++ [(a2, fam)]
      out := out ++ [("A" ++ kname k ++ toString j, mk k2 s.kB s.P G2)]
  return out

/-- States reachable by at most `depth` A-moves (breadth first), with the first path found. -/
def replies (s1 : St) (maxA depth : Nat) : List (St × List String) := Id.run do
  let mut seen : HashSet St := HashSet.emptyWithCapacity
  seen := seen.insert s1
  let mut out : Array (St × List String) := #[(s1, [])]
  let mut fr : List (St × List String) := [(s1, [])]
  for _ in List.range depth do
    let mut nf : List (St × List String) := []
    for (s, p) in fr do
      for (nm, s2) in aMoves s do
        if !seen.contains s2 then
          seen := seen.insert s2
          out := out.push (s2, p ++ [nm]); nf := nf ++ [(s2, p ++ [nm])]
    fr := nf
  return (out.toList.filter fun x => x.1.kA ≤ maxA)

def alltr (L : Nat) : List W := (words L).filter (xs · == 0)

partial def containsM (memo : IO.Ref (HashMap (List W × Nat) (Option (List (String × Nat)))))
    (S : List W) (L : Nat) : IO (Option (List (String × Nat))) := do
  if let some r := (← memo.get)[(S, L)]? then return r
  let r ← do
    if L ≤ 3 && L != 1 && S == alltr L then pure (some [])
    else if S.isEmpty then pure none
    else
      let mut res := none
      for i in List.range (L - 1) do
        if res.isSome then break
        for k in [true, false] do
          if res.isSome then break
          if L < dl k then continue
          let L2 := L - dl k
          let un := if k then unchord else unmerge
          let S2 := (alltr L2).filter fun t => (un t i).all (S.contains ·)
          if S2.isEmpty then continue
          if let some r ← containsM memo S2 L2 then res := some ((kname k, i) :: r)
      pure res
  memo.modify (·.insert (S, L) r)
  return r

/-- `none` = lost; otherwise the A-scripts for the `n` not settled by `P`. -/
def terminal (memo : IO.Ref (HashMap (List W × Nat) (Option (List (String × Nat))))) (s : St) :
    IO (Option (List (Nat × List (String × Nat)))) := do
  let mut res : List (Nat × List (String × Nat)) := []
  for n in List.range (4 - s.kB) do
    if s.kB + n == 1 then continue
    if s.P.any (fun w => (words n).any fun f => xs (w ++ f) == 0) then continue
    let OK := normSet ((words s.kA).flatMap fun a => ((words n).filter fun f =>
      xs (a ++ f) == 0 && (gget s a).all (!·.isEmpty)).map (a ++ ·))
    match ← containsM memo OK (s.kA + n) with
    | none => return none
    | some r => res := res ++ [(n, r)]
  return some res

def full (s : St) : Bool := s.P.length == (words s.kB).length

def initial : St := Id.run do
  let cols := fun (w : W) => w.foldl (fun c e => c ++ [c.getLast! ^^^ e]) [0]
  let mut P : List W := []
  for w in words 4 do
    let c := cols w
    if (dedupSorted (c.mergeSort)).length == 4 && c[0]! != c[4]! then P := P ++ [w]
  let mut G : List (W × List (List W)) := []
  for a in words 2 do
    let cx := a[0]!
    let mut g : List W := []
    for w in words 4 do
      let c := cols w
      if xs w == xs a && cx != c[0]! && cx != c[4]! && (dedupSorted ((cx :: c).mergeSort)).length == 4 then
        g := g ++ [w]
    G := G ++ [(a, [g])]
  return mk 2 4 P G

inductive Node where
  | win
  | lost
  | node (mv : List (String × List (St × List String)))

def wordLean (w : W) : String :=
  "[" ++ ", ".intercalate (w.map fun x => ".c" ++ toString x) ++ "]"
def wlLean (ws : List W) : String := "[" ++ ", ".intercalate (ws.map wordLean) ++ "]"
def stepLean (nm : String) (i : Nat) : String :=
  "(" ++ (if nm == "c" then "true" else "false") ++ ", " ++ toString i ++ ")"

def main : IO Unit := do
  let memo ← IO.mkRef ({} : HashMap (List W × Nat) (Option (List (String × Nat))))
  let s0 := initial
  let mut nodes : HashMap St Node := {}
  let mut order : List St := [s0]
  let mut seen : HashSet St := HashSet.emptyWithCapacity
  seen := seen.insert s0
  while !order.isEmpty do
    let s := order.head!
    order := order.tail
    if full s then nodes := nodes.insert s .win; continue
    if (← terminal memo s).isNone then nodes := nodes.insert s .lost; continue
    let mut mv : List (String × List (St × List String)) := []
    for (nm, s1) in bMoves s do
      let opts := replies s1 3 2
      mv := mv ++ [(nm, opts)]
      for (t, _) in opts do
        if !seen.contains t then
          seen := seen.insert t; order := t :: order
    nodes := nodes.insert s (.node mv)
  -- winning positions: greatest fixpoint
  let mut good : HashSet St := {}
  for (s, v) in nodes.toList do
    match v with
    | .lost => pure ()
    | _ => good := good.insert s
  let mut ch := true
  while ch do
    ch := false
    for (s, v) in nodes.toList do
      if !good.contains s then continue
      match v with
      | .node mv =>
        if mv.any (fun (_, opts) => !opts.any fun (t, _) => good.contains t) then
          good := good.erase s; ch := true
      | _ => pure ()
  if !good.contains s0 then throw (IO.userError "initial position does not win")
  IO.eprintln s!"positions {nodes.size}, winning {good.size}"
  -- extract a strategy: three preference orders, keep the smallest
  let mut best : Option (Array St × HashMap St (List (String × List String × St))) := none
  for pref in [0, 1, 2] do
    let mut chosen : HashMap St (List (String × List String × St)) := {}
    let mut reach : List St := [s0]
    let mut sn : HashSet St := HashSet.emptyWithCapacity
    sn := sn.insert s0
    let mut ordr : Array St := #[s0]
    while !reach.isEmpty do
      let s := reach.head!
      reach := reach.tail
      match nodes[s]? with
      | some (.node mv) =>
        let mut chs : List (String × List String × St) := []
        for (nm, opts) in mv do
          let c := opts.filter fun (t, _) => good.contains t
          let key := fun (x : St × List String) =>
            let nf := if full x.1 then 0 else 1
            let ns := if sn.contains x.1 then 0 else 1
            match pref with
            | 0 => [nf, ns, x.1.kA, x.2.length]
            | 1 => [ns, x.1.kA, x.2.length]
            | _ => [nf, x.1.kA, ns, x.2.length]
          let cs := c.mergeSort (fun x y => !lexLt (key y) (key x))
          let (t, p) := cs.head!
          chs := chs ++ [(nm, p, t)]
          if !sn.contains t then
            sn := sn.insert t; reach := t :: reach; ordr := ordr.push t
        chosen := chosen.insert s chs
      | _ => pure ()
    match best with
    | none => best := some (ordr, chosen)
    | some (_, bc) => if chosen.size < bc.size then best := some (ordr, chosen)
  let some (ordr, chosen) := best | throw (IO.userError "no strategy")
  let mut ids : HashMap St Nat := {}
  for s in ordr do ids := ids.insert s ids.size
  let mut items : Array String := #[]
  for s in ordr do
    let G := "[" ++ ", ".intercalate (s.G.map fun (a, fam) =>
      "(" ++ wordLean a ++ ", [" ++ ", ".intercalate (fam.map wlLean) ++ "])") ++ "]"
    let mut term : List String := []
    let mut edges : List String := []
    if !full s then
      let some t ← terminal memo s | throw (IO.userError "lost position in strategy")
      term := t.map fun (n, sc) =>
        "(" ++ toString n ++ ", [" ++ ", ".intercalate (sc.map fun (nm, i) => stepLean nm i) ++ "])"
      for (mvn, path, t) in chosen[s]?.getD [] do
        let k := mvn.toList[2]! == 'c'
        let kind := mvn.toList[1]!
        let k := if kind == 'c' then true else if kind == 'm' then false else k
        let i := if kind == 'a' then s.kB - 1 else if kind == 'l' then 1000
          else if kind == 'd' then 1001 else if kind == 'w' then 1002 else (String.mk (mvn.toList.drop 2)).toNat!
        let R := "[" ++ ", ".intercalate (path.map fun nm =>
          stepLean (String.mk [nm.toList[1]!]) (String.mk (nm.toList.drop 2)).toNat!) ++ "]"
        edges := edges ++ ["((" ++ (if k then "true" else "false") ++ ", " ++ toString i ++ "), (" ++
          R ++ ", " ++ toString (ids[t]?.getD 0) ++ "))"]
    items := items.push ("  { kA := " ++ toString s.kA ++ ", kB := " ++ toString s.kB ++ ",\n    P := " ++
      wlLean s.P ++ ",\n    G := " ++ G ++ ",\n    term := [" ++ ", ".intercalate term ++
      "],\n    edges := [" ++ ", ".intercalate edges ++ "] }")
  IO.eprintln s!"strategy positions {ordr.size}"
  let out := "import FourColorGeometry.StromquistGame2\n\n" ++
    "/-! Two-sided game certificate for Stromquist's Theorem 4, written by `GenThm4` at build time\n" ++
    "and checked here by the kernel. -/\n\n" ++
    "namespace FourColor\nnamespace Stromquist\n\nopen Color\n\ndef cert7 : List GSt := [\n" ++
    ",\n".intercalate items.toList ++ "\n]\n\n" ++
    "theorem cert7_ok : certOK2 cert7 = true := by decide +kernel\n\nend Stromquist\nend FourColor\n"
  IO.print out
