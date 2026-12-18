import GenFan
import GenKempe
/-! The class-round search of the n-3 fan (fanrun.py / fanclean.py) in Lean. Classes = every (sig, tail) of a canonical
reducer-allowed word (all_keys, CAP 1) plus the supplied landing classes. Round r tries every class not yet won
against G0Fan + the classes won in rounds < r, splits 0, 1, 2 in turn; a class is won by the first split whose Kempe
step (GenKempe.solve) is a WIN. Output: (key, round, split) for every class, as the clean record's `level` + splits. -/
namespace GenFan

def tailOk (par : Nat) (T : List Nat) : Bool :=
  let TL := T.length
  let B := 0
  let noRep := (List.range (TL - 1)).all fun i => T[i]! != T[i + 1]!
  noRep && (if par == 0 then T[1]! == B && T[5]! == B && T[3]! != B
            else T[6]! == B && T[1]! == T[3]! && T[3]! != B && T[4]! != B && T[5]! != B)

/-- canonical: each color is at most one more than the largest so far (starting from `mx`) -/
def canonFrom (mx : Int) (w : List Nat) : Option Int := Id.run do
  let mut m := mx
  for c in w do
    if (c : Int) > m + 1 then return none
    m := max m c
  return some m

def allKeys (par : Nat) : Array Key := Id.run do
  let TL := if par == 0 then 8 else 9
  let B := 0
  let mut TS : Array (List Nat) := #[]
  for t in [0:4 ^ TL] do
    let T := (List.range TL).map fun i => (t / 4 ^ (TL - 1 - i)) % 4
    if tailOk par T && T[0]! != B && T[TL - 1]! != B then TS := TS.push T
  let mut keys : Std.HashSet Key := {}
  for j in [2:5] do
    for y in [0:3 ^ j] do
      let ys := (List.range j).map fun i => (y / 3 ^ (j - 1 - i)) % 3 + 1
      let w := B :: ys.flatMap (fun c => [c, B])
      match canonFrom (-1) w with
      | none => pure ()
      | some mx =>
        let sg := (List.range 4).map fun c => min (ys.count c) 1
        for T in TS do
          if (canonFrom mx T).isSome then keys := keys.insert (sg, T)
  return keys.toArray

def kname (k : Key) : String :=
  String.join (k.1.map toString) ++ "|" ++ String.ofList (k.2.map fun x => "abcd".toList[x]!)

/-- rounds: returns (kname, round, split) for every won class, and the names never won -/
def rounds (par : Nat) (keys : Array Key) (log : String → IO Unit) (NW : Nat := 4) : IO (Array (String × Nat × Nat) × Array String) := do
  let G0 := forget G0Fan
  let mut won : Array (Key × Nat × Nat) := #[]
  let mut wonS : Std.HashSet Key := {}
  for rnd in [1:14] do
    let todo := keys.filter (!wonS.contains ·)
    if todo.isEmpty then break
    let t0 ← IO.monoMsNow
    let G := if won.isEmpty then union #[G0] else union #[G0, forget (classNfa par (won.map (·.1)) false)]
    let gt := ser (traceNfa G)
    -- solve the round's classes in NW parallel workers (worker w takes classes w, w + NW, ...)
    let solveOne := fun (k : Key) => Id.run do
      let W := ser (traceNfa (classNfa par #[k] true))
      let mut res : Option Nat := none
      for sp in [0, 1, 2] do
        let (v, _) := GenKempe.solve (s!"{SKIP sp}\n" ++ W ++ gt) (emit := false)
        if v.startsWith "WIN" then res := some sp; break
      return (k, res)
    let workers ← (Array.range NW).mapM fun w => IO.asTask (prio := .dedicated) do
      let mut out := #[]
      let mut i := w
      while i < todo.size do
        out := out.push (solveOne todo[i]!); i := i + NW
      return out
    let mut res0 : Array (Key × Option Nat) := #[]
    for t in workers do res0 := res0 ++ (← IO.ofExcept t.get)
    let results := res0.qsort (fun a b => kname a.1 < kname b.1)
    let tasks := results
    let mut new : Array (Key × Nat × Nat) := #[]
    for t in tasks do
      match t with
      | (k, some sp) => new := new.push (k, rnd, sp)
      | _ => pure ()
    for (k, r, s) in new do won := won.push (k, r, s); wonS := wonS.insert k
    log s!"round {rnd}: todo {todo.size}, won {new.size}, target trace states {(gt.splitOn " ")[0]!}, {(← IO.monoMsNow) - t0} ms"
    if new.isEmpty then break
  let left := (keys.filter (!wonS.contains ·)).map kname
  return (won.map fun (k, r, s) => (kname k, r, s), left)

end GenFan
