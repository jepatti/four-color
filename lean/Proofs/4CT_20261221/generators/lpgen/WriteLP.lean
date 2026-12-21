import FourColor.Count.KBridge
import FourColor.Count.Piece1014B
import FourColor.Count.Piece553B
import FourColor.Count.Piece465B
/-! WriteLP: the block-count LP of a piece in the Lean trace frame, as sparse rows `G w ≥ h`
(orbit rows from `orbPred`, class rows from `clsPred`), for the compiled solver.  Run with
`lake env lean --run WriteLP.lean NS OUT`. -/
open FourColor FourColor.Count

def code (x : List Color) : Nat := x.foldr (fun c a => 4 * a + (match c with | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3)) 0

def emit (n : Nat) (cf : Config) (R : List Nat) (out : String) : IO Unit := do
  let m := n - 1
  let T := planesTree m (Bulk.knownMask m R)
  let cct := (contractCtree cf).getD .empty
  let mut vars : Array Nat := #[]
  let mut ix : Std.HashMap Nat Nat := {}
  for e in allT m do
    if decide (e.sum ≠ 0) && Ctree.mem T (evenize e) then
      let c := code (completeTrace e); ix := ix.insert c vars.size; vars := vars.push c
  let mut rows : Array (Array (Nat × Int) × Int) := #[]
  let mut seen : Std.HashSet (List (Nat × Int)) := {}
  let mut ng := 0
  for w in allGrams n do
    ng := ng + 1
    let ml := matchList w
    if balanced 0 false w && ml.all (inU n T) then
      let r := (ml.map fun x => (ix.get! (code x), (1 : Int))).toArray.qsort (·.1 < ·.1)
      if !seen.contains r.toList then seen := seen.insert r.toList; rows := rows.push (r, 0)
  let nO := rows.size
  for e in allT m do
    if decide (e.sum ≠ 0) && Ctree.mem T (evenize e) then
      let x := completeTrace e
      let mut acc : Std.HashMap Nat Int := {}
      for g in allPerms do
        match ix.get? (code (x.map g.apply)) with
        | some j => acc := acc.insert j (acc.getD j 0 - 1)
        | none => pure ()
      let r := acc.toArray.qsort (·.1 < ·.1)
      let hh : Int := if Ctree.mem cct (evenize e) then 1 else 0
      let key := (1000000000, hh) :: r.toList
      if !seen.contains key then seen := seen.insert key; rows := rows.push (r, hh)
  let nnz := rows.foldl (fun a r => a + r.1.size) 0
  let ptr := rows.foldl (fun (a : Array Nat) r => a.push (a.back! + r.1.size)) #[0]
  let sp := fun (l : List String) => " ".intercalate l
  IO.FS.writeFile out (s!"{vars.size} {rows.size} {nnz}\n" ++ sp (ptr.toList.map toString) ++ "\n" ++
    sp ((rows.toList.flatMap fun r => r.1.toList.map (toString ·.1))) ++ "\n" ++
    sp ((rows.toList.flatMap fun r => r.1.toList.map (toString ·.2))) ++ "\n" ++
    sp (rows.toList.map (toString ·.2)) ++ "\n" ++ sp (vars.toList.map toString) ++ "\n")
  IO.println s!"{out}: grams {ng}, vars {vars.size}, orbit rows {nO}, class rows {rows.size - nO}, nnz {nnz}"

def main (args : List String) : IO Unit := do
  match args with
  | ["1014", out] => emit 10 Piece1014.cfP Piece1014.bR out
  | ["553", out] => emit 11 Piece553.cfP Piece553.bR out
  | ["465", out] => emit 12 Piece465.cfP Piece465.bR out
  | _ => throw (IO.userError "usage: 1014|553|465 OUT")
