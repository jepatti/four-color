import GenBulkCmd
import Ring14.Configs
import FourColor.Bulk.Reducible
/-! Writes `RedW1.lean` .. `RedW8.lean`: the bulk reducibility certificates of the eight ring-12 wheels of
`Ring14.Configs`, computed by the compiled generator `GenBulk` at build time (nothing is stored); with the extra argument
`X`, the control `RedX*` (the wheel 7:6^7, ring 14, eleven modules), which the kernel must reject.
Adapted from the Heesch package's `Heesch/Gen/WriteBulk.lean`.
Usage: `lean --run Ring14/Gen/WriteBulkR.lean <outdir> [X]`. The kernel checks every certificate in the written files. -/
open GenBulk

def enc (c : FourColor.Config) : Cfg :=
  ⟨c.sym, c.contract, c.prog.map fun s => decodeStep (match s with
      | .R n => 100 + n | .R' => 0 | .Y => 1 | .H => 2 | .U => 3 | .K => 4 | .A => 5)⟩


open FourColor FourColor.Bulk in
/-- a plane given as hex chunks (least significant first, `2^14` bits each) -/
def natOfChunks (cs : Array String) : Nat := Id.run do
  let mut acc := 0
  for c in cs.reverse do
    let v := c.foldl (fun a ch => 16 * a + (if ch.isDigit then ch.toNat - '0'.toNat else ch.toNat - 'a'.toNat + 10)) 0
    acc := (acc <<< 16384) ||| v
  return acc

def hexDigit (d : Nat) : Char := "0123456789abcdef".toList[d]!

/-- hex chunks of a number, least significant first, as `lit` expects -/
def chunksOfNat (n N : Nat) : Array String := Id.run do
  let nch := (N + CHUNK - 1) / CHUNK
  let mut out := #[]
  let mut x := n
  for _ in [0:nch] do
    let c := x % 2 ^ CHUNK
    x := x >>> CHUNK
    out := out.push (if c == 0 then "0" else String.ofList ((Nat.toDigits 16 c)))
  return out

def litN (n N : Nat) : String := lit (chunksOfNat n N)
def litL (l : List Nat) (N : Nat) : String := "[\n  " ++ ",\n  ".intercalate (l.map (litN · N)) ++ "]"

def stepS : FourColor.CpStep → String
  | .R n => s!".R {n}" | .R' => ".R'" | .Y => ".Y" | .H => ".H" | .U => ".U" | .K => ".K" | .A => ".A"

/-- fold-chain budget: about four steps at ring 15 per declaration -/
def FOLDB : Nat := 4 * 3 ^ 15

def permNames : List String := ["e123", "e132", "e213", "e231", "e312", "e321"]

open FourColor FourColor.Bulk in
/-- `bulkFinal cp = B` as a chain of short folds: the program (reversed, after its first step `Y`) is cut
into pieces whose cost (about `3 ^ S` per step) stays under `budget`; each piece's end state is a literal. -/
def foldChain (pre lhs bname : String) (cp : CProg) (budget : Nat) : String := Id.run do
  let r := cp.reverse
  -- leading rotations are skipped; the first other step fixes the start state (as in `bulkFinalState`)
  let nR := (r.takeWhile fun s => match s with | .R _ => true | _ => false).length
  let r1 := r.drop nR
  let hd := r1.headD .R'
  let rp := r1.drop 1
  let (st0, st0S, lem) : (ℕ × List ℕ × ℕ) × String × String := match hd with
    | .Y => ((2 ^ 21, [0, 1, 2], 3), "(2 ^ 21, [0, 1, 2], 3)", "bulkFinalState_Y")
    | .U => ((2 ^ 36 ||| 1, [0, 1, 2, 3], 4), "(2 ^ 36 ||| 1, [0, 1, 2, 3], 4)", "bulkFinalState_U")
    | s => (bulkStep s (1, [0, 1], 2), s!"(bulkStep {stepS s} (1, [0, 1], 2))", s!"bulkFinalState_{(stepS s).drop 1}")
  let pfx := String.join ((r.take (nR + 1)).map fun s => s!"{stepS s} :: ")
  let rlem := String.join ((List.range nR).map fun _ => "(bulkFinalState_R _ _).trans (")
  let rclose := String.join ((List.range nR).map fun _ => ")")
  let mut st : ℕ × List ℕ × ℕ := st0
  let mut chunks : Array (List CpStep × (ℕ × List ℕ × ℕ)) := #[]
  let mut cur : List CpStep := []
  let mut cost := 0
  for s in rp do
    let st' := bulkStep s st
    let c := 3 ^ st'.2.2
    if cost + c > budget && !cur.isEmpty then
      chunks := chunks.push (cur.reverse, st)
      cur := []; cost := 0
    cur := s :: cur; cost := cost + c; st := st'
  chunks := chunks.push (cur.reverse, st)
  let mut out := ""
  let mut prev := st0S
  for i in [0:chunks.size] do
    let (c, (M, o, S)) := chunks[i]!
    let ol := "[" ++ ", ".intercalate (o.map toString) ++ "]"
    out := out ++ s!"def {pre}C{i} : CProg := [{", ".intercalate (c.map stepS)}]

def {pre}M{i} : ℕ := {litN M (3 ^ S)}

theorem {pre}e{i} : bulkFold {pre}C{i} {prev} = ({pre}M{i}, {ol}, {S}) := by decide +kernel

"
    prev := s!"({pre}M{i}, {ol}, {S})"
  let k := chunks.size
  let app := (List.range k).foldr (fun i acc => if acc == "" then s!"{pre}C{i}" else s!"({pre}C{i} ++ {acc})") ""
  let chain := (List.range k).foldr (fun i acc => if acc == "" then s!"{pre}e{i}" else s!"(bulkFold_chain {pre}e{i} {acc})") ""
  -- the alignment: one swap per declaration
  let S := st.2.2
  let lst := fun (l : List Nat) => "[" ++ ", ".intercalate (l.map toString) ++ "]"
  let tl := (S - 1) :: List.range (S - 1)
  let mut ts := tl
  let mut os := st.2.1
  let mut M := st.1
  let mut prevA := s!"{pre}M{k - 1}"
  let mut na := 0
  let mut steps : Array (Option (Nat × Nat × String)) := #[]   -- none = equal step; some (s, t, hyp name)
  while true do
    match ts, os with
    | t :: ts', s :: os' =>
      if s = t then
        steps := steps.push none; ts := ts'; os := os'
      else
        let M' := swapAll S s t M
        out := out ++ s!"def {pre}A{na} : ℕ := {litN M' (3 ^ S)}

theorem {pre}s{na} : swapAll {S} {s} {t} {prevA} = {pre}A{na} := by decide +kernel

"
        steps := steps.push (some (s, t, s!"{pre}s{na}"))
        prevA := s!"{pre}A{na}"; na := na + 1
        M := M'; ts := ts'; os := os'.map (tau s t)
    | _, _ => break
  let alT := steps.foldr (fun o acc => match o with
    | none => s!"(alignMask_eq_chain {acc})"
    | some (_, _, h) => s!"(alignMask_ne_chain (by decide) {h} {acc})") s!"(alignMask_nil_chain {S} _ _)"
  out := out ++ s!"theorem {pre}rev : ({lhs}).reverse = {pfx}{app} := by decide +kernel

theorem {pre}st : bulkFinalState ({lhs}).reverse = ({pre}M{k - 1}, {lst st.2.1}, {S}) :=
  (congrArg bulkFinalState {pre}rev).trans ({rlem}({lem} _).trans {chain}{rclose})

theorem {pre}al : alignMask {S} {lst tl} {lst st.2.1} {pre}M{k - 1} = {prevA} :=
  {alT}

theorem {pre}pr : project {S - 1} {prevA} = {bname} := by decide +kernel

theorem h{bname} : bulkFinal {lhs} = {bname} :=
  bulkFinal_of_state {pre}st
    ((congrArg (fun l => project {S - 1} (alignMask {S} l {lst st.2.1} {pre}M{k - 1})) (by decide : ({S} - 1) :: List.range ({S} - 1) = {lst tl})).trans
      ((congrArg (project {S - 1}) {pre}al).trans {pre}pr))
"
  return out

open FourColor FourColor.Bulk in
def fileText (nm : String) (fc : FourColor.Config) (cfgMod : String := "Ring14.Configs") : String := Id.run do
  let cf := enc fc
  let n := (cprsize cf.prog).toNat
  let good := cpcolorStored cf.prog
  let ctr := match contractProg cf with | some c => cpcolorStored c | none => {}
  let P := planes n good ctr
  let m := n - 1; let N := 3 ^ m
  let Rc := (Array.range 7).map fun b => planeChunks N fun i => !P.good[i]! && (P.rank[i]! >>> b) % 2 == 1
  let Cc := (Array.range 4).map fun b => planeChunks N fun i => (P.choice[i]! >>> b) % 2 == 1
  let R : List Nat := Rc.toList.map natOfChunks
  -- the witness planes, one color permutation at a time (`minPerm` is a fold over `allPerms`)
  let gs := allPerms.toArray
  let mut Ms : Array (List Nat) := Array.replicate 7 []
  Ms := Ms.set! 6 R
  for k' in [0:6] do
    let k := 5 - k'
    Ms := Ms.set! k (minPlanes m (permPlanes gs[k]!⁻¹ m R) Ms[k + 1]!)
  -- the configuration's colorings, closed under the permutations
  let BF := bulkFinal fc.prog
  let pc := fun (Φ : Nat) => Id.run do
    let mut Q : Array Nat := Array.replicate 7 0
    for k' in [0:6] do
      let k := 5 - k'
      Q := Q.set! k (permMask gs[k]! m Φ ||| Q[k + 1]!)
    return Q
  let QB := pc BF
  let cpc := (cfctr fc.prog (List.replicate (cprsize fc.prog) false) (cfcontractMask fc)).getD []
  let KB := bulkFinal cpc
  let CM := certMask m R
  let QK := pc CM
  let SEP := ",\n  "
  let pg := 1
  let pairs := Id.run do
    let mut ps := #[]
    for q in [0:n] do
      for p in [0:q] do ps := ps.push (p, q)
    return ps
  let groups := (Array.range ((pairs.size + pg - 1) / pg)).map fun g => pairs.extract (pg*g) (pg*g+pg)
  let pl := fun (grp : Array (Nat × Nat)) => ", ".intercalate (grp.toList.map fun (p, q) => s!"({p}, {q})")
  let mname := fun (k : Nat) => if k = 0 then "H" else if k = 6 then "R" else s!"M{k}"
  let qname := fun (pre : String) (k : Nat) => if k = 6 then "0" else s!"{pre}{k}"
  let rdefs := String.join ((List.range Rc.size).map fun j =>
    "/-- Rank plane " ++ toString j ++ ". -/\ndef R" ++ toString j ++ " : ℕ := " ++ lit Rc[j]! ++ "\n\n")
  let rnames := ", ".intercalate ((List.range Rc.size).map fun j => "R" ++ toString j)
  let NZ := nonZero m R
  let mut lines := #[s!"import FourColor.Bulk.Reducible
import FourColor.Bulk.Lit
import {cfgMod}
import Hub7.BulkSplit

/-!
# The ring-12 wheel {nm} is reducible

Ring size {n}: {N} traces, argued in bulk. Written at build time by `Ring14/Gen/WriteBulkR.lean`;
every declaration below is one kernel computation. Intermediate planes (the witness planes one color
permutation at a time, the colorings of the configuration and of its contract, closed one permutation at
a time) are stated as literals and checked one step per declaration, which keeps the kernel's memory low.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace FourColor
namespace Bulk
namespace Ring14{nm}

/-- The configuration. -/
def cf : Config := FourColor.Ring14.h{nm}

/-- The number of stored digits: the ring size less one. -/
def m : ℕ := {m}

{rdefs}/-- Rank planes: bit `b` of the rank of trace `i`; all bits set means \"not certified\". -/
def R : List ℕ := [{rnames}]

/-- Choice planes: the position each certified trace is argued with. -/
def C : List ℕ := [
  {SEP.intercalate (Cc.toList.map lit)}]

theorem hcf : cprsize cf.prog = m + 1 := by decide +kernel
"]
  -- witness planes: each permuted plane, then each fold step, one declaration each; one module per step
  for k' in [0:6] do
    let k := 5 - k'
    lines := lines.push s!"%%SECTION A{k}%%"
    let g := s!"EdgePerm.{permNames[k]!}⁻¹"
    for j in [0:R.length] do
      lines := lines.push s!"def P{k}_{j} : ℕ := {litN (permMask gs[k]!⁻¹ m R[j]!) N}

theorem hP{k}_{j} : permMask {g} m R{j} = P{k}_{j} := by decide +kernel
"
    let pk := "[" ++ ", ".intercalate ((List.range R.length).map (s!"P{k}_{·}")) ++ "]"
    let hps := ", ".intercalate ((List.range R.length).map (s!"hP{k}_{·}"))
    lines := lines.push s!"theorem hPP{k} : permPlanes {g} m R = {pk} := by
  simp only [permPlanes, R, List.map_cons, List.map_nil, {hps}]

def {mname k} : List ℕ := {litL Ms[k]! N}

theorem s{mname k} : minPlanes m {pk} {mname (k + 1)} = {mname k} := by
  decide +kernel
"
  lines := lines.push s!"theorem hH : H = minPerm m R :=
  (minPerm_steps hPP5 sM5 hPP4 sM4 hPP3 sM3 hPP2 sM2 hPP1 sM1 hPP0 sH).symm
"
  -- permutation closures
  let closure := fun (pre src : String) (Q : Array Nat) => Id.run do
    let mut out := #[]
    for k' in [0:6] do
      let k := 5 - k'
      out := out.push s!"def {pre}{k} : ℕ := {litN Q[k]! N}

theorem h{pre}{k} : (permMask EdgePerm.{permNames[k]!} m {src} ||| {qname pre (k + 1)}) = {pre}{k} := by
  decide +kernel
"
    return out
  let simpQ := fun (pre : String) => ", ".intercalate ((List.range 6).reverse.map (s!"h{pre}{·}"))
  lines := lines.push "%%SECTION B%%"
  lines := lines.push s!"/-- The configuration's colorings. -/
def BF : ℕ := {litN BF N}

{foldChain "fB" "cf.prog" "BF" fc.prog FOLDB}"
  lines := lines ++ closure "QB" "BF" QB
  lines := lines.push s!"theorem hgood : goodCheck m R cf.prog = true := by
  rw [goodCheck, hBF]
  simp only [permClose, allPerms, List.foldr_cons, List.foldr_nil, {simpQ "QB"}]
  decide +kernel

theorem hchoice : choiceCheck m R C = true := by decide +kernel
%%SECTION C%%
/-- The contract program. -/
def cpc : CProg := [{", ".intercalate (cpc.map stepS)}]

theorem hcpc : cfctr cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) = some cpc := by
  decide +kernel

/-- The contract's colorings. -/
def KB : ℕ := {litN KB N}

{foldChain "fK" "cpc" "KB" cpc FOLDB}
/-- The certified traces. -/
def CM : ℕ := {litN CM N}

theorem hCM : certMask m R = CM := by decide +kernel
"
  lines := lines ++ closure "QK" "CM" QK
  lines := lines.push s!"theorem hvalid : validCtrm (cfcontractMask cf) cf.prog = true := by decide +kernel

theorem hctr : contractCheck cf m R = true := by
  rw [contractCheck, hcpc]
  simp only [knownMask, hCM, permClose, allPerms, List.foldr_cons, List.foldr_nil, {simpQ "QK"}, hKB, hvalid,
    Bool.true_and]
  decide +kernel
"
  lines := lines.push "%%SECTION P%%"
  lines := lines.push s!"/-- The certified traces of positive rank. -/
def NZ : ℕ := {litN NZ N}

theorem hNZ : nonZero m R = NZ := by decide +kernel
"
  for g in [0:groups.size] do
    let grp := groups[g]!
    lines := lines.push s!"/-- Pair checks {grp[0]!} to {grp.back!}. -/
theorem pairs_{g} : [{pl grp}].all
    (fun pq => pairOk m pq.1 pq.2 R H (pairChoice m R C pq.1 pq.2)) = true := by
  simp only [pairChoice, hNZ]
  decide +kernel
"
  let names := ", ".intercalate ((List.range groups.size).map fun g => "pairs_" ++ toString g)
  let pls := " ++ ".intercalate (groups.toList.map fun grp => "[" ++ pl grp ++ "]")
  lines := lines.push s!"theorem hpairs : allPairs m R H C = true := by
  rw [allPairs, show pairList m = {pls} from by decide]
  simp only [List.all_append, Bool.and_true, Bool.true_and,
    {names}]
%%SECTION F%%
/-- **The ring-12 wheel {nm} is reducible.** -/
theorem cred : CfReducible FourColor.Ring14.h{nm} :=
  cfReducible_of_bulkChecks cf m hcf R H C (by rw [hH, length_minPerm]) (by decide) hH hgood hchoice hpairs hctr

end Ring14{nm}
end Bulk
end FourColor
"
  -- every definition is noncomputable: the kernel evaluates them, and no compiled code is generated for the
  -- large literals (which would cost minutes per module under `lake build`)
  return ("\n".intercalate lines.toList).replace "\ndef " "\nnoncomputable def "

/-- split the text at the section markers into modules `Red{nm}{X}` (the last one is `Red{nm}`) -/
def writeModules (dir nm txt : String) : IO Unit := do
  let parts := txt.splitOn "%%SECTION "
  let head := parts[0]!
  -- the header: everything up to and including the namespace lines
  let hdrEnd := "namespace Ring14" ++ nm ++ "\n"
  let pre := (head.splitOn hdrEnd)[0]! ++ hdrEnd
  let ftr := "\nend Ring14" ++ nm ++ "\nend Bulk\nend FourColor\n"
  let body0 := (head.splitOn hdrEnd)[1]!
  let imps := fun (l : List String) => String.join (l.map fun x => s!"import Ring14.Red{nm}{x}\n")
  let preNo := String.join ((pre.splitOn "\n").filter (fun l => !l.startsWith "import ") |>.map (· ++ "\n"))
  let preNo := (preNo.dropEnd 1).toString
  IO.FS.writeFile s!"{dir}/Red{nm}D.lean" (pre ++ body0 ++ ftr)
  let deps : String → List String := fun x => match x with
    | "A5" => ["D"] | "A4" => ["A5"] | "A3" => ["A4"] | "A2" => ["A3"] | "A1" => ["A2"] | "A0" => ["A1"]
    | "B" => ["D"] | "C" => ["D"] | "P" => ["A0"] | _ => ["A0", "B", "C", "P"]
  for part in parts.drop 1 do
    let x := (part.splitOn "%%")[0]!
    let body := ((part.splitOn "%%").drop 1) |> "%%".intercalate
    let fname := if x == "F" then s!"Red{nm}" else s!"Red{nm}{x}"
    IO.FS.writeFile s!"{dir}/{fname}.lean" (imps (deps x) ++ preNo ++ body ++ (if x == "F" then "" else ftr))

open FourColor.Ring14 in
def heeschAll : List (String × FourColor.Config) :=
  [("W1", hW1), ("W2", hW2), ("W3", hW3), ("W4", hW4), ("W5", hW5), ("W6", hW6), ("W7", hW7), ("W8", hW8), ("W9", hW9), ("W10", hW10), ("W11", hW11), ("W12", hW12), ("W13", hW13), ("W14", hW14), ("W15", hW15), ("W16", hW16), ("W17", hW17), ("W18", hW18), ("W19", hW19), ("W20", hW20), ("W21", hW21), ("W22", hW22), ("W23", hW23), ("W24", hW24), ("W25", hW25), ("W26", hW26), ("W27", hW27), ("W28", hW28), ("W29", hW29), ("W30", hW30), ("W31", hW31), ("W32", hW32), ("W33", hW33), ("W34", hW34), ("W35", hW35), ("W36", hW36), ("W37", hW37), ("W38", hW38), ("W39", hW39), ("W40", hW40), ("W41", hW41), ("W42", hW42), ("W43", hW43), ("W44", hW44), ("W45", hW45), ("W46", hW46), ("W47", hW47), ("W48", hW48), ("W49", hW49), ("W50", hW50), ("W51", hW51)]

open FourColor.Ring14 in
/-- the control (written only when named on the command line) -/
def clusAll : List (String × FourColor.Config) := [("X", hX)]

/-- Configurations with ring at least `SPLIT` are cut into eleven modules; smaller ones are one file. -/
def SPLIT : Nat := 13

/-- the text as one module (section markers dropped) -/
def oneModule (txt : String) : String :=
  "\n".intercalate ((txt.splitOn "\n").filter (fun l => !l.startsWith "%%SECTION "))

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let only := args.drop 1
  for (nm, c) in heeschAll ++ clusAll do
    if !only.isEmpty && !only.contains nm then continue
    if only.isEmpty && (clusAll.map (·.1)).contains nm then continue
    let t0 ← IO.monoMsNow
    let txt := fileText nm c "Ring14.Configs"
    let ring := (FourColor.cprsize c.prog)
    if ring ≥ SPLIT then writeModules dir nm txt
    else IO.FS.writeFile s!"{dir}/Red{nm}.lean" (oneModule txt)
    IO.println s!"Red{nm} (ring {ring}{if ring ≥ SPLIT then ", 11 modules" else ""}): {txt.length} chars, {(← IO.monoMsNow) - t0} ms"
