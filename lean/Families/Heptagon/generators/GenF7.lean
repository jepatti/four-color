import GenFan
import GenFan3
import GenG0F7
import GenKempe
import GenFiles
/-! Heptagon (F7) pieces of the joined pipeline (same shape as GenH6). Odd n: the 88 class automata of the odd search
record (records/f7_1.txt: `level split name start acc edges`, edges `i.c.j`), grouped into one class step per
(level, split). -/
namespace GenFan

structure F7Fam where
  name : String
  level : Nat
  split : Nat
  nfa : NFA Unit
deriving Inhabited

def parseNats (s : String) : Array Nat := ((s.splitOn ",").filter (· ≠ "")).toArray.map String.toNat!

/-- one record line -> its class automaton (state numbering as in the record) -/
def f7ParseFam (l : String) : Option F7Fam := do
  let ws := (l.splitOn " ").toArray
  guard (ws.size ≥ 5)
  let st := parseNats ws[3]!; let ac := parseNats ws[4]!
  let es := (ws.extract 5 ws.size).map fun e => (parseNats (e.replace "." ","))
  let n := es.foldl (fun m e => max m (max e[0]! e[2]! + 1)) (st.foldl (fun m x => max m (x + 1)) (ac.foldl (fun m x => max m (x + 1)) 0))
  let mut tr : Array (Array (Array Nat)) := Array.replicate n (Array.replicate 4 #[])
  for e in es do
    tr := tr.modify e[0]! fun row => row.modify e[1]! (·.push e[2]!)
  tr := tr.map (·.map (·.qsort (· < ·)))
  let acc := (Array.range n).map (ac.contains ·)
  return ⟨ws[2]!, ws[0]!.toNat!, ws[1]!.toNat!, { names := Array.replicate n (), tr, start := st, acc }⟩

def f7LoadFams (path : String) : IO (Array F7Fam) := do
  return ((← IO.FS.readFile path).splitOn "\n").toArray.filterMap f7ParseFam

/-- the (level, split) groups as WINs (key `L<level>s<split>`), sorted by level then split -/
def f7Groups (fs : Array F7Fam) : Array Win := Id.run do
  let mut ks : Array (Nat × Nat) := #[]
  for f in fs do unless ks.contains (f.level, f.split) do ks := ks.push (f.level, f.split)
  ks := ks.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  return ks.map fun (lv, sp) => { key := s!"L{lv}s{sp}", keys := #[], level := lv, split := sp }

def f7Cls (fs : Array F7Fam) (ws : Array Win) (_canonical : Bool) : NFA Unit :=
  let parts := fs.filter fun f => ws.any fun w => w.level == f.level && w.split == f.split
  let parts := parts.map (·.nfa)
  if parts.size == 1 then parts[0]! else forget (union parts)

/-- every `((nat_lit a), cK, (nat_lit b))` triple of the `VallE_*` lines of F7Cover/Data.lean, in order, and the
accepting states of `Vall` -/
def f7ParseVall (txt : String) : IO (Array (Nat × Nat × Nat) × List Nat) := do
  let mut out := #[]
  let mut accs : List Nat := []
  for line in txt.splitOn "\n" do
    if line.startsWith "def VallE_" then
      let body := ((line.splitOn ":= [")[1]!)
      for t in body.splitOn "), ((nat_lit " do
        let t := String.ofList (t.toList.filter fun ch => ch.isDigit || ch == ',')
        match ((t.splitOn ",").filter (· ≠ "")) with
        | [a, c, b] => out := out.push (a.toNat!, c.toNat!, b.toNat!)
        | _ => throw (IO.userError s!"bad Vall edge {t}")
    if line.startsWith "def Vall : VA" then
      let lst := ((line.splitOn "[0], [")[1]!.splitOn "]")[0]!
      accs := (parseNats (lst.replace " " "")).toList
  return (out, accs)

def f7RecPath (par : Nat) : String := s!"records/f7_{par}.txt"
def f7DataPath : String := "FourColorGeometry/Sym/F7Cover/Data.lean"

def mkF7Ctx (par : Nat) (root : String := ".") : IO Ctx := do
  unless par == 1 do throw (IO.userError "heptagon: only the odd record is wired up so far")
  let fs ← f7LoadFams s!"{root}/{f7RecPath par}"
  let cls := f7Cls fs
  let mut W := f7Groups fs
  let mut K := kbuild cls W
  repeat
    let used := (K.lab.filterMap fun l => if l ≥ 0 then some l.toNat else none).foldl (·.insert ·) ({} : Std.HashSet Nat)
    if used.size == W.size then break
    W := (Array.range W.size).filterMap fun i => if used.contains i then some W[i]! else none
    K := kbuild cls W
  let (vall, accs) ← f7ParseVall (← IO.FS.readFile s!"{root}/{f7DataPath}")
  return { par, X := "F7O", W, K, G0 := forget G0F7, cls, g0N := "G0F7", fam := "heptagon", famW := "heptagon",
           wordsFile := "F7Cover/Data.lean", KN := "F7OK", CN := "F7OCover", AN := "F7OAll",
           vall, vacc := accs.headD 0, vaccs := accs, vname := "Vall" }

end GenFan

namespace GenFan
open Lean Elab Command GenCore

def f7LoadStep (par i : Nat) : IO Out := do
  let c ← mkF7Ctx par
  IO.ofExcept (compute (stepIn c i) (← stepC c i))

syntax (name := f7data) "f7_step_data " num num : command
@[command_elab f7data] def elabF7Data : CommandElab := fun stx => do
  let t0 ← IO.monoMsNow
  let o ← f7LoadStep stx[1].isNatLit?.get! stx[2].isNatLit?.get!
  liftCoreM (addAll o (← getCurrNamespace))
  let t1 ← IO.monoMsNow
  elabText (files o 0).treeBody
  logInfo m!"f7_step_data: {o.C.size} summaries, {o.A.size} atoms; generate+add {t1-t0} ms, tree {(← IO.monoMsNow)-t1} ms"

syntax (name := f7part) "f7_step_part " num num num : command
@[command_elab f7part] def elabF7Part : CommandElab := fun stx => do
  let o ← f7LoadStep stx[1].isNatLit?.get! stx[2].isNatLit?.get!
  elabText (partJobs (files o 0) stx[3].isNatLit?.get!)

syntax (name := f7final) "f7_step_final " num num : command
@[command_elab f7final] def elabF7Final : CommandElab := fun stx => do
  let o ← f7LoadStep stx[1].isNatLit?.get! stx[2].isNatLit?.get!
  elabText (files o 0).finalBody

syntax (name := f7mod) "f7_module " num str : command
@[command_elab f7mod] def elabF7Mod : CommandElab := fun stx => do
  let c ← mkF7Ctx stx[1].isNatLit?.get!
  let name := stx[2].isStrLit?.get!
  match (← parityFiles c "").find? (·.1 == name) with
  | some (_, t) => elabText (dropImports t)
  | none => throwError s!"no generated module {name}"

/-- write the stub modules of the heptagon build (run once before building) -/
def writeStubsF7 (root : String) (pars : List Nat := [1]) : IO Unit := do
  let sym := s!"{root}/FourColorGeometry/Sym"
  let H := HDR
  for par in pars do
    let c ← mkF7Ctx par root
    for i in [0:c.W.size] do
      let ln := s!"{c.X}{i}"
      let o ← IO.ofExcept (compute (stepIn c i) (← stepC c i))
      let np := (files o 0).np
      let ns := s!"namespace FourColor.Sym.{ln}\nopen FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse\n"
      let e := s!"end FourColor.Sym.{ln}\n"
      IO.FS.createDirAll s!"{sym}/{ln}"
      writeIfChanged s!"{sym}/{ln}/Tree.lean" ("import FourColorGeometry.Sym.SparseChunk\nimport GenF7\n" ++ H ++ ns ++ s!"f7_step_data {par} {i}\n" ++ e)
      for k in [0:np] do
        writeIfChanged s!"{sym}/{ln}/P{k}.lean" (s!"import FourColorGeometry.Sym.{ln}.Tree\n" ++ H ++ ns ++ s!"f7_step_part {par} {i} {k}\n" ++ e)
      writeIfChanged s!"{sym}/{ln}.lean" (String.join ((List.range np).map (s!"import FourColorGeometry.Sym.{ln}.P{·}\n")) ++ H ++ ns ++ s!"f7_step_final {par} {i}\n" ++ e)
    for (m, t) in ← parityFiles c "" do
      let imps := String.join (((t.splitOn "\n").filter (·.startsWith "import ")).map (· ++ "\n"))
      writeIfChanged s!"{sym}/{m}.lean" (imps ++ "import GenF7\n" ++ H ++ s!"f7_module {par} \"{m}\"\n")
    IO.println s!"parity {par}: {c.W.size} class steps"

end GenFan
