import GenFan
import GenFan3
import GenG0H6
import GenKempe
import GenFiles
/-! Hexagon-tail (H6) pieces of the joined pipeline, on top of the Fan3 generators: class automata with a cap
(cleanrun.py class_nfa_cap) and the grouped class steps. -/
namespace GenFan

/-- cleanrun.class_nfa_cap: words B (y B)^j T (odd: start B0, B = 0; even: start Y, B = 1), y counts capped at `cap`, tail length 8 -/
def classNfaH6 (par cap : Nat) (keys : Array Key) (canonical : Bool := true) : NFA CS := Id.run do
  let TL := 8
  let B := if par == 0 then 1 else 0
  let keyS : Std.HashSet Key := keys.foldl (·.insert ·) {}
  let mut pref : Std.HashSet (List Nat) := {}
  let mut sigs : Std.HashSet (List Nat) := {}
  for (sg, t) in keys do
    sigs := sigs.insert sg
    for i in [0:TL+1] do pref := pref.insert (t.take i)
  let pref' := pref; let sigs' := sigs
  let inc := fun (cnt : List Nat) (x : Nat) => (cnt.zipIdx).map fun (v, i) => min (v + (if i == x then 1 else 0)) cap
  let step := fun (s : CS) (c : Nat) => Id.run do
    let (x, mp) := match s.mp.idxOf? c with
      | some x => (x, s.mp)
      | none => (s.mp.length, s.mp ++ [c])
    if s.mp.idxOf? c == none && canonical && c != x then return #[]
    let res : Array CS := match s.ph with
      | 1 => if x == B then #[] else #[⟨2, mp, inc s.cnt x, s.tpi, []⟩]
      | 0 => if x == B then #[⟨1, mp, s.cnt, s.tpi, []⟩] else #[]
      | 2 => if x == B then #[⟨3, mp, s.cnt, s.tpi, []⟩] else #[]
      | 3 => Id.run do
          let mut out := #[]
          if x != B then
            out := out.push ⟨2, mp, inc s.cnt x, s.tpi, []⟩
            if s.tpi ≥ 2 && sigs'.contains s.cnt && pref'.contains [x] then out := out.push ⟨4, mp, s.cnt, 0, [x]⟩
          return out
      | 4 =>
          let t2 := s.tpt ++ [x]
          if !pref'.contains t2 then #[]
          else if t2.length == TL then (if keyS.contains (s.cnt, t2) then #[⟨5, [], [], 0, []⟩] else #[])
          else #[⟨4, mp, s.cnt, 0, t2⟩]
      | _ => #[]
    return res.map fun r => if r.ph == 2 && s.ph ≤ 3 then { r with tpi := min (s.tpi + 1) 2 } else r
  return NFA.build #[⟨if par == 0 then 1 else 0, [], [0, 0, 0, 0], 0, []⟩] step (·.ph == 5)

structure H6Win where
  cap : Nat
  keys : Array Key
  level : Nat
  split : Nat
deriving Inhabited

/-- the class words of several WINs (mixed caps): disjoint union of one class automaton per cap -/
def clsH6 (par : Nat) (ws : Array H6Win) (canonical : Bool) : NFA Unit := Id.run do
  let mut parts : Array (NFA Unit) := #[]
  for cap in [1, 2, 3] do
    let ks := (ws.filter (·.cap == cap)).flatMap (·.keys)
    if !ks.isEmpty then parts := parts.push (forget (classNfaH6 par cap ks canonical))
  return if parts.size == 1 then parts[0]! else forget (union parts)

/-- guard: refuse a class step whose class automaton accepts no word (it would "win" vacuously) -/
def h6StepNonEmpty (par : Nat) (W : Array H6Win) (i : Nat) : Bool :=
  !(minimise (clsH6 par #[W[i]!] true)).accSet.isEmpty

def h6StepIn (par : Nat) (W : Array H6Win) (i : Nat) : String :=
  let w := W[i]!
  let Vf := minimise (clsH6 par #[w] true)
  let fj := W.filter (·.level < w.level)
  let U := if fj.isEmpty then union #[forget G0H6] else
    let M := minimise (clsH6 par fj true)
    union (#[forget G0H6] ++ PM.map fun pm => forget (ren M pm))
  s!"{SKIP w.split}\n" ++ ser (traceNfa Vf) ++ ser (traceNfa U)

/-! ### The hexagon-tail joined proof as a `Ctx` of the shared pipeline (GenFan) -/

def h6RecPath (par : Nat) : String := s!"records/h6_{par}.txt"
def h6WordsPath : String := "FourColorGeometry/H6/H6Words.lean"

/-- the class words of WINs (mixed caps), as `GenFan.Ctx.cls` -/
def h6Cls (par : Nat) (ws : Array Win) (canonical : Bool) : NFA Unit :=
  clsH6 par (ws.map fun w => ⟨w.cap, w.keys, w.level, w.split⟩) canonical

/-- the record: lines `level split cap key`; classes are grouped into one step per (level, split, cap) -/
def h6LoadWins (path : String) : IO (Array Win) := do
  let mut g : Std.HashMap (Nat × Nat × Nat) (Array String) := {}
  for l in (← IO.FS.readFile path).splitOn "\n" do
    match l.splitOn " " with
    | [a, b, c, k] =>
      let key := (a.toNat!, b.toNat!, c.toNat!)
      g := g.insert key ((g.getD key #[]).push k)
    | _ => pure ()
  let gs := g.toArray.qsort (fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && (a.1.2.1 < b.1.2.1 ||
    (a.1.2.1 == b.1.2.1 && a.1.2.2 < b.1.2.2))))
  return gs.map fun ((lv, sp, cap), ks) => ⟨s!"L{lv}s{sp}c{cap}", (ks.qsort (· < ·)).map k2n, lv, sp, cap⟩

/-- the edge list `def <name> : Edges := [(a, cK, b), ...]` of H6Words.lean (the cover file restates it, and
H6All.lean checks the two are equal by `rfl`) -/
def h6ParseEdges (txt name : String) : IO (Array (Nat × Nat × Nat)) := do
  let pre := s!"def {name} : Edges := ["
  let some line := (txt.splitOn "\n").find? (·.startsWith pre) | throw (IO.userError s!"{name} not found in H6Words")
  let body := ((line.drop pre.length).takeWhile (· != ']')).toString
  let mut out := #[]
  for t in body.splitOn "), (" do
    let t := String.ofList (t.toList.filter fun ch => ch.isDigit || ch == ',')
    match t.splitOn "," with
    | [a, c, b] => out := out.push (a.toNat!, c.toNat!, b.toNat!)
    | _ => throw (IO.userError s!"bad edge {t}")
  return out

def mkH6Ctx (par : Nat) (root : String := ".") : IO Ctx := do
  let mut W ← h6LoadWins s!"{root}/{h6RecPath par}"
  -- drop steps whose words all lie in lower-level steps (no K state is labelled with them), as kbuild.py did
  let mut K := kbuild (h6Cls par) W
  repeat
    let used := (K.lab.filterMap fun l => if l ≥ 0 then some l.toNat else none).foldl (·.insert ·) ({} : Std.HashSet Nat)
    if used.size == W.size then break
    W := (Array.range W.size).filterMap fun i => if used.contains i then some W[i]! else none
    K := kbuild (h6Cls par) W
  let E := if par == 0 then "E" else "O"
  let vname := s!"V{E}"
  let words ← IO.FS.readFile s!"{root}/{h6WordsPath}"
  let vall ← h6ParseEdges words s!"{vname}E"
  return { par, X := "H" ++ E, W, K, G0 := forget G0H6, cls := h6Cls par, g0N := "G0H6", fam := "hexagon tail",
           famW := "hexagon-tail", wordsFile := "H6Words.lean", KN := s!"H6{E}K", CN := s!"H6{E}Cover", AN := s!"H6{E}All",
           vall, vacc := 38, vname }

end GenFan

/-! ### Commands and stubs of the hexagon-tail build (same shape as GenFan3's) -/
namespace GenFan
open Lean Elab Command GenCore

def h6LoadStep (par i : Nat) : IO Out := do
  let c ← mkH6Ctx par
  IO.ofExcept (compute (stepIn c i) (← stepC c i))

syntax (name := h6data) "h6_step_data " num num : command
@[command_elab h6data] def elabH6Data : CommandElab := fun stx => do
  let t0 ← IO.monoMsNow
  let o ← h6LoadStep stx[1].isNatLit?.get! stx[2].isNatLit?.get!
  liftCoreM (addAll o (← getCurrNamespace))
  let t1 ← IO.monoMsNow
  elabText (files o 0).treeBody
  logInfo m!"h6_step_data: {o.C.size} summaries, {o.A.size} atoms; generate+add {t1-t0} ms, tree {(← IO.monoMsNow)-t1} ms"

syntax (name := h6part) "h6_step_part " num num num : command
@[command_elab h6part] def elabH6Part : CommandElab := fun stx => do
  let o ← h6LoadStep stx[1].isNatLit?.get! stx[2].isNatLit?.get!
  elabText (partJobs (files o 0) stx[3].isNatLit?.get!)

syntax (name := h6final) "h6_step_final " num num : command
@[command_elab h6final] def elabH6Final : CommandElab := fun stx => do
  let o ← h6LoadStep stx[1].isNatLit?.get! stx[2].isNatLit?.get!
  elabText (files o 0).finalBody

syntax (name := h6mod) "h6_module " num str : command
@[command_elab h6mod] def elabH6Mod : CommandElab := fun stx => do
  let c ← mkH6Ctx stx[1].isNatLit?.get!
  let name := stx[2].isStrLit?.get!
  match (← parityFiles c "").find? (·.1 == name) with
  | some (_, t) => elabText (dropImports t)
  | none => throwError s!"no generated module {name}"

/-- write the stub modules of the hexagon-tail build (run once before building) -/
def writeStubsH6 (root : String) : IO Unit := do
  let sym := s!"{root}/FourColorGeometry/Sym"
  let H := HDR
  for par in [0, 1] do
    let c ← mkH6Ctx par root
    for i in [0:c.W.size] do
      let ln := s!"{c.X}{i}"
      let o ← IO.ofExcept (compute (stepIn c i) (← stepC c i))
      let np := (files o 0).np
      let ns := s!"namespace FourColor.Sym.{ln}\nopen FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse\n"
      let e := s!"end FourColor.Sym.{ln}\n"
      IO.FS.createDirAll s!"{sym}/{ln}"
      writeIfChanged s!"{sym}/{ln}/Tree.lean" ("import FourColorGeometry.Sym.SparseChunk\nimport GenH6\n" ++ H ++ ns ++ s!"h6_step_data {par} {i}\n" ++ e)
      for k in [0:np] do
        writeIfChanged s!"{sym}/{ln}/P{k}.lean" (s!"import FourColorGeometry.Sym.{ln}.Tree\n" ++ H ++ ns ++ s!"h6_step_part {par} {i} {k}\n" ++ e)
      writeIfChanged s!"{sym}/{ln}.lean" (String.join ((List.range np).map (s!"import FourColorGeometry.Sym.{ln}.P{·}\n")) ++ H ++ ns ++ s!"h6_step_final {par} {i}\n" ++ e)
    for (m, t) in ← parityFiles c "" do
      let imps := String.join (((t.splitOn "\n").filter (·.startsWith "import ")).map (· ++ "\n"))
      writeIfChanged s!"{sym}/{m}.lean" (imps ++ "import GenH6\n" ++ H ++ s!"h6_module {par} \"{m}\"\n")
    IO.println s!"parity {par}: {c.W.size} class steps"

end GenFan
