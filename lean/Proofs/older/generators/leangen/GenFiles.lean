import GenCore
/-! Full in-Lean port of `gen_sparse_in.py`: the text of every module it writes (I*, A*, Tree, P*, and the step
module), plus commands that put a class step into the environment without any generated file:

* `gen_step_data "X.in" "X.c"`   bulk summaries/atoms by `addDecl`, then the Tree definitions (elaborated from text)
* `gen_step_part "X.in" "X.c" k` the k-th share of the kernel checks (`decide +kernel` theorems)
* `gen_step_final "X.in" "X.c"`  the joins and `check`/`step` theorems
* `gen_step_emit "X.in" "X.c" "Name" "outdir"` writes the Python's files, for a byte diff only.

The calling file opens the namespace and the `open`s of the Python header. -/
namespace GenCore
open Lean Elab Command

def CHB : Nat := 700000
def chunkItems (items : Array String) (cap : Nat := 400) : Array (Array String) := Id.run do
  let mut mods : Array (Array String) := #[]; let mut cur : Array String := #[]; let mut b := 0
  for it in items do
    if cur.size > 0 && (b + it.length > CHB || cur.size ≥ cap) then mods := mods.push cur; cur := #[]; b := 0
    cur := cur.push it; b := b + it.length
  if cur.size > 0 || mods.size == 0 then mods := mods.push cur
  return mods

def itemsC (o : Out) : Array String := Id.run do
  let mut out := #[]
  for n in [0:o.C.size] do
    let (p, q, R) := o.C[n]!
    let hv := ", ".intercalate (o.hV[n]!.toList.map fun (r, h) => s!"unpkH {L o.B} {L r} {hx h}")
    let hb := ", ".intercalate (o.hB[n]!.toList.map fun (a, x, y, b, i) =>
      s!"({L a}, {colN x}, {colN y}, {L b}, {L i})")
    out := out.push s!"noncomputable def s{n} : CItem := ⟨{L p}, {L q}, {stTxt o.B R}, {LL o.hC[n]!}, [{hv}], [{hb}]⟩\n"
  return out

/-- atom group items, and per start state the `++` name and the source size -/
def itemsG (o : Out) : Array String × Array (Nat × String × Nat) := Id.run do
  let mut gi := #[]; let mut gn := #[]
  for (p, ids) in o.groups do
    let al := ids.map fun n => let (_, r, R) := o.A[n]!; s!"⟨{L r}, {stTxt o.B R}, {L o.hA[n]!}⟩"
    let nch := max 1 ((al.size + 39) / 40)
    let mut nm := #[]; let mut sz := 0
    for i in [0:nch] do
      let body := ", ".intercalate (al.extract (40*i) (40*i+40)).toList
      let it := s!"noncomputable def g{p}_{i} : List AItem := [{body}]\n"
      gi := gi.push it; nm := nm.push s!"g{p}_{i}"; sz := sz + it.length
    gn := gn.push (p, " ++ ".intercalate nm.toList, sz)
  return (gi, gn)

/-- list tree: leaves of bounded weight, inner nodes `l ++ r` named in post-order -/
structure LTree where
  defs : Array String
  leaves : Array String
  inner : Array (String × String × String)
  top : String

partial def ltreeGo (pre ty : String) (ns : Array String) (st : Array String × Array (String × String × String) × Nat) :
    String × (Array String × Array (String × String × String) × Nat) :=
  if ns.size == 1 then (ns[0]!, st) else
    let m := ns.size / 2
    let (a, st) := ltreeGo pre ty (ns.extract 0 m) st
    let (b, st) := ltreeGo pre ty (ns.extract m ns.size) st
    let (ds, inn, k) := st
    let nm := s!"{pre}N{k}"
    (nm, (ds.push s!"def {nm} : {ty} := {a} ++ {b}", inn.push (nm, a, b), k + 1))

def ltree (pre : String) (ents : Array String) (wt : Array Nat) (ty : String) (cap : Nat) : LTree := Id.run do
  let mut leaves : Array (Array String) := #[]; let mut cur : Array String := #[]; let mut b := 0
  for (e, w) in ents.zip wt do
    if cur.size > 0 && b + w > cap then leaves := leaves.push cur; cur := #[]; b := 0
    cur := cur.push e; b := b + w
  leaves := leaves.push cur
  let mut ds := #[]; let mut ln := #[]
  for i in [0:leaves.size] do
    ds := ds.push s!"def {pre}L{i} : {ty} := [{", ".intercalate leaves[i]!.toList}]"; ln := ln.push s!"{pre}L{i}"
  let (top, (ds2, inn, _)) := ltreeGo pre ty ln (ds, #[], 0)
  return ⟨ds2, ln, inn, top⟩

/-- the CT tree over closed summaries -/
partial def ctExpr (ix : Array Nat) : String :=
  if ix.size == 1 then s!"(.leaf s{ix[0]!})" else
    let ev := (ix.zipIdx.filter (·.2 % 2 == 0)).map (·.1); let od := (ix.zipIdx.filter (·.2 % 2 == 1)).map (·.1)
    s!"(.node {ctExpr ev} {ctExpr od})"
structure CTB where
  defs : Array String := #[]
  small : Array String := #[]
  big : Array (String × String × String) := #[]
partial def ctBuild (idx : Array Nat) (d r : Nat) (st : CTB) : String × CTB :=
  let nm := s!"t{d}_{r}"
  if idx.size ≤ 8 then
    let e := ctExpr idx
    (nm, { st with defs := st.defs.push s!"def {nm} : CT := {((e.drop 1).dropEnd 1).toString}", small := st.small.push nm })
  else
    let ev := (idx.zipIdx.filter (·.2 % 2 == 0)).map (·.1); let od := (idx.zipIdx.filter (·.2 % 2 == 1)).map (·.1)
    let (l, st) := ctBuild ev (d + 1) r st
    let (rr, st) := ctBuild od (d + 1) (r + 2 ^ d) st
    (nm, { st with defs := st.defs.push s!"def {nm} : CT := .node {l} {rr}", big := st.big.push (nm, l, rr) })

def pyList (xs : Array Nat) : String := "[" ++ ", ".intercalate (xs.toList.map toString) ++ "]"
def sortNat (xs : Array Nat) : Array Nat := xs.qsort (· < ·)

/-- everything gen_sparse_in.py writes, as text -/
structure Files where
  ic : Array String          -- closed-summary items
  gi : Array String          -- atom-group items
  imods : Array (Array String)
  amods : Array (Array String)
  treeBody : String          -- Tree.lean body (after the header, before the footer)
  jobs : Array String
  np : Nat
  finalBody : String

def files (o : Out) (np0 : Nat) : Files := Id.run do
  let ic := itemsC o
  let (gi, gn) := itemsG o
  let imods := chunkItems ic; let amods := chunkItems gi
  let ctb := (ctBuild (Array.range o.C.size) 0 0 {})
  let top := ctb.1; let cb := ctb.2
  let wedges := o.We.map fun (p, c, q) => s!"({p}, {colN c}, {q})"
  let Wt := ltree "W" wedges (wedges.map fun _ => 1) "Edges" 64
  let St := ltree "S" (gn.map fun (p, nm, _) => s!"({p}, {nm})") (gn.map (·.2.2)) "AStore" (CHB / 2)
  let NL := "\n"
  let body := s!"{NL.intercalate Wt.defs.toList}
def W : Edges := {Wt.top}
def D1 : ST := {stTxt o.B o.Dl[0]!}
def D2 : ST := {stTxt o.B o.Dl[1]!}
def D3 : ST := {stTxt o.B o.Dl[2]!}
def G : Color → ST
  | c1 => D1
  | c2 => D2
  | c3 => D3
  | c0 => .nil
def Ws : List ℕ := {pyList (sortNat o.W.start)}
def Gs : List ℕ := {pyList (sortNat o.G.start)}
{NL.intercalate St.defs.toList}
def atm : AStore := {St.top}
{NL.intercalate cb.defs.toList}
def T : CT := {top}
noncomputable abbrev ck : CItem → Bool := ckItem W G T atm Ws {o.W.fin} Gs {o.G.fin}
def fA : ℕ × Color × ℕ → Bool := fun e => !isC1 e.2.1 || Sparse.domA atm e.1 e.2.2 (G c1).look
def fE : ℕ × Color × ℕ → Bool := Sparse.ckE W G atm
def fD : ℕ × List AItem → Bool := fun g => g.2.all fun a =>
    Nat.beq (T.get a.h).p g.1 && (Nat.beq (T.get a.h).q a.r && sub (T.get a.h).rel a.rel)
"
  let body := body.replace "\ndef " "\nnoncomputable def "   -- the first def stays plain, as in the Python
  let mut jobs := cb.small.map fun nm => s!"theorem k_{nm} : {nm}.all ck = true := by decide +kernel\n"
  jobs := jobs ++ Wt.leaves.map fun nm =>
    s!"theorem kA_{nm} : {nm}.all fA = true := by decide +kernel\ntheorem kE_{nm} : {nm}.all fE = true := by decide +kernel\n"
  jobs := jobs ++ St.leaves.map fun nm => s!"theorem kD_{nm} : {nm}.all fD = true := by decide +kernel\n"
  let np := if np0 == 0 then max 2 ((jobs.size + 129) / 130) else np0
  let fin := String.join (cb.big.toList.map fun (nm, l, rr) => s!"theorem k_{nm} : {nm}.all ck = true := CT.all_node k_{l} k_{rr}\n") ++
    String.join (Wt.inner.toList.map fun (nm, a, b) =>
      s!"theorem kA_{nm} : {nm}.all fA = true := all_app kA_{a} kA_{b}\ntheorem kE_{nm} : {nm}.all fE = true := all_app kE_{a} kE_{b}\n") ++
    String.join (St.inner.toList.map fun (nm, a, b) => s!"theorem kD_{nm} : {nm}.all fD = true := all_app kD_{a} kD_{b}\n") ++
    s!"theorem check : Sparse.Check W G Ws {o.W.fin} Gs {o.G.fin} T atm where
  h0 := by decide +kernel
  h1 := kA_{Wt.top}
  h2 := kE_{Wt.top}
  h3 := k_{top}
  h4 := kD_{St.top}
/-- One Kempe step for the whole family, every length. -/
theorem step \{et : List Color} \{p : ℕ} (hp : p ∈ Ws) (hr : Run W p et {o.W.fin}) \{w : Chromogram} (hm : matchg [] et w) :
    ∃ et', matchg [] et' w ∧ ∃ i ∈ Gs, RunG (Sparse.toGA G) i et' {o.G.fin} := Sparse.cert_sound check hp hr hm
"
  return ⟨ic, gi, imods, amods, body, jobs, np, fin⟩

def partJobs (f : Files) (k : Nat) : String :=
  String.join ((f.jobs.zipIdx.filter (·.2 % f.np == k)).toList.map (·.1))

def hdr (name ln imp : String) : String :=
  s!"{imp}\n/-! Generated by gen_sparse_in.py: {name} (skip letter " ++ "{S}" ++ s!"). -/\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option Elab.async false\nset_option linter.all false\nnamespace FourColor.Sym.{ln}\nopen FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse\n"

def load (inP cP : String) : IO Out := do
  match compute (← IO.FS.readFile inP) (← IO.FS.readFile cP) with
  | .ok o => pure o | .error e => throw (IO.userError e)

/-- write the Python's files (byte diff only) -/
def emit (inP cP ln dir : String) (np0 : Nat) : IO Unit := do
  let o ← load inP cP; let f := files o np0
  let mod := s!"FourColorGeometry.Sym.{ln}"
  let h := fun imp => (hdr "x" ln imp).replace "{S}" (toString o.s)
  let ftr := s!"end FourColor.Sym.{ln}\n"
  IO.FS.createDirAll s!"{dir}/{ln}"
  for c in [0:f.imods.size] do
    IO.FS.writeFile s!"{dir}/{ln}/I{c}.lean" (h "import FourColorGeometry.Sym.SparseChunk" ++ String.join f.imods[c]!.toList ++ ftr)
  for c in [0:f.amods.size] do
    IO.FS.writeFile s!"{dir}/{ln}/A{c}.lean" (h "import FourColorGeometry.Sym.SparseChunk" ++ String.join f.amods[c]!.toList ++ ftr)
  let imps := "\n".intercalate ((List.range f.imods.size).map (s!"import {mod}.I{·}")) ++ "\n" ++
    "\n".intercalate ((List.range f.amods.size).map (s!"import {mod}.A{·}"))
  IO.FS.writeFile s!"{dir}/{ln}/Tree.lean" (h imps ++ f.treeBody ++ ftr)
  for k in [0:f.np] do
    IO.FS.writeFile s!"{dir}/{ln}/P{k}.lean" (h s!"import {mod}.Tree" ++ partJobs f k ++ ftr)
  IO.FS.writeFile s!"{dir}/{ln}.lean"
    (h ("\n".intercalate ((List.range f.np).map (s!"import {mod}.P{·}"))) ++ f.finalBody ++ ftr)

/-- elaborate a block of commands given as text, in the current scope -/
def elabText (txt : String) : CommandElabM Unit := do
  let inputCtx := Parser.mkInputContext txt "<generated>"
  let mut pst : Parser.ModuleParserState := {}
  repeat
    let env ← getEnv
    let (stx, pst', msgs) := Parser.parseCommand inputCtx { env, options := ← getOptions } pst {}
    pst := pst'
    for m in msgs.toList do logMessage m
    if msgs.hasErrors then throwError "parse error in generated text"
    if Parser.isTerminalCommand stx then break
    elabCommand stx

syntax (name := genStepEmit) "gen_step_emit " str str str str num : command
@[command_elab genStepEmit] def elabEmit : CommandElab := fun stx => do
  emit stx[1].isStrLit?.get! stx[2].isStrLit?.get! stx[3].isStrLit?.get! stx[4].isStrLit?.get! stx[5].isNatLit?.get!

syntax (name := genStepData) "gen_step_data " str str : command
@[command_elab genStepData] def elabData : CommandElab := fun stx => do
  let t0 ← IO.monoMsNow
  let o ← load stx[1].isStrLit?.get! stx[2].isStrLit?.get!
  let ns ← getCurrNamespace
  liftCoreM (addAll o ns)
  let t1 ← IO.monoMsNow
  elabText (files o 0).treeBody
  let t2 ← IO.monoMsNow
  logInfo m!"gen_step_data: {o.C.size} summaries, {o.A.size} atoms; generate+add {t1-t0} ms, tree {t2-t1} ms"

syntax (name := genStepPart) "gen_step_part " str str num num : command
@[command_elab genStepPart] def elabPart : CommandElab := fun stx => do
  let o ← load stx[1].isStrLit?.get! stx[2].isStrLit?.get!
  let f := files o stx[4].isNatLit?.get!
  elabText (partJobs f stx[3].isNatLit?.get!)

syntax (name := genStepFinal) "gen_step_final " str str : command
@[command_elab genStepFinal] def elabFinal : CommandElab := fun stx => do
  let o ← load stx[1].isStrLit?.get! stx[2].isStrLit?.get!
  elabText (files o 0).finalBody


/-- `literal_def name : Ty := term`: evaluates `term` (compiled or interpreted), prints it with `repr`, and
defines `name : Ty` as that LITERAL. Replaces "Lean printed this literal, then we pasted it" steps
(KeptTree, Reducible rows/near). The literal is still checked wherever the file proves it equal to `term`. -/
syntax (name := literalDef) "literal_def " ident " : " term " := " term : command
@[command_elab literalDef] unsafe def elabLiteralDef : CommandElab := fun stx => do
  let name : TSyntax `ident := ⟨stx[1]⟩
  let ty : TSyntax `term := ⟨stx[3]⟩
  let t : TSyntax `term := ⟨stx[5]⟩
  let t0 ← IO.monoMsNow
  let str ← liftTermElabM do
    let e ← `(toString (repr ($t : $ty)))
    Term.evalTerm String (mkConst ``String) e
  let env ← getEnv
  let lit ← match Parser.runParserCategory env `term str "<literal>" with
    | .ok s => pure s
    | .error e => throwError "literal_def: cannot parse the printed literal: {e}"
  elabCommand (← `(def $name : $ty := $(⟨lit⟩)))
  logInfo m!"literal_def: {str.length} chars in {(← IO.monoMsNow) - t0} ms"

end GenCore
