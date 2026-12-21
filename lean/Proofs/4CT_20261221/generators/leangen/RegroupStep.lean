import Lean
open Lean

/-! Regrouping of the hub step modules by dependency (static share-rule builds).

`GenPresent` writes the step theorems of hub `H` (`s{H}_step{k}`) in search order and cuts them
into `Present{H}Step{j}` modules, each importing the one before: one long import chain, so these
modules build one at a time. The theorems themselves depend on each other only a few dozen levels
deep. This stage re-cuts them: theorem `t` gets depth `1 + max depth of the step theorems it uses`,
depths are grouped into layers of `W`, the step theorems of one layer that use each other are kept
together (connected components), and the components of each layer are packed in order into modules
of at most `CAP` theorems (a component larger than `CAP` stays whole). Each new module imports only
the step modules and the check modules (`Present{H}Chk*`) its theorems name, so the modules of one
layer build in parallel. Theorems keep their text and their order inside a module; `Present{H}`
imports the module that holds the last step theorem. Deterministic: same input, same files.

Usage: `lean --run RegroupStep.lean DIR H W CAP` (DIR = the tree's `FourColor` directory; rewrites
the step modules and `Present{H}.lean` in place, removes step modules past the new count). -/

namespace RegroupStep

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- The identifiers of a text (ASCII words `[A-Za-z_][A-Za-z0-9_']*`). -/
def idents (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : String := ""
  let mut inId := false
  for c in s.toList do
    if inId then
      if isIdChar c then cur := cur.push c
      else out := out.push cur; cur := ""; inId := false
    if !inId && isIdStart c then
      inId := true; cur := String.singleton c
  if inId then out := out.push cur
  return out

def find (par : Array Nat) (x : Nat) : Nat := Id.run do
  let mut y := x
  for _ in [0:par.size] do
    if par[y]! == y then break
    y := par[y]!
  return y

def fileExists (p : String) : IO Bool := System.FilePath.pathExists p

def main (args : List String) : IO Unit := do
  let dir := args[0]!
  let H := args[1]!.toNat!
  let W := args[2]!.toNat!
  let CAP := args[3]!.toNat!
  let stepPre := s!"{dir}/Present{H}Step"
  -- count the step modules
  let mut N := 0
  while ← fileExists s!"{stepPre}{N+1}.lean" do N := N + 1
  -- the theorem blocks, in order, and the shared header (text between the imports and `namespace`)
  let sep := "\nset_option maxRecDepth 100000 in\n"
  let mut hdr : Option String := none
  let mut blocks : Array (String × String) := #[]
  for i in [1:N+1] do
    let t ← IO.FS.readFile s!"{stepPre}{i}.lean"
    let parts := t.splitOn "\nnamespace FourColor\n"
    let a := parts[0]!
    let b := "\nnamespace FourColor\n".intercalate parts.tail
    if hdr.isNone then
      hdr := some ("\n".intercalate ((a.splitOn "\n").filter (fun l => !l.startsWith "import ")))
    let body := ((b.splitOn "\nend FourColor").dropLast |> "\nend FourColor".intercalate)
    let ps := body.splitOn sep
    for (p, j) in ps.zipIdx do
      let p := if j == 0 then p else "set_option maxRecDepth 100000 in\n" ++ p
      let ws := (p.splitOn "\ntheorem ")
      if ws.length < 2 then
        if p.trim != "" then throw (IO.userError s!"unexpected text in step module {i}")
      else
        let nm := ((ws[1]!.splitOn " ")[0]!).trim
        blocks := blocks.push (nm, p.trim)
  -- names of the check modules' theorems
  let mut defmod : Std.HashMap String String := {}
  let mut c := 1
  while ← fileExists s!"{dir}/Present{H}Chk{c}.lean" do
    let t ← IO.FS.readFile s!"{dir}/Present{H}Chk{c}.lean"
    for l in t.splitOn "\n" do
      if l.startsWith "theorem " then
        defmod := defmod.insert (((l.drop 8).toString.splitOn " ")[0]!) s!"FourColor.Present{H}Chk{c}"
    c := c + 1
  let n := blocks.size
  let mut idx : Std.HashMap String Nat := {}
  for (b, i) in blocks.zipIdx do idx := idx.insert b.1 i
  let mut refs : Array (Array Nat) := #[]
  let mut ext : Array (Array String) := #[]
  for (b, i) in blocks.zipIdx do
    let ws := idents b.2
    let mut r : Array Nat := #[]
    let mut e : Array String := #[]
    for w in ws do
      match idx.get? w with
      | some j => if j != i && !r.contains j then r := r.push j
      | none => match defmod.get? w with
        | some m => if !e.contains m then e := e.push m
        | none => pure ()
    refs := refs.push r; ext := ext.push e
  -- depths (blocks are in dependency order) and layers
  let mut dep : Array Nat := Array.replicate n 0
  for i in [0:n] do
    let mut d := 0
    for j in refs[i]! do
      if j > i then throw (IO.userError s!"step theorem {blocks[i]!.1} uses a later one")
      d := max d dep[j]!
    dep := dep.set! i (d + 1)
  let lay := dep.map (fun d => (d - 1) / W)
  -- components inside each layer
  let mut par : Array Nat := Array.range n
  for i in [0:n] do
    for j in refs[i]! do
      if lay[j]! == lay[i]! then
        let a := find par i; let b := find par j
        if a != b then par := par.set! (max a b) (min a b)
  let root := (Array.range n).map (find par ·)
  -- members of each component in order; components ordered by layer then first member
  let mut members : Std.HashMap Nat (Array Nat) := {}
  for i in [0:n] do members := members.insert root[i]! ((members.getD root[i]! #[]).push i)
  let maxL := lay.foldl max 0
  let mut mods : Array (Array Nat) := #[]
  for L in [0:maxL+1] do
    let mut cur : Array Nat := #[]
    for i in [0:n] do
      if lay[i]! == L && root[i]! == i then
        let comp := members.getD i #[]
        if cur.size > 0 && cur.size + comp.size > CAP then mods := mods.push cur; cur := #[]
        cur := cur ++ comp
    if cur.size > 0 then mods := mods.push cur
  let mut modOf : Array Nat := Array.replicate n 0
  for (m, k) in mods.zipIdx do
    for i in m do modOf := modOf.set! i k
  let h := hdr.getD ""
  let mut depth : Array Nat := #[]
  for (m, k) in mods.zipIdx do
    let m := m.qsort (· < ·)
    let mut imps : Array String := #[]
    let mut d := 0
    for i in m do
      for j in refs[i]! do
        let k' := modOf[j]!
        if k' != k then
          if k' > k then throw (IO.userError "module order")
          let nm := s!"FourColor.Present{H}Step{k'+1}"
          if !imps.contains nm then imps := imps.push nm
          d := max d depth[k']!
      for e in ext[i]! do
        if !imps.contains e then imps := imps.push e
    depth := depth.push (d + 1)
    let sorted := imps.qsort (fun a b => a.length < b.length || (a.length == b.length && a < b))
    let base := #[s!"FourColor.Present{H}Defs", "FourColor.HubFact", "FourColor.KeptTree"]
    let txt := String.join ((base ++ sorted).toList.map (fun x => s!"import {x}\n")) ++ h ++
      "\nnamespace FourColor\n\n" ++ "\n\n".intercalate (m.toList.map (fun i => blocks[i]!.2)) ++
      "\n\nend FourColor\n"
    IO.FS.writeFile s!"{stepPre}{k+1}.lean" txt
  -- remove step modules past the new count; point `Present{H}` at the last step theorem's module
  for i in [mods.size+1:N+1] do IO.FS.removeFile s!"{stepPre}{i}.lean"
  let rootMod := modOf[n-1]! + 1
  let pf := s!"{dir}/Present{H}.lean"
  let pt ← IO.FS.readFile pf
  let pt := "\n".intercalate ((pt.splitOn "\n").map fun l =>
    if l.startsWith s!"import FourColor.Present{H}Step" then s!"import FourColor.Present{H}Step{rootMod}" else l)
  IO.FS.writeFile pf pt
  IO.println s!"H{H}: {n} step theorems, {N} -> {mods.size} modules, critical path {depth.foldl max 0} modules, root {rootMod}"

end RegroupStep

def main (args : List String) : IO Unit := RegroupStep.main args
