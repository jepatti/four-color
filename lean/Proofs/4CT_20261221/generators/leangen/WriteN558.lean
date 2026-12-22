import GenN558

/-!
# WriteN558: the native share-rule hub modules of the Native542 proof, in Lean

Stages (env ONLY, comma list; empty = hubs):
* `hubs` : FourColorGeometry/N7-N11 (Parts, Defs, Chk, Step, Top), the hub 9/10 proof trees (Tr*), the
           slotted-in fix/tree theorems, and FourColorGeometry/S558/Slack.lean; also writes
           `_gen/em<H>_<k>.lean` (the Em558 searches for the three hand-split leaves, run in the tree after N7/N8 Defs).
* `fix`  : needs FIXDIR with the Em558 outputs Fix<H>_<k>.lean: FourColorGeometry/Fix/* (chunked as proved).
Env: S558 (the static tree (Native542/static) after its generate.sh, incl. _gen/prehoist), OUT (the Native542 tree),
REC (Native542/inputs), FIXDIR, LOGF.
-/

open GenN558

def env (k d : String) : IO String := return (← IO.getEnv k).getD d

def writeF (out rel txt : String) : IO Unit := do
  let p : System.FilePath := out ++ "/" ++ rel
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p txt

def ioEx {α} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

/-- the three leaves no hubcap closes: (hub, fit, part) -> Em558 split searches; chunked into parts of 100 leaves
    except 2606 (one module, as proved) -/
def fixes : List (Nat × Nat × String × Bool) := [(7, 3082, "p7_5788", true), (8, 2606, "p8_5422", false), (8, 2684, "p8_5594", true)]

def main : IO Unit := do
  let S ← env "S558" "_s558"
  let OUT ← env "OUT" "out"
  let REC ← env "REC" "inputs"
  let ONLY ← env "ONLY" ""
  let stage := fun (s : String) => ONLY == "" || (ONLY.splitOn ",").contains s
  let LOGF ← env "LOGF" ""
  let log := fun (s : String) => do
    if LOGF == "" then IO.println s; (← IO.getStdout).flush
    else IO.FS.withFile LOGF .append fun h => do h.putStrLn s; h.flush
  let t0 ← IO.monoMsNow
  let rd := fun (f : String) => do
    if ← System.FilePath.pathExists f then IO.FS.readFile f else pure ""
  if stage "hubs" then
    -- kS kT per hub: how many of the static rule list entries are RSST's own (sources, targets)
    let mut kst : Std.HashMap Nat (Nat × Nat) := {}
    for l in (← IO.FS.readFile s!"{REC}/lists.txt").splitOn "\n" do
      match (l.splitOn " ").filter (· != "") with
      | [h, a, b] => kst := kst.insert h.toNat! (a.toNat!, b.toNat!)
      | _ => pure ()
    for H in [7, 8, 9, 10, 11] do
      let MOD := s!"FourColorGeometry/N{H}"
      let cls := parseCls (← IO.FS.readFile s!"{REC}/class{H}.txt")
      let ovr ← ioEx s!"override{H}" (parseOvr (← rd s!"{REC}/override{H}.txt"))
      -- static modules before the spoke-bound hoisting (hubs 7, 8: kept by Write558 in _gen/prehoist)
      let cs := if H ≤ 8 then s!"{S}/_gen/prehoist" else s!"{S}/FourColor"
      let mut files : Std.HashMap String String := {}
      let mut np := 0
      for e in ← System.FilePath.readDir s!"{S}/FourColor" do
        let f := e.fileName
        if f.startsWith s!"Present{H}Parts" then
          np := np + 1
          files := files.insert s!"Parts{((f.drop s!"Present{H}Parts".length).toString.dropEnd 5).toString}" (partsText H (← IO.FS.readFile e.path))
      let (kS, kT) := kst.getD H (0, 0)
      files := files.insert "Defs" (← ioEx s!"defs{H}" (defsText H np kS kT (← IO.FS.readFile s!"{S}/FourColor/Present{H}Defs.lean")))
      files := files.insert "Top" (← ioEx s!"top{H}" (topText H (← IO.FS.readFile s!"{S}/FourColor/Present{H}.lean")))
      for e in ← System.FilePath.readDir cs do
        let f := e.fileName
        let num := fun (p : String) => ((f.drop p.length).toString.dropEnd 5).toString
        if f.startsWith s!"Present{H}Chk" then
          files := files.insert s!"Chk{num s!"Present{H}Chk"}" (← ioEx f (chkText H (← IO.FS.readFile e.path) cls ovr))
        else if f.startsWith s!"Present{H}Step" then
          files := files.insert s!"Step{num s!"Present{H}Step"}" (← ioEx f (stepText H (← IO.FS.readFile e.path) cls ovr))
      -- proof trees for the hub 9/10 leaves whose checks are too heavy for the kernel in one piece
      let dfs ← rd s!"{REC}/dfs{H}.txt"
      unless dfs.isEmpty do
        let hc := parseHc (← IO.FS.readFile s!"{REC}/hc{H}.txt")
        for c in parseDfs dfs do
          let t := emitTree H (if H == 9 then "RecvPres" else "NativePres") c (hc.getD c.k "?")
          for (nm, x) in ← ioEx s!"tree {c.k}" (chunkTree H s!"Tr{c.k}" t) do files := files.insert nm x
      -- slot the tree / fix theorems in for their leaves (record order = import order)
      for l in (← rd s!"{REC}/slots{H}.txt").splitOn "\n" do
        match l.splitOn " " with
        | [k, imp, thm] =>
          let k := k.toNat!
          let mut okS := false; let mut okC := false
          for (nm, x) in files.toList do
            if nm.startsWith "Step" then
              if let some y := slotStep H k x imp thm then files := files.insert nm y; okS := true
          for (nm, x) in files.toList do
            if nm.startsWith "Chk" then
              if let some y := slotChk H k x then files := files.insert nm y; okC := true
          unless okS && okC do throw (IO.userError s!"slot {H} {k}: step {okS} chk {okC}")
        | _ => pure ()
      for (nm, x) in files.toList do writeF OUT s!"{MOD}/{nm}.lean" x
      log s!"  N{H}: {files.size} modules [{(← IO.monoMsNow) - t0} ms]"
    writeF OUT "FourColorGeometry/S558/Slack.lean" (← ioEx "slack" (slackText (← IO.FS.readFile s!"{S}/FourColor/Discharge.lean")))
    -- the Em558 searches (run in the tree once N7/N8 Defs are built)
    let tpl ← IO.FS.readFile s!"{REC}/Em558.tpl"
    for (H, k, pn, _) in fixes do
      writeF OUT s!"_gen/em{H}_{k}.lean" ((tpl.replace "@H@" (toString H)) ++ s!"#eval run {k} \"{pn}\" {pn}\nend FourColor.N{H}\n")
    log s!"hubs done [{(← IO.monoMsNow) - t0} ms]"
  if stage "fix" then
    let FD ← env "FIXDIR" s!"{OUT}/_gen/fix"
    for (H, k, _, chunk) in fixes do
      let base := s!"Fix{H}_{k}"
      let t ← IO.FS.readFile s!"{FD}/{base}.lean"
      let fs ← if chunk then ioEx base (chunkFix H base t) else pure #[(base, t)]
      for (nm, x) in fs do writeF OUT s!"FourColorGeometry/Fix/{nm}.lean" x
      log s!"  {base}: {fs.size} modules"
  log s!"done [{(← IO.monoMsNow) - t0} ms]"

#eval main
