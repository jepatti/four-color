import GenPresent
import Gen558
import GenHyb

/-!
# Write558: the generated hub modules of the static FCT558 proof, in Lean

Stages (env ONLY, comma list; empty = all three in order, which needs RULES and BODIES to exist):
* `emit`  : RSST/base presentations + bundle fixes -> Present6..11 (emit_lean.py --chk 18, quiz KeptTree),
            hub 7-11 Chk modules patched and de-duplicated, hub 5 from the port (KeptTree import),
            and `_gen/probe<n>.lean` (the rule-table probes, run in the tree after the Defs build).
* `defs`  : needs RULES (output of PrintRules.lean in the tree): Present5-11 Defs filled and split into Parts,
            then the hub 7/8 spoke bounds hoisted (records hoist7/8.txt).
* `efg`   : the Lean632 certificates of the fan configurations E6-E10, F7-F17, G6-G14 (from the hand
            Config<X>.lean files in SRC; G12, G14, F15 one pair check per theorem, to keep kernel memory down).
* `rules` : needs BODIES dir (body<n>.txt = output of probe<n>.lean): FastHub/Rules7S*,7T,8-11.
Env: PORT, INPUTS (present6..11, fix6..11.txt, hoist7.txt, hoist8.txt), OUT, RULES, BODIES, LOGF.
-/

open Gen558 GenBulk GenHyb

def env (k d : String) : IO String := return (← IO.getEnv k).getD d

def writeF (out rel txt : String) : IO Unit := do
  let p : System.FilePath := out ++ "/" ++ rel
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p txt

def ioEx {α} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def probeText (n : Nat) : String :=
  s!"import FourColor.Present{n}Defs
import FourColor.FastHub
open FourColor FourColor.FastHub
def rl (nm fld : String) (l : List Part) : String := Id.run do
  let mut out := s!\"def \{nm} : List Rule := [\"
  let mut k := 0
  for r in l do
    if k > 0 then out := out ++ \",\\n  \"
    out := out ++ s!\"(rf{n}.\{fld}.getD \{k} .nil, \{codeC {n} r}, \{codeM {n} r})\"
    k := k + 1
  return out ++ \"]\"
#eval IO.println (rl \"ftgt{n}\" \"target\" rf{n}.target)
#eval IO.println (rl \"fsrc{n}\" \"source\" rf{n}.source)
#eval IO.println s!\"def fK{n} : Kc := ⟨\{lowW {n}}, \{kindW {n}}, \{restW {n}}⟩\"
"

def main : IO Unit := do
  let PORT ← env "PORT" "../upstream/lean-port"
  let INP ← env "INPUTS" "inputs"
  let OUT ← env "OUT" "out"
  let ONLY ← env "ONLY" ""
  let stage := fun (s : String) => ONLY == "" || (ONLY.splitOn ",").contains s
  let LOGF ← env "LOGF" ""
  let log := fun (s : String) => do
    if LOGF == "" then IO.println s; (← IO.getStdout).flush
    else IO.FS.withFile LOGF .append fun h => do h.putStrLn s; h.flush
  let t0 ← IO.monoMsNow
  let F := s!"{OUT}/FourColor"
  let portFiles := (← System.FilePath.readDir s!"{PORT}/FourColor").map (·.fileName)
  let swapQ := fun (t : String) => t.replace "import FourColor.TheQuizTree\n" "import FourColor.KeptTree\n"
  if stage "emit" then
    -- hub 5: the port's files, importing the kept tree (Defs are finished in `defs`)
    for f in portFiles do
      if (f.startsWith "Present5Chk" || f.startsWith "Present5Step") && f.endsWith ".lean" then
        writeF OUT s!"FourColor/{f}" (swapQ (← IO.FS.readFile s!"{PORT}/FourColor/{f}"))
    for h in [6, 7, 8, 9, 10, 11] do
      let base ← IO.FS.readFile s!"{INP}/present{h}"
      let fixed ← ioEx s!"fix{h}" (fixPresent base (← IO.FS.readFile s!"{INP}/fix{h}.txt"))
      let defs ← IO.FS.readFile s!"{PORT}/FourColor/Present{h}Defs.lean"
      let hubFs := (portFiles.filter fun f => f.startsWith s!"Present{h}Hub" && f.endsWith ".lean").qsort (· < ·)
      let hubs ← hubFs.mapM fun f => IO.FS.readFile s!"{PORT}/FourColor/{f}"
      let mods ← ioEx s!"emit{h}" (GenPresent.emitAll fixed s!"present{h}" defs hubs "" 18 (quiz := "KeptTree"))
      let mut nchk := 0
      for (m, t) in mods do
        let t ← if h ≥ 7 && m.startsWith s!"Present{h}Chk" then
            nchk := nchk + 1; pure (dedupeChk (← ioEx m (patchChk t h)))
          else pure t
        -- unfilled Defs go to _gen; `defs` writes the real ones
        if m == s!"Present{h}Defs" then writeF OUT s!"_gen/defs_raw/{m}.lean" t
        else writeF OUT s!"FourColor/{m}.lean" t
      writeF OUT s!"_gen/probe{h}.lean" (probeText h)
      log s!"  hub {h}: {mods.size} modules ({nchk} Chk patched) [{(← IO.monoMsNow) - t0} ms]"
  if stage "defs" then
    let R := rulesMap (← IO.FS.readFile (← env "RULES" s!"{OUT}/_gen/rules.lean"))
    let p5 := druleForkHB (swapQ (← IO.FS.readFile s!"{PORT}/FourColor/Present5Defs.lean"))
    writeF OUT "FourColor/Present5Defs.lean" p5
    for h in [6, 7, 8, 9, 10, 11] do
      let raw ← IO.FS.readFile s!"{OUT}/_gen/defs_raw/Present{h}Defs.lean"
      let (dt, parts) ← ioEx s!"defs{h}" (fillDefs raw R (fork := h ≥ 7) >>= fun f => splitDefs f h)
      writeF OUT s!"FourColor/Present{h}Defs.lean" (druleForkHB dt)
      for (m, t) in parts do writeF OUT s!"FourColor/{m}.lean" t
      log s!"  hub {h}: Defs + {parts.size} Parts [{(← IO.monoMsNow) - t0} ms]"
    -- hoisted spoke bounds, hubs 7 and 8 (the pre-hoist Chk/Step modules are kept in _gen/prehoist: the native
    -- share-rule proof is generated from them)
    for H in [7, 8] do
      for e in ← System.FilePath.readDir F do
        let f := e.fileName
        if f.startsWith s!"Present{H}Chk" || f.startsWith s!"Present{H}Step" then
          writeF OUT s!"_gen/prehoist/{f}" (← IO.FS.readFile e.path)
      let mut chk := #[]; let mut steps := #[]; let mut plit : Std.HashMap String String := {}
      for e in ← System.FilePath.readDir F do
        let f := e.fileName
        if f.startsWith s!"Present{H}Chk" then
          chk := chk.push (((f.drop s!"Present{H}Chk".length).toString.dropEnd 5).toString.toNat!, ← IO.FS.readFile e.path)
        else if f.startsWith s!"Present{H}Step" then
          steps := steps.push ((f.dropEnd 5).toString, ← IO.FS.readFile e.path)
        else if f.startsWith s!"Present{H}Parts" then
          for l in (← IO.FS.readFile e.path).splitOn "\n" do
            if l.startsWith s!"def p{H}_" || l.startsWith s!"def q{H}_" then
              let w := (l.drop 4).toString
              match w.splitOn " : Part := " with
              | [nm, lit] => plit := plit.insert nm lit
              | _ => pure ()
      let R ← ioEx s!"hoist{H}.txt" (parseHoistRec (← IO.FS.readFile s!"{INP}/hoist{H}.txt"))
      let out ← ioEx s!"hoist{H}" (hoist R chk steps plit)
      for (m, t) in out do writeF OUT s!"FourColor/{m}.lean" t
      log s!"  hub {H}: hoisted, {out.size} modules [{(← IO.monoMsNow) - t0} ms]"
  if stage "efg" then
    let SRC ← env "SRC" OUT
    for X in ["E6", "E8", "E10", "F7", "F9", "F11", "F13", "F15", "F17", "G6", "G8", "G10", "G12", "G14"] do
      let cf := (parseConfigs (← IO.FS.readFile s!"{SRC}/FourColor/Lean632/Config{X}.lean"))[0]!
      let pg := if ["G12", "G14", "F15"].contains X then 1 else 8
      writeF OUT s!"FourColor/Lean632/Cert{X}.lean" (adaptBulk616 X (singleText 0 cf pg))
      log s!"  Cert{X} [{(← IO.monoMsNow) - t0} ms]"
  if stage "rules" then
    let B ← env "BODIES" s!"{OUT}/_gen"
    for n in [7, 8, 9, 10, 11] do
      let s := rulesModule n ((← IO.FS.readFile s!"{B}/body{n}.txt").trimAscii.toString)
      let s ← if ruleRows s > 2000 then ioEx s!"chunk{n}" (chunkRules s n) else pure s
      let s := recDepthDefs s
      let files ← if n == 7 then ioEx "split7" (splitRules s 7 3) else pure #[(s!"Rules{n}", s)]
      for (m, t) in files do writeF OUT s!"FourColor/FastHub/{m}.lean" t
      log s!"  Rules{n}: {files.size} modules [{(← IO.monoMsNow) - t0} ms]"
  log s!"done [{(← IO.monoMsNow) - t0} ms]"

#eval main
