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
      let dsplit := (← env "DEFS_SPLIT" "0") == "1" && h ≥ 7
      let (dt, dparts) ← if dsplit then ioEx s!"dsplit{h}" (splitDruleDefs (druleForkHB dt) R h) else pure (druleForkHB dt, #[])
      if dsplit && h == 7 then
        let some lk := R.get? "dchunkK" | throw (IO.userError "DEFS_SPLIT needs PrintDrules output in RULES")
        let some ll := R.get? "dchunkL" | throw (IO.userError "no dchunkL")
        let nk := (lk.splitOn ":= ").getLast!.trimAscii.toString.toNat!; let nl := (ll.splitOn ":= ").getLast!.trimAscii.toString.toNat!
        writeF OUT "FourColor/DruleChunks.lean" (druleChunksText nl nk)
      writeF OUT s!"FourColor/Present{h}Defs.lean" dt
      for (m, t) in dparts do writeF OUT s!"FourColor/{m}.lean" t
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
      -- CHK_GROUP=g: merge every g hoisted Chk modules into one (they hold only cheap Fact.mono checks,
      -- so the import load dominated); Step imports are rewritten to the merged names.
      let CG := (← env "CHK_GROUP" "1").toNat!
      let out ← if CG ≤ 1 then pure out else do
        let pfx := s!"Present{H}Chk"
        let isChk := fun (m : String) => m.startsWith pfx && (m.drop pfx.length).toString.all Char.isDigit
        let chks := (out.filter (isChk ·.1)).qsort (fun a b => (a.1.drop pfx.length).toString.toNat! < (b.1.drop pfx.length).toString.toNat!)
        let grpOf := fun (j : Nat) => (j - 1) / CG + 1
        let mut merged : Std.HashMap Nat (Array String × Array String) := {}
        for (m, t) in chks do
          let j := (m.drop pfx.length).toString.toNat!
          let ls := t.splitOn "\n"
          let imps := ls.filter (·.startsWith "import ")
          let body := ((t.splitOn "namespace FourColor\n").drop 1 |> "namespace FourColor\n".intercalate).replace "end FourColor\n" ""
          let (ai, ab) := merged.getD (grpOf j) (#[], #[])
          merged := merged.insert (grpOf j) (ai ++ imps.toArray, ab.push body)
        let mut res := out.filter (!isChk ·.1)
        res := res.map fun (m, t) =>
          if m.startsWith s!"Present{H}Step" then
            let ls := t.splitOn "\n"
            let (imps, rest) := ls.partition (·.startsWith "import ")
            let imps := imps.map fun l =>
              if l.startsWith s!"import FourColor.{pfx}" && (l.drop s!"import FourColor.{pfx}".length).toString.all Char.isDigit then
                s!"import FourColor.{pfx}{grpOf (l.drop s!"import FourColor.{pfx}".length).toString.toNat!}" else l
            let imps := imps.foldl (fun (a : Array String) l => if a.contains l then a else a.push l) #[]
            (m, "\n".intercalate (imps.toList ++ rest))
          else (m, t)
        for (g, (ai, ab)) in merged.toList do
          let own := fun (l : String) => l.startsWith s!"import FourColor.{pfx}"
          let imps := ai.foldl (fun (a : Array String) l => if a.contains l || own l then a else a.push l) #[]
          res := res.push (s!"{pfx}{g}", "\n".intercalate imps.toList ++ "\nset_option Elab.async false\n\nnamespace FourColor\n" ++
            String.join ab.toList ++ "end FourColor\n")
        -- remove the pre-hoist Chk files that no merged module replaces
        for (j, _) in chk do
          if j > (chks.size + CG - 1) / CG then
            let f : System.FilePath := s!"{OUT}/FourColor/{pfx}{j}.lean"
            if ← f.pathExists then IO.FS.removeFile f
        pure res
      for (m, t) in out do writeF OUT s!"FourColor/{m}.lean" t
      log s!"  hub {H}: hoisted, {out.size} modules [{(← IO.monoMsNow) - t0} ms]"
  if stage "efg" then
    let SRC ← env "SRC" OUT
    -- EFG_SKIP (comma list, e.g. F17): leave those certificates as they are in OUT (machines that cannot
    -- generate them place a copy first; the md5 check of the generated files still applies)
    let skip := (← env "EFG_SKIP" "").splitOn ","
    for X in ["E6", "E8", "E10", "F7", "F9", "F11", "F13", "F15", "F17", "G6", "G8", "G10", "G12", "G14"] do
      if skip.contains X then
        log s!"  Cert{X} skipped (EFG_SKIP)"
        continue
      let cf := (parseConfigs (← IO.FS.readFile s!"{SRC}/FourColor/Lean632/Config{X}.lean"))[0]!
      let pg := if ["G12", "G14", "F15"].contains X then 1 else 8
      writeF OUT s!"FourColor/Lean632/Cert{X}.lean" (adaptBulk616 X (singleText 0 cf pg))
      log s!"  Cert{X} [{(← IO.monoMsNow) - t0} ms]"
  if stage "rules" then
    let B ← env "BODIES" s!"{OUT}/_gen"
    for n in [7, 8, 9, 10, 11] do
      let s := rulesModule n ((← IO.FS.readFile s!"{B}/body{n}.txt").trimAscii.toString)
      let sfx := (← env "RULES_SUFFIX" "0") == "1"
      let rc := (← env "RULES_C" "300").toNat!
      let s ← if ruleRows s > 2000 then ioEx s!"chunk{n}" (chunkRules s n rc sfx) else pure s
      let s := recDepthDefs s
      let sp8 := (← env "RULES_SPLIT8" "0") == "1"
      let files ← if n == 7 then ioEx "split7" (splitRules s 7 3)
        else if n == 8 && sp8 then ioEx "split8" (splitRules s 8 3) else pure #[(s!"Rules{n}", s)]
      for (m, t) in files do writeF OUT s!"FourColor/FastHub/{m}.lean" t
      log s!"  Rules{n}: {files.size} modules [{(← IO.monoMsNow) - t0} ms]"
  log s!"done [{(← IO.monoMsNow) - t0} ms]"

#eval main
