import GenHyb

/-!
# The W5 coloring certificate, written at build time

`build.sh` compiles this file as the executable `genw5` (it imports only the Lean generators of
`../../Proofs/older/generators/leangen`, no Mathlib) and runs it from the build directory before `lake build`.
It reads the configuration `cfW5` from `WinnMayer/Lift/ConfigW5.lean` and runs the certificate chain of
`GenHyb.chain` (closure planes, residual certificate, chord-aware mask walk, hybrid assembly), then
renames the result into this package:

* `WinnMayer/Lift/W5Mask.lean` (the mask walk),
* `WinnMayer/Lift/W5Hyb.lean` (the hybrid certificate; its last theorem is the coclosure half of
  C-reducibility for W5, used by `WinnMayer.Lift.ReducibleW5`).

Nothing here is trusted: both files are kernel computations when compiled.
-/

open GenBulk GenHyb

/-- Port names of the chain (`Cfg000`, `Hyb000`, 616 adapter) to this package's names. -/
def toPackage (t : String) : String :=
  t.replace "import FourColor.Lean632.W5Mask" "import WinnMayer.Lift.W5Mask"
    |>.replace "import FourColor.Lean632.ConfigW5" "import WinnMayer.Lift.ConfigW5"
    |>.replace "import FourColor.Lean632.HybridLift" "import WinnMayer.Lift.HybridLift"
    |>.replace "`Lean632.W5Mask`" "`WinnMayer.Lift.W5Mask`"
    |>.replace "for configuration 0 (" "for configuration W5 ("
    -- American spelling in comments; the port identifier `colourCode` keeps its name
    |>.replace "colourCode" "\u0000" |>.replace "colour" "color" |>.replace "\u0000" "colourCode"

def writeIfChanged (path : String) (text : String) : IO Unit := do
  if (← System.FilePath.pathExists path) then
    if (← IO.FS.readFile path) == text then return
  IO.FS.writeFile path text

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  let t0 ← IO.monoMsNow
  let cfs := parseConfigs (← IO.FS.readFile s!"{dir}/WinnMayer/Lift/ConfigW5.lean")
  if cfs.size != 1 then
    IO.eprintln s!"genw5: expected one configuration in ConfigW5.lean, found {cfs.size}"; return 1
  match chain cfs[0]! 0 (okGroup := 8) (lowmem := false) with
  | .error e => IO.eprintln s!"genw5: {e}"; return 1
  | .ok (mt, hy) =>
    let (mask, files) := adapt616 "W5" 0 false mt hy
    if files.size != 1 then
      IO.eprintln s!"genw5: expected one hybrid module, got {files.size}"; return 1
    writeIfChanged s!"{dir}/WinnMayer/Lift/W5Mask.lean" (toPackage mask)
    writeIfChanged s!"{dir}/WinnMayer/Lift/W5Hyb.lean" (toPackage files[0]!.2)
    IO.println s!"W5 certificate written [{(← IO.monoMsNow) - t0} ms]"
    return 0
