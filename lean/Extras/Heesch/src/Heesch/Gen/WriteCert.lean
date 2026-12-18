import HGen.Emit
/-! Build-time generator of the no-6s case tree: searches with the compiled generator (`HGen`),
then writes the chunk modules `C*.lean` and `Root.lean` into the given directory.
Usage: `lake env lean <dynlibs> --run Heesch/Gen/WriteCert.lean OUTDIR CONTROLDIR [budget]` -/
open HG

def main (args : List String) : IO Unit := do
  let dir := args.headD "Heesch/Cert"
  let cdir := args[1]?.getD "controls"
  let budget : Float := match args[2]? with
    | some b => (b.toNat?.getD 10).toFloat
    | none => 10
  let t0 ← IO.monoMsNow
  let (a0, tree, st) ← run false
  IO.println s!"search: {repr st}, {(← IO.monoMsNow) - t0} ms"
  if st.fail > 0 then throw (IO.userError s!"search failed on {st.fail} cases")
  let k ← emit dir cdir a0 tree budget
  IO.println s!"wrote {k} chunk modules and Root.lean to {dir}, {(← IO.monoMsNow) - t0} ms"
