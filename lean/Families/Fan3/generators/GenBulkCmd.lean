import GenBulk
import GenFiles
/-! Command `bulk_group "Name" [i, j, ...]`: elaborates the port's bulk certificate text for configurations with
0-based indices `i, j, ...`, exactly as `scripts/gen_bulk_jobs.py` would write it. Configurations are read from the
source of the pinned port module `FourColor.Configurations` (located next to its `.olean`). -/
open Lean Elab Command

namespace GenBulk

def configsSource : IO String := do
  let ol ← Lean.findOLean `FourColor.Configurations
  let s := ol.toString
  let tail := "/.lake/build/lib/lean/FourColor/Configurations.olean"
  unless s.endsWith tail do throw (IO.userError s!"unexpected olean path {s}")
  let src := (s.dropEnd tail.length).toString ++ "/FourColor/Configurations.lean"
  IO.FS.readFile src

/-- the generated text with its import lines dropped -/
def stripImports (t : String) : String :=
  "\n".intercalate ((t.splitOn "\n").filter (fun l => !l.startsWith "import "))

syntax (name := bulkGroup) "bulk_group " str "[" num,* "]" : command
@[command_elab bulkGroup] def elabBulkGroup : CommandElab := fun stx => do
  let name := stx[1].isStrLit?.get!
  let idxs := (stx[3].getSepArgs.map (·.isNatLit?.get!))
  let t0 ← IO.monoMsNow
  let cfs := parseConfigs (← configsSource)
  unless cfs.size == 633 do throwError "expected 633 configurations, read {cfs.size}"
  let txt := groupText name cfs idxs
  let t1 ← IO.monoMsNow
  GenCore.elabText ("set_option linter.unusedSimpArgs false\n" ++ stripImports txt)
  let t2 ← IO.monoMsNow
  logInfo m!"bulk_group {name}: generate {t1-t0} ms ({txt.length} chars), elaborate+check {t2-t1} ms"


/-- `m`, `R`, `C` of the bulk certificate of a configuration, as text (gen_bulk_jobs.py layout) -/
def planesText (cf : Cfg) : String := Id.run do
  let n := (cprsize cf.prog).toNat
  let good := cpcolorStored cf.prog
  let ctr := match contractProg cf with | some c => cpcolorStored c | none => {}
  let P := planes n good ctr
  let m := n - 1; let N := 3 ^ m
  let R := (Array.range 7).map fun b => planeChunks N fun i => !P.good[i]! && (P.rank[i]! >>> b) % 2 == 1
  let C := (Array.range 4).map fun b => planeChunks N fun i => (P.choice[i]! >>> b) % 2 == 1
  let SEP := ",\n  "
  return s!"/-- The number of stored digits: the ring size less one. -/
def m : ℕ := {m}

/-- Rank planes: bit `b` of the rank of trace `i`; all bits set means \"not certified\". -/
def R : List ℕ := [
  {SEP.intercalate (R.toList.map lit)}]

/-- Choice planes: the position each certified trace is argued with. -/
def C : List ℕ := [
  {SEP.intercalate (C.toList.map lit)}]
"

def decodeStep (k : Nat) : St :=
  if k ≥ 100 then .R (k - 100) else #[St.R', .Y, .H, .U, .K, .A][k]!

/-- `bulk_planes cf`: defines `m`, `R` (rank planes) and `C` (choice planes) of the bulk C-reducibility
certificate of the configuration `cf` (any term of type `FourColor.Config`), computed by the compiled generator.
The theorems that check them stay hand-written next to the command. -/
syntax (name := bulkPlanes) "bulk_planes " term : command
@[command_elab bulkPlanes] unsafe def elabBulkPlanes : CommandElab := fun stx => do
  let t := stx[1]
  let cfgTy := mkIdent `FourColor.Config
  let enc ← `((fun (c : $cfgTy) => (c.sym, c.contract, c.prog.map fun s => match s with
      | .R n => 100 + n | .R' => 0 | .Y => 1 | .H => 2 | .U => 3 | .K => 4 | .A => 5)) $(⟨t⟩))
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Bool)
    (mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) (mkApp (mkConst ``List [0]) (mkConst ``Nat)))
  let t0 ← IO.monoMsNow
  let (sym, cci, prog) ← liftTermElabM <| Term.evalTerm (Bool × List Nat × List Nat) ty enc
  let cf : Cfg := ⟨sym, cci, prog.map decodeStep⟩
  let txt := planesText cf
  let t1 ← IO.monoMsNow
  GenCore.elabText txt
  let t2 ← IO.monoMsNow
  logInfo m!"bulk_planes: ring {(cprsize cf.prog).toNat}; generate {t1-t0} ms ({txt.length} chars), elaborate {t2-t1} ms"

end GenBulk
