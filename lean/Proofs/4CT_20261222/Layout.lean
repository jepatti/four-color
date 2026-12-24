import FCT.Cfg.Table
import FCT.P542.Data
import FCT.P600.Data
import FCT.P633.Data

/-!
# How the work is split into files

`lake env lean --run Layout.lean` writes the files in `FCT/Red` and, for every proof, those in `Hub` and the file `Usable.lean`. They
contain no data, only which part of the work each file does, so they change only when a hub needs another number of parts, or when the
list of configurations of a proof changes.
-/
open System

/-- how the checks of one hub degree are split: files and kernel checks per file, for the search and for the placements -/
structure Split where
  n : Nat
  walk : Nat × Nat
  use : Nat × Nat

def rsst : List Split := [⟨5, (1, 1), (1, 4)⟩, ⟨6, (1, 2), (1, 8)⟩, ⟨7, (6, 20), (6, 8)⟩, ⟨8, (8, 20), (5, 8)⟩, ⟨9, (10, 20), (3, 8)⟩,
  ⟨10, (6, 16), (1, 8)⟩, ⟨11, (1, 12), (1, 8)⟩]

/-- with the lines of the share rule there is more to do at the hubs of degree 7 and 8 -/
def shared : List Split := [⟨5, (1, 1), (1, 4)⟩, ⟨6, (1, 2), (1, 8)⟩, ⟨7, (12, 80), (6, 8)⟩, ⟨8, (16, 60), (5, 8)⟩, ⟨9, (16, 24), (3, 8)⟩,
  ⟨10, (6, 16), (1, 8)⟩, ⟨11, (1, 12), (1, 8)⟩]

/-- the proofs -/
def proofs : List (String × List Nat × List Split) := [("P633", FCT.P633.lines, rsst), ("P600", FCT.P600.lines, rsst),
  ("P542", FCT.P542.lines, shared)]

/-- the share rule as a second round: files and kernel checks per file for the lines of senders of one degree -/
def second : List (Nat × Nat × Nat) := [(7, 10, 48), (8, 8, 64)]

/-- configurations in one file of reducibility checks -/
def perRed : Nat := 5

def write (f : String) (l : List String) : IO Unit := do
  let p : FilePath := f
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p ("\n".intercalate ("module" :: "" :: l) ++ "\n")

def clear (d : String) : IO Unit := do if ← FilePath.pathExists d then IO.FS.removeDirAll d

def options : List String := ["", "public section", "", "set_option maxRecDepth 1000000", "set_option Elab.async false"]
/-- for the files of the hubs, where one command does many checks -/
def hubOptions : List String := options ++ ["set_option maxHeartbeats 0"]

def main : IO Unit := do
  let table := FCT.Cfg.table.length
  clear "FCT/Red"
  for i in [0 : (table + perRed - 1) / perRed] do
    write s!"FCT/Red/R{i}.lean" (["public import FCT.Bulk.Crit", "public import FCT.Cfg", "import FCT.Ring", "import FCT.Bulk.RedCmd"] ++ options ++
      [s!"reduce_configs {i * perRed} to {min table ((i + 1) * perRed) - 1}"])
  for (P, lines, splits) in proofs do
    clear s!"FCT/{P}/Hub"
    let files := (lines.map (· / perRed)).eraseDups
    write s!"FCT/{P}/Usable.lean" (["public import FCT.Bulk.Crit", s!"public import FCT.{P}.Data"] ++ files.map (s!"import FCT.Red.R{·}") ++
      ["import FCT.Bulk.RedCmd", "", "public section", "", s!"/-! Every configuration of the list is reducible: `FCT.{P}.usable`. -/", "",
       "set_option maxRecDepth 100000", s!"namespace FCT.{P}", "join_configs cfgs", s!"end FCT.{P}"])
    for ⟨n, (k, s), (k', s')⟩ in splits do
      let dir := s!"FCT.{P}.Hub.D{n}"
      let path := s!"FCT/{P}/Hub/D{n}"
      let ns := s!"namespace FCT.{P}.H{n}"
      let nd := s!"end FCT.{P}.H{n}"
      write s!"{path}/Data.lean" (["public import FCT.Wheel.Bounds", s!"public import FCT.{P}.Data", "public import FCT.Wheel.Rows", "import FCT.Wheel.Krfl", "meta import FCT.Wheel.Setup",
        s!"meta import FCT.{P}.Data", "", "@[expose] public section", "", "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", "set_option Elab.async false",
        ns, "open FCT.LD FCT.Cap FCT.Map FCT.Wheel FCT.Near", s!"hub_data {n} rules cfgs {k * s} {k' * s'}", nd])
      let part (f cmd : String) := write s!"{path}/{f}.lean" ([s!"public import {dir}.Data", "import FCT.Wheel.Setup"] ++ hubOptions ++ [ns, "open FCT.Near", cmd, nd])
      for i in [0:k] do part s!"W{i}" s!"hub_walk {i} {s}"
      for i in [0:k'] do part s!"U{i}" s!"hub_use {n} cfgs {i} {s'}"
      write s!"{path}.lean" ([s!"public import {dir}.Data"] ++ (List.range k).map (s!"import {dir}.W{·}") ++ (List.range k').map (s!"import {dir}.U{·}") ++
        ["import FCT.Wheel.Setup"] ++ hubOptions ++ [ns, "open FCT.Near FCT.Wheel", s!"hub_bound {n} rules cfgs {k} {s} {k'} {s'}", nd])
  clear "FCT/P542/Native"
  for (n, k, s) in second do
    let path := s!"FCT/P542/Native/D{n}"
    let ns := s!"namespace FCT.P542.H{n}"
    let nd := s!"end FCT.P542.H{n}"
    write s!"{path}/Data.lean" ([s!"public import FCT.P542.Hub.D{n}.Data", "public import FCT.Wheel.Settled", "import FCT.Wheel.Krfl", "meta import FCT.Wheel.ShareCmd",
      "meta import FCT.P542.Data", "", "@[expose] public section", "", "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", "set_option Elab.async false",
      ns, "open FCT.LD FCT.Cap FCT.Map FCT.Wheel FCT.Near", s!"share_data {n} RulesData.all share {k * s}", nd])
    for i in [0:k] do
      write s!"{path}/V{i}.lean" ([s!"public import FCT.P542.Native.D{n}.Data", "import FCT.Wheel.ShareCmd"] ++ hubOptions ++ [ns, s!"share_check {i} {s}", nd])
    write s!"{path}.lean" ([s!"public import FCT.P542.Native.D{n}.Data", s!"import FCT.P542.Hub.D{n}"] ++ (List.range k).map (s!"import FCT.P542.Native.D{n}.V{·}") ++
      ["import FCT.Wheel.ShareCmd"] ++ hubOptions ++ [ns, "open FCT.Near FCT.Wheel", s!"share_settled {n} RulesData.all share cfgs {k} {s}", nd])
