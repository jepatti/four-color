import WinnMayer.Hub
import WinnMayer.Mayer.MHub
import WinnMayer.Winn.Hub

/-!
# The presentation trees of this package, written at build time

`build.sh` runs this file (`lake env lean gen/GenTrees.lean`, from the build directory) after the
configurations, quiz trees and leaf lemmas are compiled and before the presentation modules are.
It runs our own searches and writes the presentation modules:

* `WinnMayer/Present5.lean`: seven neighbors, hub 5 (split spokes, hats, fans; leaves = reducible or a face above six);
* `WinnMayer/Mayer/{P5_*,P6_0,P7_0,Present5,Present6,Present7}.lean`: Mayer's case, hubs 5, 6, 7
  (leaves = `mredp` or a hubcap of singleton bounds; subtrees of 400..4000 leaves become lemmas,
  lemmas are packed into modules of about 6000 leaves so they build in parallel);
* `WinnMayer/Winn/{Present5,Present6}.lean`: Winn's lemma, hubs 5 and 6 (no rules).

Nothing here is trusted: every step the files take is a kernel computation when they are compiled.
The run fails if a search leaves an open part.
-/

namespace FourColor.WinnMayer.Gen

open FourColor FourColor.WinnMayer FourColor.WinnMayer.Mayer FourColor.WinnMayer.Winn

def locN : SubpartLoc → String
  | .spoke => ".spoke" | .hat => ".hat" | .fan1 => ".fan1" | .fan2 => ".fan2" | .fan3 => ".fan3"

/-- Split tree of a search; `aux` numbers the kind of closed leaf. -/
inductive T
  | leaf (s : String)
  | split (i : SubpartLoc) (j k : ℕ) (lo : Bool) (l r : T)
  | fail
  deriving Inhabited

def T.leaves : T → ℕ
  | .split _ _ _ _ l r => l.leaves + r.leaves
  | _ => 1

def T.fails : T → ℕ
  | .split _ _ _ _ l r => l.fails + r.fails
  | .fail => 1
  | .leaf s => if s.startsWith "sorry" then 1 else 0

/-- Generic splitting search: `close p` names the closing lemma (with its argument text), or none;
`splitOf i r` the split to make at a range. Locations are tried in the order of `locs`. -/
partial def search (locs : ℕ → List (SubpartLoc × ℕ)) (rangeAt : SubpartLoc → ℕ → Part → Option PRange)
    (splitOf : SubpartLoc → PRange → Option (ℕ × Bool)) (close : Part → Option String) (p : Part) : T :=
  match close p with
  | some s => .leaf s
  | none =>
    let pk := (locs p.size).findSome? fun (i, j) =>
      match rangeAt i j p with
      | some r => match splitOf i r with
        | some (k, lo) => if decide (Part.GoodSplit i j k p) then some (i, j, k, lo) else none
        | none => none
      | none => none
    match pk with
    | some (i, j, k, lo) =>
        .split i j k lo (search locs rangeAt splitOf close (Part.splitPart i j k lo p))
          (search locs rangeAt splitOf close (Part.splitPart i j k (!lo) p))
    | none => .fail

/-- Proof text of a tree with the split lemma `splitL`. -/
partial def emit (splitL : String) (ind : String) : T → String
  | .leaf s => ind ++ s ++ "\n"
  | .fail => ind ++ "sorry\n"
  | .split i j k lo l r =>
      ind ++ s!"refine {splitL} {locN i} {j} {k} {lo} (by decide +kernel) ?_ ?_\n" ++
      ind ++ "· " ++ (emit splitL (ind ++ "  ") l).drop (ind.length + 2) ++
      ind ++ "intro _\n" ++ emit splitL ind r

/-! ## Locations and ranges -/

def locs3 (n : ℕ) : List (SubpartLoc × ℕ) :=
  (List.range n).map (fun j => (.spoke, j)) ++ (List.range n).map (fun j => (.hat, j)) ++
    (List.range n).map (fun j => (.fan1, j))

def rangeAt3 (i : SubpartLoc) (j : ℕ) (p : Part) : Option PRange :=
  match i, p.drop j with
  | .spoke, .cons s _ _ => some s
  | .hat, .cons _ h _ => some h
  | .hat, .cons6 h _ _ => some h
  | .fan1, .cons6 _ f _ => some f
  | .fan1, .cons .pr66 _ _ => some .pr59
  | _, _ => none

def locs5 (n : ℕ) : List (SubpartLoc × ℕ) :=
  (List.range n).map (fun j => (.spoke, j)) ++ (List.range n).map (fun j => (.hat, j)) ++
    (List.range n).map (fun j => (.fan1, j)) ++ (List.range n).map (fun j => (.fan2, j)) ++
    (List.range n).map (fun j => (.fan3, j))

def rangeAt5 (i : SubpartLoc) (j : ℕ) (p : Part) : Option PRange :=
  match i, p.drop j with
  | .spoke, .cons s _ _ => some s
  | .hat, .cons _ h _ => some h
  | .hat, .cons6 h _ _ => some h
  | .hat, .cons7 h _ _ _ => some h
  | .hat, .cons8 h _ _ _ _ => some h
  | .fan1, .cons6 _ f _ => some f
  | .fan1, .cons7 _ f _ _ => some f
  | .fan1, .cons8 _ f _ _ _ => some f
  | .fan2, .cons7 _ _ f _ => some f
  | .fan2, .cons8 _ _ f _ _ => some f
  | .fan3, .cons8 _ _ _ f _ => some f
  | .fan1, .cons .pr66 _ _ => some .pr59
  | .fan1, .cons .pr77 _ _ => some .pr59
  | .fan1, .cons .pr88 _ _ => some .pr59
  | .fan2, .cons .pr77 _ _ => some .pr59
  | .fan2, .cons .pr88 _ _ => some .pr59
  | .fan3, .cons .pr88 _ _ => some .pr59
  | _, _ => none

/-! ## Seven neighbors, hub 5 -/

def splitSix (_ : SubpartLoc) (r : PRange) : Option (ℕ × Bool) :=
  if r.lo = 5 ∧ r.hi ≠ 5 then some (5, true)
  else if r.lo = 6 ∧ r.hi ≠ 6 then some (6, false)
  else none

def closeSix (p : Part) : Option String :=
  if freeRedpart p then some "exact succeedC_by_reducibility (by decide +kernel)"
  else if !(Part.maxOk 6 p) then some "exact succeedC_by_max (by decide +kernel)"
  else none

def present5Six : IO String := do
  let t := search locs3 rangeAt3 splitSix closeSix (Part.free 5)
  if t.fails ≠ 0 then throw (IO.userError s!"seven neighbors, hub 5: {t.fails} open parts")
  IO.println s!"seven neighbors, hub 5: {t.leaves} leaves"
  return "import WinnMayer.Hub\n\n/-!\n# Hub 5 when every degree is at most six, without discharging rules\n\n" ++
    "Written by a search over the five configurations of `WinnMayer.Configs`.\n" ++
    "Every side condition is a kernel computation.\n-/\n\nnamespace FourColor.WinnMayer\n\n" ++
    "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\n" ++
    "/-- No face of arity 5 in a minimal counter-example whose faces all have arity at most 6. -/\n" ++
    "theorem present5 : SucceedsInC 6 (Part.free 5) (Part.free 5) := by\n" ++
    emit "succeedC_by_split" "  " t ++ "\nend FourColor.WinnMayer\n"

/-! ## Winn's lemma, hubs 5 and 6 -/

def splitW (_ : SubpartLoc) (r : PRange) : Option (ℕ × Bool) :=
  if r.lo = 5 ∧ r.hi ≠ 5 then some (5, true)
  else if r.lo = 6 ∧ r.hi ≠ 6 then some (6, true)
  else none

/-- `six`: also close by the wheel 6:556666 and by "all six spokes are 6" (hub 6). -/
def closeW (six : Bool) (p : Part) : Option String :=
  if redpart mayerQuizTree p then some "exact succeedW_by_reducibility (by decide +kernel)"
  else if L2.l2Redpart p then some "exact succeedW_by_reducibility2 (by decide +kernel)"
  else if six && redpart w6QuizTree p then some "exact succeedW_by_reducibility3 (by decide +kernel)"
  else if spokeBig p then some "exact succeedW_by_big (by decide +kernel)"
  else if six && allSix p then some "exact succeedW_by_allSix (by decide +kernel)"
  else none

def presentW (n : ℕ) : IO String := do
  let t := search locs5 rangeAt5 splitW (closeW (n == 6)) (Part.free n)
  if t.fails ≠ 0 then throw (IO.userError s!"Winn hub {n}: {t.fails} open parts")
  IO.println s!"Winn hub {n}: {t.leaves} leaves"
  return s!"import WinnMayer.Winn.Hub\n\n/-! Hub {n} of Winn's lemma: written by a search (no rules); every side condition is a kernel computation. -/\n\nnamespace FourColor.WinnMayer.Winn\n\nopen FourColor FourColor.WinnMayer.Mayer\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem presentW{n} : SucceedsInW (Part.free {n}) (Part.free {n}) := by\n" ++
    emit "succeedW_by_split" "  " t ++ "\nend FourColor.WinnMayer.Winn\n"

/-! ## Mayer's case, hubs 5, 6, 7 -/

def splitM (i : SubpartLoc) (r : PRange) : Option (ℕ × Bool) :=
  if r.lo = 5 ∧ r.hi ≠ 5 then some (5, true)
  else if r.lo = 6 ∧ r.hi ≠ 6 then some (6, true)
  else if i = .spoke ∧ r.lo = 7 ∧ r.hi ≠ 7 then some (7, true)
  else none

/-- Hubcap of singletons, if their bounds sum to at most `-(60 - 10 n)`. -/
def hubLeaf (p : Part) : Option (List ℤ) :=
  let n := p.size
  let bs := (List.range n).map fun j => bestB n j p
  if bs.all Option.isSome then
    let l := bs.map (·.getD 0)
    if l.sum + (60 - 10 * (n : ℤ)) ≤ 0 then some l else none
  else none

def spokesFixed (p : Part) : Bool :=
  (List.range p.size).all fun j => (spokeR j p).lo == (spokeR j p).hi

def hcOf : List ℤ → ℕ → MHubcap
  | [], _ => .nil
  | b :: bs, j => .one j b (hcOf bs (j + 1))

def hcStr : List ℤ → ℕ → String
  | [], _ => ".nil"
  | b :: bs, j => s!"(.one {j} ({b}) {hcStr bs (j + 1)})"

/-- Mayer leaves: a part whose spokes are fixed and whose singleton bounds are small enough closes by a
hubcap; the hubcap is checked here too, and a failed check stops the run. -/
def closeM (p : Part) : Option String :=
  if mredp p then some "exact succeedM_by_reducibility (by decide +kernel)"
  else match (if spokesFixed p then hubLeaf p else none) with
    | some bs =>
      if MhubcapCover p.size (hcOf bs 0) && MhubcapFit mredp (MdruleFork Part.conversePart p.size) p (hcOf bs 0)
      then some s!"exact succeedM_by_hubcap {hcStr bs 0} (by decide) (by decide +kernel) (by decide +kernel)"
      else some "sorry -- hubcap check failed"
    | none => none

def flat (s : String) : String :=
  let t := (s.replace "\n" " ")
  (t.splitOn " ").filter (· ≠ "") |> " ".intercalate

structure St where
  lemmas : Array (String × ℕ × String) := #[]   -- name, leaves, body
  cnt : ℕ := 0

/-- Proof text for subtree `t` at part `p`; subtrees of 400..4000 leaves become separate lemmas. -/
partial def emitM (hub : ℕ) (ind : String) (p : Part) (t : T) (top : Bool) (inL : Bool := false) :
    StateM St String := do
  if !top && !inL && t.leaves ≥ 400 && t.leaves ≤ 4000 then
    let s ← get
    let nm := s!"m{hub}_{s.cnt}"
    set { s with cnt := s.cnt + 1 }
    let body ← emitM hub "  " p t true true
    modify fun s => { s with lemmas := s.lemmas.push (nm, t.leaves,
      s!"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem {nm} (p₀ : Part) : SucceedsInM p₀ ({flat (reprStr p)}) := by\n" ++ body) }
    return ind ++ s!"exact {nm} _\n"
  match t with
  | .leaf s => return ind ++ s ++ "\n"
  | .fail => return ind ++ "sorry\n"
  | .split i j k lo l r =>
      let a ← emitM hub (ind ++ "  ") (Part.splitPart i j k lo p) l false inL
      let b ← emitM hub ind (Part.splitPart i j k (!lo) p) r false inL
      return ind ++ s!"refine succeedM_by_split {locN i} {j} {k} {lo} (by decide +kernel) ?_ ?_\n" ++
        ind ++ "· " ++ a.drop (ind.length + 2) ++ ind ++ "intro _\n" ++ b

def headerM (imports : List String) (doc : String) : String :=
  "\n".intercalate (imports.map ("import " ++ ·)) ++
    s!"\n\n/-! {doc} -/\n\nnamespace FourColor.WinnMayer.Mayer\n\nopen FourColor\n\n"

/-- The modules of hub `hub` of Mayer's case: (file name, text). -/
def presentM (hub : ℕ) : IO (Array (String × String)) := do
  let t := search locs5 rangeAt5 splitM closeM (Part.free hub)
  if t.fails ≠ 0 then throw (IO.userError s!"Mayer hub {hub}: {t.fails} open parts")
  let (main, st) := (emitM hub "  " (Part.free hub) t true).run {}
  -- pack the lemmas into modules of about 6000 leaves
  let mut files : Array (Array (String × ℕ × String)) := #[#[]]
  let mut acc := 0
  for l in st.lemmas do
    if acc + l.2.1 > 6000 && !(files.back!.isEmpty) then
      files := files.push #[]; acc := 0
    files := files.modify (files.size - 1) (·.push l); acc := acc + l.2.1
  IO.println s!"Mayer hub {hub}: {t.leaves} leaves, {st.lemmas.size} lemmas, {files.size} modules"
  let mut out : Array (String × String) := #[]
  let mut names : List String := []
  for fi in [0:files.size] do
    let nm := s!"P{hub}_{fi}"
    names := names ++ [s!"WinnMayer.Mayer.{nm}"]
    let body := "\n".intercalate (files[fi]!.toList.map (·.2.2))
    out := out.push (nm, headerM ["WinnMayer.Mayer.MHub"]
      s!"Hub {hub} of Mayer's case, part {fi}: written by the Mayer search (our rules, our configurations); every side condition is a kernel computation." ++
      body ++ "\nend FourColor.WinnMayer.Mayer\n")
  out := out.push (s!"Present{hub}", headerM names s!"Hub {hub} of Mayer's case: the top of the presentation tree." ++
    s!"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem presentM{hub} : SucceedsInM (Part.free {hub}) (Part.free {hub}) := by\n" ++
    main ++ "\nend FourColor.WinnMayer.Mayer\n")
  return out

/-- Write `text` to `path` unless the file already has exactly this text (keeps lake's traces). -/
def writeIfChanged (path : String) (text : String) : IO Unit := do
  if (← System.FilePath.pathExists path) then
    if (← IO.FS.readFile path) == text then return
  IO.FS.writeFile path text

def main (only : List String) : IO Unit := do
  let dir := (← IO.getEnv "DC_OUT").getD "."
  let want := fun (s : String) => only.isEmpty || only.contains s
  let t0 ← IO.monoMsNow
  if want "six" then
    writeIfChanged s!"{dir}/WinnMayer/Present5.lean" (← present5Six)
  if want "winn" then
    for n in [5, 6] do writeIfChanged s!"{dir}/WinnMayer/Winn/Present{n}.lean" (← presentW n)
  if want "mayer" then
    for hub in [7, 6, 5] do
      for (nm, txt) in ← presentM hub do writeIfChanged s!"{dir}/WinnMayer/Mayer/{nm}.lean" txt
  IO.println s!"presentation trees written [{(← IO.monoMsNow) - t0} ms]"

end FourColor.WinnMayer.Gen

-- DC_OUT = output root (default: the build directory); DC_ONLY = comma list of six, winn, mayer
#eval show IO Unit from do
  let only := ((← IO.getEnv "DC_ONLY").getD "").splitOn "," |>.filter (· ≠ "")
  FourColor.WinnMayer.Gen.main only
