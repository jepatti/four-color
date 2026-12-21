import Lean
import FourColor.FastHub.PreSort
open Lean FourColor FastHub

/-! Rule pre-filter stage for the hoisted hub `Facts` modules (static share-rule builds).

Each packed hub check sorts the whole rule list of its hub against its part. This stage reads a
generated `Present{H}Facts{m}` module, evaluates the parts of its checks, and rewrites it so the rule
lists are sorted once against the union `A` of the parts (or of a group of them), checked in the
kernel by `kernel_rfl`, and each check then sorts only the rules that straddle `A`
(`FastHub.PreSort`). The kept lists name the same rule terms as the `Rules{H}` modules, so the
kernel compares them by structure.

Usage, inside the tree: `lake env lean --run PreFacts.lean H file...` (rewrites the files in place;
a file is left as it is when filtering would not pay). -/

/-- One check of a Facts module: rotation, hubcap name, optional second edge (`hubSubn` text), bound. -/
structure Chk where
  rot : Nat
  hq : String
  sub : Option (Nat × Nat)
  b : String
  deriving Inhabited

/-- The text between `a` and the next `b`, after position `s`. -/
def between (t a b : String) : List String :=
  (t.splitOn a).drop 1 |>.map fun x => (x.splitOn b).head!

/-- Parse the checks of a Facts module, in file order. -/
def parseChecks (H : Nat) (t : String) : List Chk :=
  ((t.splitOn s!"theorem hc{H}_").drop 1).map fun blk =>
    let st := (blk.splitOn ":=").head!
    let words := (st.replace "(" " ( " |>.replace ")" " ) ").splitOn " " |>.filter (· ≠ "") |>.filter (· ≠ "\n")
    let words := words.map (·.trimAscii.toString) |>.filter (· ≠ "")
    -- ... ( hubcapRot H r hq ) [( hubSubn H j i )] b = true
    let i0 := words.idxOf "hubcapRot"
    let rot := words[i0 + 2]!.toNat!
    let hq := words[i0 + 3]!
    let rest := words.drop (i0 + 5)
    if rest.head! == "(" && rest[1]! == "hubSubn" then
      let j := rest[3]!.toNat!; let i := rest[4]!.toNat!
      let bw := rest.drop 6
      let b := if bw.head! == "(" then "(" ++ bw[1]! ++ ")" else bw.head!
      { rot, hq, sub := some (j, i), b }
    else
      let b := if rest.head! == "(" then "(" ++ rest[1]! ++ ")" else rest.head!
      { rot, hq, sub := none, b }

/-- Cost model (seconds), fitted on hub-7 pilots. -/
def cPre : Float := 6.5e-5
def cLit : Float := 3.0e-4
def cSort : Float := 1.2e-4
def cGrp : Float := 0.3

/-- A filter group: the checks it serves, its set, and its pre-sorts (indices into the parent list). -/
structure Grp where
  ix : List Nat
  A : Nat
  ks : Nat
  fs : List Nat
  kt : Nat
  ft : List Nat

/-- Pre-sort a list of rule indices against `A`. -/
def preIx (lw A : Nat) (codes : Array Nat) (l : List Nat) : Nat × List Nat :=
  l.foldr (fun r (k, f) => match cmpB lw A codes[r]! with
    | .subset => (k + 1, f) | .straddle => (k, r :: f) | .disjoint => (k, f)) (0, [])

def mkGrp (lw : Nat) (cs : Array (List Nat)) (sc tc : Array Nat) (ps pt : List Nat) (ix : List Nat) : Grp :=
  let A := ix.foldl (fun a i => cs[i]!.foldl (· ||| ·) a) 0
  let (ks, fs) := preIx lw A sc ps
  let (kt, ft) := preIx lw A tc pt
  { ix, A, ks, fs, kt, ft }

def chunks (l : List Nat) (g : Nat) : List (List Nat) :=
  if g == 0 then [l] else
  (List.range ((l.length + g - 1) / g)).map fun c => (l.drop (c * g)).take g

def kept (g : Grp) : Nat := g.fs.length + g.ft.length

def pop64 (x0 : UInt64) : Nat :=
  let m1 : UInt64 := 0x5555555555555555
  let m2 : UInt64 := 0x3333333333333333
  let m4 : UInt64 := 0x0f0f0f0f0f0f0f0f
  let h1 : UInt64 := 0x0101010101010101
  let x1 : UInt64 := x0 - ((x0 >>> 1) &&& m1)
  let x2 : UInt64 := (x1 &&& m2) + ((x1 >>> 2) &&& m2)
  let x3 : UInt64 := (x2 + (x2 >>> 4)) &&& m4
  ((x3 * h1) >>> 56).toNat

def popc (x : Nat) : Nat := Id.run do
  let mut c := 0
  let mut y := x
  while y > 0 do
    c := c + pop64 (y % 18446744073709551616).toUInt64; y := y >>> 64
  return c

/-- Greedy clusters of at most `g` checks: grow each from the first free check by the check that adds
the fewest bits to the union. -/
def clusters (cs : Array (List Nat)) (g : Nat) : List (List Nat) := Id.run do
  let oa : Array Nat := cs.map (·.foldl (· ||| ·) 0)
  let orc (i : Nat) : Nat := oa[i]!
  let mut free := List.range cs.size
  let mut out : Array (List Nat) := #[]
  while !free.isEmpty do
    let s := free.head!
    free := free.tail
    let mut grp := #[s]
    let mut B := orc s
    while grp.size < g && !free.isEmpty do
      let j := free.foldl (fun best j => if popc (B ||| orc j) < popc (B ||| orc best) then j else best) free.head!
      grp := grp.push j; B := B ||| orc j
      free := free.erase j
    out := out.push grp.toList
  return out.toList

/-- Choose: no filter, one filter, groups, or a module filter with groups under it. -/
def plan (lw : Nat) (cs : Array (List Nat)) (sc tc : Array Nat) :
    String × Float × Option Grp × List Grp := Id.run do
  let N := sc.size + tc.size
  let n := cs.size
  let all := List.range n
  let ps := List.range sc.size; let pt := List.range tc.size
  let mut best : String × Float × Option Grp × List Grp := ("none", n.toFloat * N.toFloat * cSort, none, [])
  let r := mkGrp lw cs sc tc ps pt all
  let cr := cGrp + N.toFloat * cPre + (kept r).toFloat * cLit
  let c := cr + n.toFloat * (kept r).toFloat * cSort
  if c < best.2.1 then best := ("root", c, some r, [])
  for G in [50, 25, 12, 6] do
    let cl := if G < n then clusters cs G else []
    for useRoot in (if kept r < N then [false, true] else [false]) do
      if G < n then
        let (bs, bt) := if useRoot then (r.fs, r.ft) else (ps, pt)
        let mut c := if useRoot then cr else 0.0
        let mut gs : Array Grp := #[]
        for ix in cl do
          let g := mkGrp lw cs sc tc bs bt ix
          c := c + cGrp + (bs.length + bt.length).toFloat * cPre + (kept g).toFloat * cLit +
            ix.length.toFloat * (kept g).toFloat * cSort
          gs := gs.push g
        if c < best.2.1 then
          best := (s!"{if useRoot then "root+" else ""}G{G}", c, if useRoot then some r else none, gs.toList)
  return best

unsafe def evalC (env : Environment) (α : Type) (n : Name) : IO α := do
  match env.evalConst α {} n with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"evalConst {n}: {e}")

/-- The chunk layout of a packed rule list: `(offset, length)` of `{nm}{H}_{c}` in list order. -/
unsafe def layout (env : Environment) (nm : String) (H : Nat) : IO (Array (List Rule)) := do
  let mut out := #[]
  let mut c := 0
  while env.contains (.str `FourColor s!"{nm}{H}_{c}") do
    out := out.push (← evalC env (List Rule) (.str `FourColor s!"{nm}{H}_{c}"))
    c := c + 1
  return out

/-- The rule terms, as the `Rules{H}` modules write them. -/
def ruleTerms (H : Nat) (fld : String) (ch : Array (List Rule)) : Array String := Id.run do
  let mut out := #[]
  let mut off := 0
  for l in ch do
    let mut j := 0
    for r in l do
      out := out.push s!"((rf{H}.{fld}.drop {off}).getD {j} .nil, {r.2.1}, {r.2.2})"
      j := j + 1
    off := off + l.length
  return out

def litL (terms : Array String) (l : List Nat) : String :=
  "[" ++ ",\n  ".intercalate (l.map fun i => terms[i]!) ++ "]"

unsafe def main (args : List String) : IO Unit := do
  let H := args[0]!.toNat!
  let files := args.drop 1
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let hqMods := (List.range 40).filterMap fun k =>
    let m := Name.mkSimple "FourColor" |>.str s!"Present{H}HQ{k + 1}"
    some m
  let mut imps : Array Import := #[{ module := `FourColor.FastHub.PreSort },
    { module := .str `FourColor.FastHub s!"Rules{H}" }]
  for m in hqMods do
    let f ← findOLean m
    if ← f.pathExists then imps := imps.push { module := m }
  let env ← importModules imps {} (loadExts := true)
  let src ← layout env "fsrc" H
  let tgt ← layout env "ftgt" H
  let sT := ruleTerms H "source" src; let tT := ruleTerms H "target" tgt
  let sc : Array Nat := (src.toList.flatten.map (·.2.1)).toArray
  let tc : Array Nat := (tgt.toList.flatten.map (·.2.1)).toArray
  let K : Kc ← evalC env Kc (.str `FourColor s!"fK{H}")
  let hubcapRot : Nat → Nat → Part → Part ← evalC env (Nat → Nat → Part → Part) `FourColor.hubcapRot
  let hubSubn : Nat → Nat → Nat → Nat ← evalC env (Nat → Nat → Nat → Nat) `FourColor.hubSubn
  for f in files do
    let t ← IO.FS.readFile f
    let tag := ((f.splitOn "/").getLast!.replace ".lean" "").replace s!"Present{H}Facts" s!"F{H}_"
    let checks := parseChecks H t
    if checks.isEmpty then continue
    let mut cs : Array (List Nat) := #[]
    for c in checks do
      let p := hubcapRot H c.rot (← evalC env Part (.str `FourColor c.hq))
      let pc := codeQ H p
      cs := cs.push (match c.sub with
        | none => [pc]
        | some (j, i) => [pc, rotB H (hubSubn H j i) pc])
    let (nm, cost, root, gs) := plan K.lw cs sc tc
    IO.println s!"PRE {f} {nm} est {cost} checks {cs.size}"
    if nm == "none" then continue
    let mut snip := ""
    let mut who : Array String := Array.replicate cs.size ""
    let emit (nmg : String) (g : Grp) (parent : Option (String × Grp)) (sTerms tTerms : Array String)
        (bs bt : List Nat) : String :=
      let fsI := g.fs; let ftI := g.ft
      let _ := bs; let _ := bt
      let (sl, tl) := match parent with
        | none => (s!"fsrc{H}", s!"ftgt{H}")
        | some (pn, _) => (s!"pS{pn}", s!"pT{pn}")
      let _ := (sTerms, tTerms, fsI, ftI)
      let head := s!"def pA{nmg} : ℕ := {g.A}\n\nrule_filter_def pS{nmg} : {sl} at pA{nmg} with fK{H}\n\nrule_filter_def pT{nmg} : {tl} at pA{nmg} with fK{H}\n\n"
      match parent with
      | none => head ++
          s!"set_option maxRecDepth 100000 in\nkernel_rfl pS{nmg}_e : preB fK{H}.lw pA{nmg} fsrc{H} = ({g.ks}, pS{nmg})\n\n" ++
          s!"set_option maxRecDepth 100000 in\nkernel_rfl pT{nmg}_e : preB fK{H}.lw pA{nmg} ftgt{H} = ({g.kt}, pT{nmg})\n\n" ++
          s!"theorem pS{nmg}_ok : PreOK fK{H}.lw pA{nmg} fsrc{H} {g.ks} pS{nmg} := preOK_of_preB pS{nmg}_e\n\n" ++
          s!"theorem pT{nmg}_ok : PreOK fK{H}.lw pA{nmg} ftgt{H} {g.kt} pT{nmg} := preOK_of_preB pT{nmg}_e\n\n"
      | some (pn, pg) => head ++
          s!"set_option maxRecDepth 100000 in\nkernel_rfl pS{nmg}_e : preB fK{H}.lw pA{nmg} pS{pn} = ({g.ks}, pS{nmg})\n\n" ++
          s!"set_option maxRecDepth 100000 in\nkernel_rfl pT{nmg}_e : preB fK{H}.lw pA{nmg} pT{pn} = ({g.kt}, pT{nmg})\n\n" ++
          s!"theorem pS{nmg}_ok : PreOK fK{H}.lw pA{nmg} fsrc{H} ({pg.ks} + {g.ks}) pS{nmg} := preOK_chain pS{pn}_ok (by decide +kernel) pS{nmg}_e\n\n" ++
          s!"theorem pT{nmg}_ok : PreOK fK{H}.lw pA{nmg} ftgt{H} ({pg.kt} + {g.kt}) pT{nmg} := preOK_chain pT{pn}_ok (by decide +kernel) pT{nmg}_e\n\n"
    let rootNm := s!"{tag}r"
    -- group lists index into the parent's kept list when there is a module filter
    match root with
    | some r =>
      snip := snip ++ emit rootNm r none sT tT [] []
      if gs.isEmpty then who := Array.replicate cs.size rootNm
    | none => pure ()
    let mut gi := 0
    for g in gs do
      let gn := s!"{tag}g{gi}"
      snip := snip ++ emit gn g (root.map fun r => (rootNm, r)) sT tT [] []
      for i in g.ix do who := who.set! i gn
      gi := gi + 1
    -- rewrite the module
    let nsKey := "namespace FourColor\n"
    let parts := t.splitOn nsKey
    let body := parts.drop 1 |> nsKey.intercalate
    -- proofs in order: every check proof is `fast1_H (by decide +kernel)` or `fast2_H (...)`
    let pieces := body.splitOn s!"_{H} (by decide +kernel)"
    let mut out := ""
    let mut k := 0
    for pc in pieces.dropLast do
      let kind := (pc.drop (pc.length - 1)).toString
      unless pc.endsWith "fast1" || pc.endsWith "fast2" do
        throw (IO.userError s!"{f}: unexpected text before a check proof")
      let g := who[k]!
      out := out ++ (pc.take (pc.length - 5)).toString ++
        s!"fast{kind}_{H} (fast{kind}P_sound pS{g}_ok pT{g}_ok (by decide +kernel))"
      k := k + 1
    out := out ++ pieces.getLast!
    if k != cs.size then throw (IO.userError s!"{f}: {k} proofs for {cs.size} checks")
    let head := parts.head!.replace s!"import FourColor.HubFact" s!"import FourColor.HubFact\nimport FourColor.FastHub.PreSort\nimport FourColor.FastHub.RuleFilter\nimport FourColor.KernelRfl"
    IO.FS.writeFile f (head ++ nsKey ++ "open FastHub\n\n" ++ snip ++ out)
