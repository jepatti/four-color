import Std.Data.HashMap
import Std.Data.HashSet
/-! Port of our Python presentation emitter (tree parser, part splitter, emit_lean.py): emits the port-format
presentation modules Present<n>Defs / Present<n>Chk<i> / Present<n>Step<i> / Present<n> from a presentation file.
Output is byte-identical to emit_lean.py (checked against the FCT616 tree). -/
namespace GenPresent

/-! ### lean_part.py -/
abbrev Rg := Nat × Nat
/-- subpart: kind 0 = cons (spoke, hat), 6/7/8 = cons6/7/8 (hat, fans...) -/
structure SP where
  kind : Nat
  r : Array Rg
deriving BEq, Hashable, Inhabited
abbrev Part := Array SP

def FREE : Rg := (5, 9)
def rname (r : Rg) : String := s!"pr{r.1}{r.2}"
def ofBounds (lo hi : Nat) : Rg := let lo := min (max lo 5) 9; (lo, min (max hi lo) 9)
def meet (r q : Rg) : Rg := ofBounds (max r.1 q.1) (min r.2 q.2)
def rangeLo (k : Nat) : Rg := if 5 ≤ k && k ≤ 8 then (5, k) else FREE
def rangeHi (k : Nat) : Rg := if 5 ≤ k && k ≤ 8 then (k + 1, 9) else FREE
def splitRange (k : Nat) (lo : Bool) (r : Rg) : Rg := meet (if lo then rangeLo k else rangeHi k) r
def goodRsplit (k : Nat) (r : Rg) : Bool := r.1 ≤ k && k < r.2
def freeP (n : Nat) : Part := Array.replicate n ⟨0, #[FREE, FREE]⟩
def hat (sp : SP) : Rg := if sp.kind == 0 then sp.r[1]! else sp.r[0]!
def nfans (kind : Nat) : Nat := if kind == 6 then 1 else if kind == 7 then 2 else 3
def fanSlot (loc : String) : Nat := if loc == "fan1" then 0 else if loc == "fan2" then 1 else 2

def goodSplit (loc : String) (j k : Nat) (p : Part) : Bool :=
  if j ≥ p.size then false else
  let sp := p[j]!
  if loc == "spoke" then sp.kind == 0 && goodRsplit k sp.r[0]!
  else if loc == "hat" then goodRsplit k (hat sp)
  else
    let f := fanSlot loc
    if sp.kind == 0 then
      let need : List Rg := if f == 0 then [(6, 6), (7, 7), (8, 8)] else if f == 1 then [(7, 7), (8, 8)] else [(8, 8)]
      need.contains sp.r[0]! && goodRsplit k FREE
    else f < nfans sp.kind && goodRsplit k sp.r[1 + f]!

def splitPart (loc : String) (j k : Nat) (lo : Bool) (p : Part) : Part :=
  if j ≥ p.size then p else
  let sp := p[j]!
  let nsp? : Option SP :=
    if loc == "spoke" then
      if sp.kind != 0 then none else some ⟨0, #[splitRange k lo sp.r[0]!, sp.r[1]!]⟩
    else if loc == "hat" then
      if sp.kind == 0 then some ⟨0, #[sp.r[0]!, splitRange k lo sp.r[1]!]⟩
      else some ⟨sp.kind, sp.r.set! 0 (splitRange k lo sp.r[0]!)⟩
    else
      let f := fanSlot loc
      if sp.kind == 0 then
        let kind := if sp.r[0]! == (6, 6) then 6 else if sp.r[0]! == (7, 7) then 7 else if sp.r[0]! == (8, 8) then 8 else 0
        if kind == 0 || f ≥ nfans kind then none else
          let fans := (Array.replicate (nfans kind) FREE).set! f (splitRange k lo FREE)
          some ⟨kind, #[sp.r[1]!] ++ fans⟩
      else if f ≥ nfans sp.kind then none
      else some ⟨sp.kind, sp.r.set! (1 + f) (splitRange k lo sp.r[1 + f]!)⟩
  match nsp? with
  | none => p
  | some nsp => p.set! j nsp

def lit (p : Part) : String := Id.run do
  let mut s := "Part.nil"
  for sp in p.reverse do
    let names := " ".intercalate (sp.r.toList.map fun r => "." ++ rname r)
    let ctor := if sp.kind == 0 then "Part.cons" else s!"Part.cons{sp.kind}"
    s := s!"({ctor} {names} {s})"
  return s

def parseLit (s : String) : Part := Id.run do
  let toks := ((s.replace "(" " ").replace ")" " ").splitOn " " |>.filter (· ≠ "") |>.toArray
  let mut out : Part := #[]; let mut i := 0
  while i < toks.size && toks[i]! != "Part.nil" do
    let ctor := toks[i]!
    let (kind, n) := if ctor == "Part.cons" then (0, 2) else if ctor == "Part.cons6" then (6, 2)
      else if ctor == "Part.cons7" then (7, 3) else (8, 4)
    let rs := (toks.extract (i + 1) (i + 1 + n)).map fun t =>
      let d := (t.drop 3).toString   -- ".prAB"
      ((d.get 0).toNat - 48, (d.get ⟨1⟩).toNat - 48)
    out := out.push ⟨kind, rs⟩
    i := i + 1 + n
  return out

/-! ### present_tree.py (RSST form) -/
inductive Term where
  | sim (rot : Nat) (mirror : Bool) (ref : String)
  | hub (items : Array (Int × Int × Int))
  | red
deriving Inhabited

structure Case where
  loc : String
  idx : Nat
  k : Nat
  lo : Bool
  label : Option String
  child : Nat          -- block id
  src : Nat
deriving Inhabited

structure Block where
  cases : Array Nat    -- case ids
  term : Term
deriving Inhabited

structure Tree where
  deg : Nat
  blocks : Array Block
  cases : Array Case
  root : Nat

def rsstLoc (n deg : Nat) : String × Nat :=
  let j := (n - 1) / deg; let i := (n - 1) % deg + 1
  let loc := #["spoke", "hat", "fan1", "fan2", "fan3"][j]!
  if loc == "hat" then (loc, i % deg + 1) else (loc, i)

def parseInts (s : String) : Array Int :=
  ((s.splitOn " ").filter (· ≠ "")).toArray.map fun t => t.toInt!

/-- "(a,b,c) (d,e,f)" -> triples -/
def parseTriples (s : String) : Array (Int × Int × Int) := Id.run do
  let mut out := #[]
  for t in s.splitOn "(" do
    match (t.takeWhile (· != ')')).toString.splitOn "," with
    | [a, b, c] => out := out.push (a.trim.toInt!, b.trim.toInt!, c.trim.toInt!)
    | _ => pure ()
  return out

def parseRsst (txt : String) : Except String Tree := do
  let lines := (txt.splitOn "\n").toArray
  let deg := ((lines[0]!.drop "Degree ".length).takeWhile Char.isDigit).toString.toNat!
  let mut rows : Array (Nat × Nat × String) := #[]
  for n in [1:lines.size] do
    let s := lines[n]!.trim
    if s.isEmpty || s.startsWith "Q.E.D" then continue
    let lv := ((s.drop 1).takeWhile Char.isDigit).toString
    let rest := (((s.drop 1).dropWhile Char.isDigit).toString).trim
    rows := rows.push (lv.toNat!, n + 1, rest)
  -- iterative block parser
  let mut blocks : Array Block := #[]
  let mut cases : Array Case := #[]
  let mut pos := 0
  -- stack of (block id, level); a block is open until its terminal
  blocks := blocks.push ⟨#[], .red⟩
  let mut stack : Array (Nat × Nat) := #[(0, 0)]
  while !stack.isEmpty do
    let (bid, lev) := stack.back!
    if pos ≥ rows.size then throw "unexpected end"
    let (l, ln, st) := rows[pos]!
    if l != lev then throw s!"level mismatch at line {ln}"
    pos := pos + 1
    let op := st.get 0
    let args := (st.drop 1).toString
    if op == 'C' then
      let v := parseInts args
      let (n, m) := (v[0]!.toNat, v[1]!)
      let (loc, idx) := rsstLoc n deg
      let (k, lo) := if m > 0 then ((m - 1).toNat, false) else ((-m).toNat, true)
      let cid := cases.size; let nb := blocks.size
      cases := cases.push ⟨loc, idx, k, lo, some (toString ln), nb, ln⟩
      blocks := blocks.push ⟨#[], .red⟩
      blocks := blocks.modify bid fun b => { b with cases := b.cases.push cid }
      stack := stack.push (nb, lev + 1)
    else
      let t : Term ← if op == 'S' then
          let v := parseInts args
          pure (.sim v[0]!.toNat (v[1]! == 1) (toString v[3]!))
        else if op == 'R' then pure .red
        else if op == 'H' then pure (.hub (parseTriples args))
        else throw s!"bad line {ln}"
      blocks := blocks.modify bid fun b => { b with term := t }
      stack := stack.pop
  if pos != rows.size then throw "trailing rows"
  -- relabel: a Case's label = the src of the next Case of the same block
  for b in blocks do
    for i in [0:b.cases.size] do
      let lab := if i + 1 < b.cases.size then some (toString cases[b.cases[i+1]!]!.src) else none
      cases := cases.modify b.cases[i]! fun c => { c with label := lab }
  return ⟨deg, blocks, cases, 0⟩

/-! ### emit_lean.py -/
def OPT : String := "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 1000000 in\n" ++
  "-- Every side condition is a kernel computation over one of the parts above.\n"
def header (src : String) (n : Nat) : String :=
  s!"/-!\nGenerated by GenPresent from {src}, in the format\n" ++
  s!"of corun1024/4ct's presentation modules (translated from `present{n}.v` of\n" ++
  "the Coq proof by G. Gonthier and B. Werner, rocq-community/fourcolor).\n-/\n"

structure Em where
  n : Nat
  T : Tree
  budget : Nat
  chkPer : Nat
  parts : Std.HashMap String String := {}
  partOrder : Array (String × String) := #[]
  thms : Array (String × String) := #[]
  chks : Array String := #[]
  ctr : Nat := 0
  refine : Std.HashMap String (String × Nat × Nat) := {}
  top : String := ""

abbrev EM := StateM Em

def pname (p : Part) (kind := "p") : EM String := do
  let l := lit p
  let s ← get
  match s.parts[l]? with
  | some nm => return nm
  | none =>
    let c := s.ctr + 1
    let nm := s!"{kind}{s.n}_{c}"
    set { s with ctr := c, parts := s.parts.insert l nm, partOrder := s.partOrder.push (nm, l) }
    return nm

def num (b : Int) : String := if b < 0 then s!"({b})" else toString b

def hubRows (items : Array (Int × Int × Int)) : Array String :=
  items.map (fun (i, j, b) => if i == j then s!"Hubcap.one {i - 1} {num b} <|" else s!"Hubcap.two {i - 1} {j - 1} {num b} <|")
    |>.push "Hubcap.nil"

def checkText (n fid : Nat) (pn : String) (items : Array (Int × Int × Int)) : String := Id.run do
  let mut out : Array String := #[]; let mut cs : Array String := #[]
  let mut t := 0
  for (i, j, b) in items do
    t := t + 1
    let c := s!"c{n}_{fid}_{t}"
    cs := cs.push c
    let stmt := if i == j then s!"    checkDbound2 theRedpart rf{n}\n      (hubcapRot {n} {i - 1} {pn}) {num b} = true"
      else s!"    check2Dbound2 theRedpart rf{n}\n      (hubcapRot {n} {i - 1} {pn}) (hubSubn {n} {j - 1} {i - 1}) {num b}\n      = true"
    out := out.push s!"{OPT}theorem {c} :\n{stmt} := by\n  decide +kernel\n"
  let rows := hubRows items
  let hc := "\n".intercalate ((rows.zipIdx.map fun (row, r) => "    " ++ (if r == 0 then "(" else " ") ++ row).toList)
  out := out.push s!"{OPT}theorem f{n}_{fid} :\n    hubcapFit theRedpart rf{n} {pn}\n{hc}) = true := by\n  simp [hubcapFit, {", ".intercalate cs.toList}]\n"
  return "\n".intercalate out.toList

def spaces (k : Nat) : String := String.ofList (List.replicate k ' ')

def bullet (lines : Array String) (indent : Nat) : Array String :=
  let first := lines[0]!
  #[spaces indent ++ "· " ++ (first.drop (indent + 2)).toString] ++ lines.extract 1 lines.size

partial def hubLeaf (p : Part) (items : Array (Int × Int × Int)) (indent : Nat) : EM (Array String) := do
  let s ← get
  let pad := spaces indent
  match s.refine[lit p]? with
  | some (loc, j, k) =>
    let pl := splitPart loc j k true p; let pr := splitPart loc j k false p
    let a ← hubLeaf pl items (indent + 2)
    let b ← hubLeaf pr items indent
    return #[s!"{pad}refine succeed_by_split .{loc} {j} {k} true (by decide +kernel) ?_ ?_"] ++ bullet a indent ++
      #[s!"{pad}intro _"] ++ b
  | none =>
    let nm ← pname p
    let s ← get
    let fid := s.chks.size + 1
    set { s with chks := s.chks.push (checkText s.n fid nm items) }
    let rows := hubRows items
    let hc := "\n".intercalate ((rows.zipIdx.map fun (row, r) => pad ++ (if r == 0 then "  (" else "   ") ++ row).toList)
    return #[s!"{pad}exact succeed_by_hubcap{s.n} hred", hc ++ ")",
      s!"{pad}  rfl (by decide +kernel) (by decide +kernel) f{s.n}_{fid}"]

partial def size (T : Tree) (bid i : Nat) : Nat :=
  let b := T.blocks[bid]!
  if i == b.cases.size then 1 else 1 + size T T.cases[b.cases[i]!]!.child 0 + size T bid (i + 1)

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat ≥ 0x80 && (c.toNat ≥ 0x2080 && c.toNat ≤ 0x2089)

/-- Python `re.search(r"\b" + w + r"\b", text)` for an ASCII identifier `w` -/
def hasWord (text w : String) : Bool := Id.run do
  let parts := text.splitOn w
  if parts.length < 2 then return false
  let arr := parts.toArray
  for i in [0:arr.size - 1] do
    let before := arr[i]!; let after := arr[i+1]!
    let okB := before.isEmpty || !isWordChar (before.back)
    let okA := after.isEmpty || !isWordChar (after.get 0)
    if okB && okA then return true
  return false

def sanitize (s : String) : String := String.ofList (s.toList.map fun c => if c.isAlphanum && c.toNat < 128 then c else '_')

mutual
partial def emitSuffix (bid i : Nat) (p0 p : Part) (labels : Array (String × String × Part)) (indent : Nat)
    (top : Bool := false) : EM (Array String) := do
  let s ← get
  let T := s.T; let n := s.n
  let pad := spaces indent
  if !top && size T bid i > s.budget then
    return #[pad ++ (← makeTheorem bid i p0 p labels)]
  let b := T.blocks[bid]!
  if i == b.cases.size then
    match b.term with
    | .red => return #[s!"{pad}exact succeed_by_reducibility hred (by decide +kernel)"]
    | .hub items => return (← hubLeaf p items indent)
    | .sim rot mir ref =>
      let lab := match labels.find? (·.1 == ref) with | some (_, h, _) => h | none => "?"
      return #[s!"{pad}exact succeed_by_similarity {rot} {if mir then "true" else "false"} {lab}",
        s!"{pad}  (by decide +kernel) (by decide +kernel) (by decide +kernel)"]
  let c := T.cases[b.cases[i]!]!
  let j := c.idx - 1
  let pl := splitPart c.loc j c.k c.lo p
  let pr := splitPart c.loc j c.k (!c.lo) p
  let p0l := if goodSplit c.loc j c.k p0 then splitPart c.loc j c.k c.lo p0 else pl
  let mut lines := #[s!"{pad}refine succeed_by_split .{c.loc} {j} {c.k} {if c.lo then "true" else "false"} (by decide +kernel) ?_ ?_"]
  lines := lines ++ bullet (← emitSuffix c.child 0 p0l pl labels (indent + 2)) indent
  let mut labels := labels
  match c.label with
  | some lab =>
    let hname := s!"L{labels.size}_{sanitize lab}"
    match labels.findIdx? (·.1 == lab) with
    | some k => labels := labels.set! k (lab, hname, p0l)
    | none => labels := labels.push (lab, hname, p0l)
    lines := lines.push s!"{pad}intro {hname}"
  | none => lines := lines.push s!"{pad}intro _"
  return lines ++ (← emitSuffix bid (i + 1) p0 pr labels indent)

partial def makeTheorem (bid i : Nat) (p0 p : Part) (labels : Array (String × String × Part)) : EM String := do
  let body ← emitSuffix bid i p0 p labels 2 true
  let text := "\n".intercalate body.toList
  let used := labels.filter fun (_, h, _) => hasWord text h
  let s ← get
  let name := s!"s{s.n}_step{s.thms.size + 1}"
  let mut args := ""
  for (_, h, q) in used do args := args ++ s!"\n    ({h} : Successful {← pname q "q"})"
  let a ← pname p0; let b ← pname p
  let stmt := s!"{OPT}theorem {name} (hred : RedpartSound theRedpart){args} :\n    SucceedsIn {a} {b} := by\n{text}\n"
  modify fun s => { s with thms := s.thms.push (name, stmt) }
  return s!"exact {name} hred" ++ String.join (used.toList.map fun (_, h, _) => s!" {h}")
end

/-- the port's hubcap refinements (Present<n>Hub*.lean), keyed by part literal -/
def portRefinements (n : Nat) (defsTxt : String) (hubTxts : Array String) : Std.HashMap String (String × Nat × Nat) := Id.run do
  let pre := s!"def p{n}_"; let pre2 := s!"def q{n}_"
  let mut names : Std.HashMap String String := {}
  for ln in defsTxt.splitOn "\n" do
    if ln.startsWith pre || ln.startsWith pre2 then
      match ln.splitOn " : Part := " with
      | [a, b] => names := names.insert (a.drop 4).toString (lit (parseLit b))
      | _ => pure ()
  let mut ref := {}
  let key := "SucceedsIn p₀ "
  for txt in hubTxts do
    for seg in (txt.splitOn key).drop 1 do
      let nm := (seg.takeWhile (fun c => c.isAlphanum || c == '_')).toString
      let rest := (seg.drop nm.length).toString
      let pfx := " := by\n  refine succeed_by_split ."
      if rest.startsWith pfx then
        let r := (rest.drop pfx.length).toString
        match (r.splitOn " ").take 4 with
        | [loc, j, k, "true"] => if let some l := names[nm]? then ref := ref.insert l (loc, j.toNat!, k.toNat!)
        | _ => pure ()
  return ref

/-- all modules (name, text) of degree n -/
def emitAll (presentTxt srcName : String) (defsTxt : String) (hubTxts : Array String) (refineTsv : String)
    (chk : Nat) (budget : Nat := 12) (quiz : String := "TheQuizTree") : Except String (Array (String × String)) := do
  let T ← parseRsst presentTxt
  let n := T.deg
  let mut ref := portRefinements n defsTxt hubTxts
  for ln in refineTsv.splitOn "\n" do
    if ln.trim.isEmpty || ln.startsWith "#" then continue
    match ln.splitOn "\t" with
    | [l, loc, j, k] => ref := ref.insert (lit (parseLit l)) (loc, j.toNat!, k.toNat!)
    | _ => throw s!"bad refine line {ln}"
  let st0 : Em := { n, T, budget, chkPer := chk, refine := ref }
  let (topTxt, s) := (makeTheorem T.root 0 (freeP n) (freeP n) #[]).run st0
  let hdr := header srcName n
  let tail := match defsTxt.splitOn s!"def src{n} " with
    | [_, b] => s!"def src{n} " ++ b
    | _ => "end FourColor"
  let defs := "\n".intercalate (s.partOrder.toList.map fun (nm, l) => s!"def {nm} : Part := {l}")
  let mut out : Array (String × String) := #[]
  out := out.push (s!"Present{n}Defs", s!"import FourColor.Present\nimport FourColor.{quiz}\n\n{hdr}\nnamespace FourColor\n\n{defs}\n{tail}\n")
  let nchk := (s.chks.size + chk - 1) / chk
  let mut files : Array String := #[]
  for m in [0:nchk] do
    let grp := s.chks.extract (m * chk) ((m + 1) * chk)
    let fn := s!"Present{n}Chk{m + 1}"
    files := files.push fn
    out := out.push (fn, s!"import FourColor.Present{n}Defs\nimport FourColor.{quiz}\n\n{hdr}\nset_option Elab.async false\n\nnamespace FourColor\n\n" ++
      "\n".intercalate grp.toList ++ "\nend FourColor\n")
  let mut prev : Array String := if files.isEmpty then #[s!"FourColor.Present{n}Defs"] else files.map ("FourColor." ++ ·)
  let per := 150
  let nstep := max 1 ((s.thms.size + per - 1) / per)
  for m in [0:nstep] do
    let grp := s.thms.extract (m * per) ((m + 1) * per)
    let fn := s!"Present{n}Step{m + 1}"
    let imps := "\n".intercalate (prev.toList.map ("import " ++ ·))
    out := out.push (fn, s!"{imps}\nimport FourColor.{quiz}\n\n{hdr}\nnamespace FourColor\n\n" ++
      "\n".intercalate (grp.toList.map (·.2)) ++ "\nend FourColor\n")
    prev := #[s!"FourColor.{fn}"]
  out := out.push (s!"Present{n}", s!"import {prev[0]!}\n\n{hdr}\nnamespace FourColor\n\n{OPT}" ++
    s!"/-- No hub of a minimal counter-example has arity {n}. -/\n" ++
    s!"theorem exclude{n} : ExcludedArity (RedpartSound theRedpart) {n} := by\n" ++
    s!"  apply exclude_arity\n  intro hred\n  {topTxt}\n\nend FourColor\n")
  return out

end GenPresent
