import Std.Data.HashMap
/-! Gen558: Lean ports of the static-558 pipeline text tools (fix_present.py, ...). Import only Lean core. -/
namespace Gen558

private def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

/-- Python str.split(): whitespace-separated words -/
def words (s : String) : List String := Id.run do
  let mut out : Array String := #[]; let mut cur : List Char := []
  for c in s.toList do
    if isWs c || c == '\n' then
      if !cur.isEmpty then out := out.push (String.ofList cur.reverse); cur := []
    else cur := c :: cur
  if !cur.isEmpty then out := out.push (String.ofList cur.reverse)
  return out.toList

/-- leading run of chars satisfying p: (run, rest) -/
private def takeW (p : Char → Bool) (s : List Char) : List Char × List Char :=
  (s.takeWhile p, s.dropWhile p)

/-- parse `-?\d+` at the head: (text, rest) -/
private def int? (s : List Char) : Option (List Char × List Char) :=
  let (sg, s1) := match s with | '-' :: r => (['-'], r) | _ => ([], s)
  let (d, r) := takeW Char.isDigit s1
  if d.isEmpty then none else some (sg ++ d, r)

/-- fix_present.py: apply discharge_fix patches (PATCH line n + n lines "rel text") to an RSST present file -/
def fixPresent (present patchTxt : String) : Except String String := do
  -- patches
  let pl := (patchTxt.splitOn "\n").toArray
  let mut patches : Std.HashMap Nat (Array (Int × String)) := {}
  let mut i := 0
  while i < pl.size do
    let t := words pl[i]!
    match t with
    | [] => i := i + 1
    | "PATCH" :: a :: b :: _ =>
      let ln := a.toNat!; let n := b.toNat!
      let mut body := #[]
      for j in [0:n] do
        let l := pl[i + 1 + j]!
        match l.splitOn " " with
        | r :: rest => body := body.push (r.toInt!, " ".intercalate rest)
        | [] => throw s!"bad body line {l}"
      patches := patches.insert ln body; i := i + n + 1
    | "UNSOLVED" :: _ => i := i + 1
    | _ => throw s!"bad patch line: {pl[i]!}"
  -- apply
  let mut lines := (present.splitOn "\n").toArray
  if lines.size > 0 && lines.back! == "" then lines := lines.pop
  let mut out : Array String := #[]
  let mut newno : Array Nat := #[0]   -- newno[k] for 1-based k
  for k in [1:lines.size + 1] do
    let line := lines[k - 1]!
    newno := newno.push (out.size + 1)
    match patches[k]? with
    | some body =>
      let (_, r0) := takeW isWs line.toList
      let lev ← match r0 with
        | 'L' :: r1 =>
          let (d, r2) := takeW Char.isDigit r1
          let (w, r3) := takeW isWs r2
          if d.isEmpty || w.isEmpty then throw s!"patched line {k} is not an R or H line" else
          match r3 with
          | 'R' :: _ | 'H' :: _ => pure (String.ofList d).toNat!
          | _ => throw s!"patched line {k} is not an R or H line"
        | _ => throw s!"patched line {k} is not an R or H line"
      for (rel, text) in body do
        let l : Int := lev + rel
        out := out.push (String.join (List.replicate l.toNat "  ") ++ s!"L{l} {text}")
    | none => out := out.push line
  -- S lines: renumber the referenced condition line
  for idx in [0:out.size] do
    let cs := out[idx]!.toList
    let (w0, r0) := takeW isWs cs
    match r0 with
    | 'L' :: r1 =>
      let (d, r2) := takeW Char.isDigit r1
      let (w1, r3) := takeW isWs r2
      match r3 with
      | 'S' :: r4 =>
        let (w2, r5) := takeW isWs r4
        if d.isEmpty || w1.isEmpty || w2.isEmpty then continue
        let pre := w0 ++ ['L'] ++ d ++ w1 ++ ['S'] ++ w2
        let some (a, s1) := int? r5 | continue
        let (x1, s1) := takeW isWs s1
        if x1.isEmpty then continue
        let some (b, s2) := int? s1 | continue
        let (x2, s2) := takeW isWs s2
        if x2.isEmpty then continue
        let some (c, s3) := int? s2 | continue
        let (x3, s3) := takeW isWs s3
        if x3.isEmpty then continue
        let some (rf, s4) := int? s3 | continue
        let ref := (String.ofList rf).toInt!
        let nn := if ref ≥ 1 && ref.toNat < newno.size then newno[ref.toNat]! else 0
        if !(ref ≥ 1 && ref.toNat < newno.size) then throw s!"S line {idx} refers to line {ref}"
        out := out.set! idx (String.ofList pre ++ s!"{String.ofList a} {String.ofList b} {String.ofList c} {nn}" ++ String.ofList s4)
      | _ => pure ()
    | _ => pure ()
  return "\n".intercalate out.toList ++ "\n"

end Gen558

namespace Gen558

private def lines (s : String) : Array String := (s.splitOn "\n").toArray
private def unlines (a : Array String) : String := "\n".intercalate a.toList

/-- `def (src|tgt)(\d+) : List Part :=` at line start: the key `src7` etc. -/
private def ruleKey? (l : String) : Option String :=
  let k := if l.startsWith "def src" then some "src" else if l.startsWith "def tgt" then some "tgt" else none
  match k with
  | none => none
  | some k =>
    let r := (l.drop 7).toString
    let d := r.takeWhile Char.isDigit
    if d.isEmpty then none
    else if (r.drop d.length).toString.startsWith " : List Part :=" then some (k ++ d.toString) else none

/-- fill_defs.py (hubs 7-11, `fork := true`) and the stage-D inline filler for re-emitted hubs 5/6 (`fork := false`) -/
def fillDefs (defs : String) (rules : Std.HashMap String String) (fork : Bool := true) : Except String String := do
  let mut out : Array String := #[]
  for l in lines defs do
    if let some k := ruleKey? l then
      if !(out.size > 0 && out.back!.startsWith "set_option maxRecDepth") then out := out.push "set_option maxRecDepth 100000 in"
      match rules[k]? with
      | some r => out := out.push r
      | none => throw s!"no rule line {k}"
      continue
    if fork && l.startsWith "/-- Any `DruleFork`" && !(out.size > 0 && out.back!.startsWith "set_option maxRecDepth") then
      out := out.push "set_option maxRecDepth 100000 in"
    out := out.push l
  return unlines out

/-- PrintRules output lines `def src7 : List Part := ...` keyed by `src7` -/
def rulesMap (txt : String) : Std.HashMap String String := Id.run do
  let mut m := {}
  for l in lines txt do
    if l.startsWith "def " then
      if let some k := (words l)[1]? then m := m.insert k l
  return m

/-- `DruleChunks.lean`: `slackDrules` as the append of its `K` chunks of `L` rules (DEFS_SPLIT). -/
def druleChunksText (L K : Nat) : String :=
  let cat := " ++ (".intercalate ((List.range K).map fun i => s!"slackChunk {L} {i}") ++ "".pushn ')' (K - 1)
  s!"import FourColor.DruleSplit\n\nnamespace FourColor\n\nset_option maxRecDepth 100000 in\n" ++
  s!"/-- `slackDrules` as its chunks of {L} rules. -/\ntheorem slack_chunks : slackDrules = {cat} := by decide +kernel\n\nend FourColor\n"

/-- DEFS_SPLIT: the rule fork of hub `n` checked chunk by chunk.  `R` holds the chunk literals printed by
PrintDrules (`src<n>_h`, `src<n>_c<i>`, ... and `dchunkL`, `dchunkK`).  Returns the new Defs text and the chunk
modules `Present<n>DefsS<tag>`, each proving `pick (symmetrizeDrules chunk) = literal` by one small kernel check. -/
def splitDruleDefs (dt : String) (R : Std.HashMap String String) (n : Nat) : Except String (String × Array (String × String)) := do
  let num := fun (k : String) => do
    let some l := R.get? k | throw s!"no {k}"
    pure ((l.splitOn ":= ").getLast!.trimAscii.toString.toNat!)
  let L ← num "dchunkL"; let K ← num "dchunkK"
  let tags := #["h"] ++ (Array.range K).map (s!"c{·}")
  let mut mods : Array (String × String) := #[]
  for t in tags do
    let arg := if t == "h" then "headDrules" else s!"(slackChunk {L} {(t.drop 1).toString})"
    let some ls := R.get? s!"src{n}_{t}" | throw s!"no src{n}_{t}"
    let some lt := R.get? s!"tgt{n}_{t}" | throw s!"no tgt{n}_{t}"
    mods := mods.push (s!"Present{n}DefsS{t}", "import FourColor.DruleSplit\n\nnamespace FourColor\n\nset_option maxRecDepth 100000 in\n" ++
      ls ++ "\nset_option maxRecDepth 100000 in\n" ++ lt ++ "\n\nset_option maxRecDepth 100000 in\n" ++
      s!"theorem src{n}_{t}_eq : pickSourceDrules {n} (symmetrizeDrules {arg}) = src{n}_{t} := by decide +kernel\n" ++
      "set_option maxRecDepth 100000 in\n" ++
      s!"theorem tgt{n}_{t}_eq : pickTargetDrules Part.conversePart {n} (symmetrizeDrules {arg}) = tgt{n}_{t} := by decide +kernel\n\nend FourColor\n")
  let cat := fun (f : String) => " ++ (".intercalate (tags.toList.map fun t => s!"{f}{n}_{t}") ++ "".pushn ')' (tags.size - 1)
  let eqs := fun (f : String) => ", ".intercalate (tags.toList.map fun t => s!"{f}{n}_{t}_eq")
  let proofs := s!"\ntheorem src{n}_eq : src{n} = pickSourceDrules {n} theDrules := by\n  unfold theDrules; rw [baseDrules_eq, slack_chunks]\n" ++
    s!"  simp only [src{n}, symmetrizeDrules_append, pickSourceDrules_append, {eqs "src"}]\n\n" ++
    s!"theorem tgt{n}_eq : tgt{n} = pickTargetDrules Part.conversePart {n} theDrules := by\n  unfold theDrules; rw [baseDrules_eq, slack_chunks]\n" ++
    s!"  simp only [tgt{n}, symmetrizeDrules_append, pickTargetDrules_append, {eqs "tgt"}]\n"
  let L0 := lines dt
  let mut out : Array String := #[]
  let mut seen := (false, false, false, false)
  for l in L0 do
    if l == "import FourColor.Present" && !seen.1 then
      out := out.push l |>.push "import FourColor.DruleChunks"
      for (m, _) in mods do out := out.push s!"import FourColor.{m}"
      seen := (true, seen.2.1, seen.2.2.1, seen.2.2.2)
    else if l.startsWith s!"def src{n} : List Part := " then
      out := out.push s!"def src{n} : List Part := {cat "src"}"; seen := (seen.1, true, seen.2.2.1, seen.2.2.2)
    else if l.startsWith s!"def tgt{n} : List Part := " then
      out := out.push s!"def tgt{n} : List Part := {cat "tgt"}" |>.push proofs; seen := (seen.1, seen.2.1, true, seen.2.2.2)
    else if l == s!"  ⟨src{n}, tgt{n}, by decide +kernel, by decide +kernel⟩" then
      out := out.push s!"  ⟨src{n}, tgt{n}, src{n}_eq, tgt{n}_eq⟩"; seen := (seen.1, seen.2.1, seen.2.2.1, true)
    else out := out.push l
  unless seen.1 && seen.2.1 && seen.2.2.1 && seen.2.2.2 do throw s!"splitDruleDefs {n}: pattern missing"
  return (unlines out, mods)

/-- split_defs.py: literal part defs `def p<n>_k / q<n>_k : Part := ` into Present<n>Parts<j> modules of `chunk` defs -/
def splitDefs (defs : String) (n : Nat) (chunk : Nat := 4000) : Except String (String × Array (String × String)) := do
  let isPart := fun (l : String) =>
    (l.startsWith s!"def p{n}_" || l.startsWith s!"def q{n}_") &&
      (let r := (l.drop s!"def p{n}_".length).toString
       let d := r.takeWhile Char.isDigit
       !d.isEmpty && (r.drop d.length).toString.startsWith " : Part := ")
  let ls := lines defs
  let ds := ls.filter isPart
  let mut rest := ls.filter (!isPart ·)
  for l in ds do
    let t := l.trimRight
    unless t.endsWith ")" || t.endsWith "nil" do throw s!"multi-line part def {l}"
  let mut mods : Array (String × String) := #[]
  let mut j := 0
  while j < ds.size do
    let m := s!"Present{n}Parts{j / chunk + 1}"
    let body := #["import FourColor.Part", "", s!"/-! Literal parts of the hub-{n} presentation (split from Present{n}Defs by split_defs.py). -/", "",
      "namespace FourColor", ""] ++ ds.extract j (j + chunk) ++ #["", "end FourColor", ""]
    mods := mods.push (m, unlines body)
    j := j + chunk
  let some impEnd := (List.range rest.size).reverse.find? (fun i => rest[i]!.startsWith "import ") | throw "no import"
  rest := rest.extract 0 (impEnd + 1) ++ mods.map (fun (m, _) => s!"import FourColor.{m}") ++ rest.extract (impEnd + 1) rest.size
  return (unlines rest, mods)

/-- stage D perl: one `maxHeartbeats 0` before the first DruleFork-uniqueness doc comment -/
def druleForkHB (s : String) : String :=
  if (s.splitOn "maxHeartbeats 0 in\n/-- Any `DruleFork`").length > 1 then s else
  let key := "/-- Any `DruleFork` for this arity"
  match s.splitOn key with
  | [] | [_] => s
  | a :: rest =>
    let opt := "set_option maxRecDepth 100000 in\n"
    let a := if a.endsWith opt then a.dropRight opt.length else a
    a ++ "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n" ++ key ++ key.intercalate rest

end Gen558

namespace Gen558

private def isWordC (c : Char) : Bool := c.isAlphanum || c == '_'

/-- position of `pat` in `s` at or after byte `i` (String.Pos as Nat byte offsets over an ASCII-safe search) -/
private partial def findFrom (s pat : String) (i : Nat) : Option Nat :=
  let sb := s.toUTF8; let pb := pat.toUTF8
  let rec go (k : Nat) : Option Nat :=
    if k + pb.size > sb.size then none
    else if (List.range pb.size).all (fun t => sb[k + t]! == pb[t]!) then some k else go (k + 1)
  go i

private def sub (b : ByteArray) (a c : Nat) : String := String.fromUTF8! (b.extract a c)

/-- patch_chk.py on one Present<n>Chk module -/
def patchChk (s : String) (n : Nat) : Except String String := do
  if (s.splitOn "FourColor.FastHub.Rules").length > 1 then return s
  let imp := s!"import FourColor.Present{n}Defs\n"
  let s := match s.splitOn imp with
    | a :: rest => if rest.isEmpty then s else a ++ imp ++ s!"import FourColor.FastHub.Rules{n}\n" ++ imp.intercalate rest
    | [] => s
  let b := s.toUTF8
  let mut out := ""; let mut pos := 0; let mut cnt := 0; let mut tot := 0
  let mut i := 0
  while true do
    match findFrom s "theorem c" i with
    | none => break
    | some t =>
      -- name \S+ then " :\n    " then check kind + " "
      let mut e := t + 9
      while e < b.size && b[e]! != ' '.toUInt8 && b[e]! != '\n'.toUInt8 && b[e]! != '\t'.toUInt8 do e := e + 1
      let hdr := " :\n    "
      let rest := sub b e (min b.size (e + 40))
      let kind := if rest.startsWith (hdr ++ "check2Dbound2 ") then some "fast2"
        else if rest.startsWith (hdr ++ "checkDbound2 ") then some "fast1" else none
      if e == t + 9 then i := t + 1; continue  -- \S+ needs one char
      match kind with
      | none => i := t + 1
      | some w =>
        tot := tot + 1
        let st := e + hdr.length
        let tail := "= true := by\n  decide +kernel"
        match findFrom s tail st, findFrom s ":" st with
        | some q, c =>
          if c.getD b.size < q then i := t + 1 else
          out := out ++ sub b pos (q + 6) ++ s!" :=\n  {w}_{n} (by decide +kernel)"
          pos := q + tail.length; cnt := cnt + 1; i := pos
        | none, _ => i := t + 1
  out := out ++ sub b pos b.size
  if cnt != tot then throw s!"replaced {cnt} of {tot}"
  return out

/-- dedupe_chk.py on one module: a repeated check statement is proved by the earlier theorem -/
def dedupeChk (s : String) : String := Id.run do
  let b := s.toUTF8
  let mut seen : Std.HashMap String String := {}
  let mut out := ""; let mut pos := 0; let mut i := 0
  let endPat := "= true :=\n"
  while true do
    match findFrom s "theorem " i with
    | none => break
    | some t =>
      -- (\w+) :\s*\n
      let mut e := t + 8
      while e < b.size && isWordC (Char.ofNat b[e]!.toNat) do e := e + 1
      if e == t + 8 || sub b e (min b.size (e + 2)) != " :" then i := t + 1; continue
      let mut w := e + 2
      let mut lastNl := none
      while w < b.size && (b[w]! == ' '.toUInt8 || b[w]! == '\t'.toUInt8 || b[w]! == '\n'.toUInt8 || b[w]! == '\r'.toUInt8) do
        if b[w]! == '\n'.toUInt8 then lastNl := some w
        w := w + 1
      -- regex \s*\n: lazy group 3 starts right after the FIRST newline that \s* backtracks to (greedy: last newline)
      match lastNl with
      | none => i := t + 1
      | some nl =>
        let g3s := nl + 1
        -- lazy (.*?) up to the first "= true :=\n" followed by "  fast[12]\w*_\d+ (by decide +kernel)"
        let mut q := g3s; let mut found := none
        while found.isNone do
          match findFrom s endPat q with
          | none => break
          | some k =>
            let a := k + endPat.length
            let r := sub b a (min b.size (a + 80))
            if r.startsWith "  fast1" || r.startsWith "  fast2" then
              let r2 := (r.drop 7).toString
              let wpart := r2.takeWhile isWordC
              -- \w*_\d+ : the word run must end in _digits
              let ws := wpart.toString
              let parts := ws.splitOn "_"
              let okNum := parts.length ≥ 2 && !(parts.getLast!).isEmpty && (parts.getLast!).all Char.isDigit
              let after := (r2.drop wpart.length).toString
              if okNum && after.startsWith " (by decide +kernel)" then
                found := some (k, a + 7 + ws.length + " (by decide +kernel)".length)
              else q := k + 1
            else q := k + 1
        match found with
        | none => i := t + 1
        | some (k, mend) =>
          let name := sub b (t + 8) e
          let key := " ".intercalate (words (sub b g3s k))
          let g1end := k + endPat.length
          match seen[key]? with
          | some prev =>
            out := out ++ sub b pos g1end ++ "  " ++ prev
          | none =>
            seen := seen.insert key name
            out := out ++ sub b pos mend
          pos := mend; i := mend
  return out ++ sub b pos b.size

end Gen558

namespace Gen558

/-- certgen/fasthub/gen_rules.py module template (@N@ = arity, @BODY@ = the evaluated tables) -/
def rulesTpl : String := "import FourColor.Present@N@Defs\nimport FourColor.FastHub.Check\nimport FourColor.FastHub.RedHint\n\n/-!\nGenerated by certgen/fasthub/gen_rules.py: the discharge rules of hub arity @N@\nwith their packed codes, and the packed hubcap checks for that arity.\n-/\n\nset_option autoImplicit false\n\nnamespace FourColor\nopen FastHub\n\n@BODY@\n\nset_option maxRecDepth 100000 in\ntheorem fK@N@_ok : fK@N@.Ok @N@ := by\n  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel\n\nset_option maxRecDepth 100000 in\ntheorem ftgt@N@_map : ftgt@N@.map Prod.fst = rf@N@.target := by decide +kernel\n\nset_option maxRecDepth 100000 in\ntheorem fsrc@N@_map : fsrc@N@.map Prod.fst = rf@N@.source := by decide +kernel\n\nset_option maxRecDepth 100000 in\ntheorem ftgt@N@_ok : RulesOk @N@ ftgt@N@ := rulesOk_of @N@ ftgt@N@ (by decide +kernel)\n\nset_option maxRecDepth 100000 in\ntheorem fsrc@N@_ok : RulesOk @N@ fsrc@N@ := rulesOk_of @N@ fsrc@N@ (by decide +kernel)\n\n/-- A packed one-edge check for arity @N@. -/\ntheorem fast1_@N@ {redp : Part → Bool} {p : Part} {b : ℤ}\n    (h : fast1 @N@ fK@N@ (fun q _ => redp q) ftgt@N@ fsrc@N@ p b = true) :\n    checkDbound2 redp rf@N@ p b = true :=\n  fast1_sound rf@N@ fK@N@ fK@N@_ok (fun q _ => redp q) redp (fun _ _ h => h) ftgt@N@ fsrc@N@ ftgt@N@_map fsrc@N@_map ftgt@N@_ok fsrc@N@_ok p b h\n\n/-- A packed two-edge check for arity @N@. -/\ntheorem fast2_@N@ {redp : Part → Bool} {p : Part} {i : ℕ} {b : ℤ}\n    (h : fast2 @N@ fK@N@ (fun q _ => redp q) ftgt@N@ fsrc@N@ p i b = true) :\n    check2Dbound2 redp rf@N@ p i b = true :=\n  fast2_sound rf@N@ fK@N@ fK@N@_ok (fun q _ => redp q) redp (fun _ _ h => h) ftgt@N@ fsrc@N@ ftgt@N@_map fsrc@N@_map ftgt@N@_ok fsrc@N@_ok p i b h\n\n/-- A packed one-edge check for arity @N@, with a hint table for the reducibility test. -/\ntheorem fast1H_@N@ {p : Part} {b : ℤ} (qt : QuizTree) (H M : ℕ)\n    (h : fast1 @N@ fK@N@ (redH qt H M) ftgt@N@ fsrc@N@ p b = true) :\n    checkDbound2 (redpart qt) rf@N@ p b = true :=\n  fast1_sound rf@N@ fK@N@ fK@N@_ok (redH qt H M) (redpart qt) (fun q _ h => redH_sound qt H M q _ h)\n    ftgt@N@ fsrc@N@ ftgt@N@_map fsrc@N@_map ftgt@N@_ok fsrc@N@_ok p b h\n\n/-- A packed two-edge check for arity @N@, with a hint table for the reducibility test. -/\ntheorem fast2H_@N@ {p : Part} {i : ℕ} {b : ℤ} (qt : QuizTree) (H M : ℕ)\n    (h : fast2 @N@ fK@N@ (redH qt H M) ftgt@N@ fsrc@N@ p i b = true) :\n    check2Dbound2 (redpart qt) rf@N@ p i b = true :=\n  fast2_sound rf@N@ fK@N@ fK@N@_ok (redH qt H M) (redpart qt) (fun q _ h => redH_sound qt H M q _ h)\n    ftgt@N@ fsrc@N@ ftgt@N@_map fsrc@N@_map ftgt@N@_ok fsrc@N@_ok p i b h\n\nend FourColor\n"

/-- gen_rules.py output for arity n, then the stage-D sed (maxRecDepth before `def ftgt<n>`/`def fsrc<n>`) -/
def rulesModule (n : Nat) (body : String) : String :=
  let s := (rulesTpl.replace "@BODY@" body).replace "@N@" (toString n)
  unlines ((lines s).flatMap fun l =>
    if l.startsWith s!"def ftgt{n} : List Rule" || l.startsWith s!"def fsrc{n} : List Rule" then
      #["set_option maxRecDepth 100000 in", l] else #[l])

def ruleRows (s : String) : Nat := ((lines s).filter (·.startsWith "  (rf")).size

private def chunkHelpers : String := "theorem chunk_join' {α : Type} (S : List α) (a b c : ℕ) (h : a + b = c) :
    (S.drop a).take b ++ S.drop c = S.drop a := by
  subst h
  have e := List.take_append_drop b (S.drop a)
  rwa [List.drop_drop] at e

theorem rulesOk_app {m : ℕ} {l1 l2 : List Rule} (h1 : RulesOk m l1) (h2 : RulesOk m l2) : RulesOk m (l1 ++ l2) := by
  intro r hr
  rcases List.mem_append.1 hr with h | h
  · exact h1 r h
  · exact h2 r h
"

/-- Rewrite one table entry `(rf<n>.<fld>.getD k .nil, …)` of chunk `c` to index the chunk's suffix `s`. -/
def suffixEntry (n : Nat) (fld : String) (base : Nat) (e : String) : String :=
  let pre := s!"(rf{n}.{fld}.getD "
  if e.startsWith pre then
    let rest := (e.drop pre.length).toString
    let k := (rest.takeWhile Char.isDigit).toString
    s!"(s.getD {k.toNat! - base}" ++ (rest.drop k.length).toString
  else e

/-- chunk_rules.py: rule tables as concatenations of C-rule chunks, `_map`/`_ok` proved chunk by chunk -/
def chunkRules (src : String) (n : Nat) (C : Nat := 300) (suffix : Bool := false) : Except String String := do
  if (src.splitOn "chunk_join").length > 1 then throw "already chunked"
  let L := lines src
  let mut spans : Array (Nat × Nat × String) := #[]
  let mut mpok : Array (String × String × String) := #[]
  for (kind, fld) in [("ftgt", "target"), ("fsrc", "source")] do
    let name := s!"{kind}{n}"
    let pre := s!"def {name} : List Rule := ["
    let some i := (List.range L.size).find? (fun k => L[k]!.startsWith pre) | throw s!"no {name}"
    let mut j := i
    while !L[j]!.endsWith "]" do j := j + 1
    let body := unlines (L.extract i (j + 1))
    let inner := ((body.drop pre.length).toString.dropRight 1)
    let ents := (inner.splitOn ",\n  ").toArray
    let nch := (ents.size + C - 1) / C
    let mut d : Array String := #[]
    for c in [0:nch] do
      let es := ents.extract (c*C) (c*C + C)
      if suffix then
        let es' := es.map (suffixEntry n fld (c*C))
        d := d ++ #["set_option maxRecDepth 100000 in", s!"def {name}_{c} : List Rule := let s := rf{n}.{fld}.drop {c*C}; [" ++ ",\n  ".intercalate es'.toList ++ "]"]
      else
        d := d ++ #["set_option maxRecDepth 100000 in", s!"def {name}_{c} : List Rule := [" ++ ",\n  ".intercalate es.toList ++ "]"]
    let mut nest := s!"{name}_{nch-1}"
    for c' in [0:nch-1] do
      let c := nch - 2 - c'
      nest := s!"{name}_{c} ++ ({nest})"
    d := d.push s!"def {name} : List Rule := {nest}"
    let S := s!"rf{n}.{fld}"
    for c in [0:nch] do
      let rhs := if c < nch - 1 then s!"({S}.drop {c*C}).take {C}" else s!"{S}.drop {c*C}"
      d := d ++ #["set_option maxRecDepth 100000 in", s!"theorem {name}_m{c} : {name}_{c}.map Prod.fst = {rhs} := by decide +kernel",
        "set_option maxRecDepth 100000 in", s!"theorem {name}_o{c} : RulesOk {n} {name}_{c} := rulesOk_of {n} {name}_{c} (by decide +kernel)"]
    let rws := ", ".intercalate ((List.range (nch - 1)).reverse.map fun c => s!"chunk_join' {S} {c*C} {C} {(c+1)*C} rfl")
    let mut mp := s!"theorem {name}_map : {name}.map Prod.fst = {S} := by\n  simp only [{name}, List.map_append, " ++
      ", ".intercalate ((List.range nch).map fun c => s!"{name}_m{c}") ++ "]"
    if nch > 1 then mp := mp ++ s!"\n  rw [{rws}]"
    mp := mp ++ "\n  exact List.drop_zero"
    let mut t := s!"{name}_o{nch-1}"
    for c' in [0:nch-1] do
      let c := nch - 2 - c'
      t := s!"rulesOk_app {name}_o{c} ({t})"
    let ok := s!"theorem {name}_ok : RulesOk {n} {name} := by\n  unfold {name}\n  exact " ++ t
    spans := spans.push (i, j, unlines d)
    mpok := mpok.push (name, mp, ok)
  let spansS := spans.qsort (fun a b => a.1 < b.1)
  let mut newL : Array String := #[]; let mut k := 0
  for (i, j, d) in spansS do
    while k < i do
      if L[k]!.startsWith "set_option maxRecDepth" && k + 1 == i then k := k + 1; continue
      newL := newL.push L[k]!; k := k + 1
    if !(newL.any (fun x => (x.splitOn "chunk_join'").length > 1)) then newL := newL.push chunkHelpers
    newL := newL.push d; k := j + 1
  newL := newL ++ L.extract k L.size
  let mut txt := unlines newL
  for (name, mp, ok) in mpok do
    let fld := if name.startsWith "ftgt" then "target" else "source"
    let om := s!"set_option maxRecDepth 100000 in\ntheorem {name}_map : {name}.map Prod.fst = rf{n}.{fld} := by decide +kernel"
    let oo := s!"set_option maxRecDepth 100000 in\ntheorem {name}_ok : RulesOk {n} {name} := rulesOk_of {n} {name} (by decide +kernel)"
    unless (txt.splitOn om).length == 2 && (txt.splitOn oo).length == 2 do throw s!"{name}: _map/_ok not found once"
    txt := (txt.replace om mp).replace oo ok
  return txt

/-- stage-D perl after chunking: maxRecDepth before every `def ftgt*/fsrc* : List Rule` that lacks it -/
def recDepthDefs (s : String) : String := Id.run do
  let L := lines s
  let mut out : Array String := #[]
  for l in L do
    let isDef := (l.startsWith "def ftgt" || l.startsWith "def fsrc") &&
      (let r := (l.drop 8).toString; let w := r.takeWhile isWordC; (r.drop w.length).toString.startsWith " : List Rule")
    if isDef && !(out.size > 0 && out.back!.endsWith "in") then out := out.push "set_option maxRecDepth 100000 in"
    out := out.push l
  return unlines out

/-- l558 split_rules.py: Rules<H> -> Rules<H>T (helpers + ftgt chunks), Rules<H>S<k> (G fsrc chunks each), Rules<H> -/
def splitRules (s : String) (H : Nat) (G : Nat := 8) : Except String (Array (String × String)) := do
  let L := lines s
  let some start := (List.range L.size).find? (fun i => L[i]!.startsWith "theorem chunk_join") | throw "no chunk_join"
  let head := L.extract 0 start
  let mut blocks : Array (Array String) := #[]; let mut cur : Array String := #[]
  for l in L.extract start L.size do
    let st := l.startsWith "set_option " || l.startsWith "def " || l.startsWith "theorem " || l.startsWith "end FourColor"
    if st && !(cur.size > 0 && cur.back!.endsWith " in" && cur.back!.startsWith "set_option") then
      if cur.size > 0 then blocks := blocks.push cur
      cur := #[l]
    else cur := cur.push l
  blocks := blocks.push cur
  let name := fun (b : Array String) => (b.findSome? fun l =>
    if l.startsWith "def " || l.startsWith "theorem " then (words l)[1]? else none).getD ""
  let mut T : Array (Array String) := #[]; let mut M : Array (Array String) := #[]
  let mut S : Std.HashMap Nat (Array (Array String)) := {}
  for b in blocks do
    let n := name b
    -- ^f(tgt|src)H_(?:[mo])?(\d+)$
    let cls : Option (String × Nat) :=
      let pt := s!"ftgt{H}_"; let ps := s!"fsrc{H}_"
      let (k, r) := if n.startsWith pt then (some "tgt", (n.drop pt.length).toString) else if n.startsWith ps then (some "src", (n.drop ps.length).toString) else (none, "")
      match k with
      | none => none
      | some k =>
        let r := if r.startsWith "m" || r.startsWith "o" then (r.drop 1).toString else r
        if !r.isEmpty && r.all Char.isDigit then some (k, r.toNat!) else none
    if n == "chunk_join'" || n == "rulesOk_app" then T := T.push b
    else match cls with
      | some ("tgt", _) => T := T.push b
      | some (_, c) => S := S.insert (c / G) ((S.getD (c / G) #[]).push b)
      | none => M := M.push b
  unless M.size > 0 && M.back![0]!.startsWith "end FourColor" do throw "no end"
  M := M.pop
  let imp := head.filter (·.startsWith "import"); let rest := head.filter (!·.startsWith "import")
  let write := fun (imports : Array String) (body : Array (Array String)) =>
    unlines (imports ++ rest ++ body.flatMap id ++ #["end FourColor", ""])
  let ks := (S.toArray.map (·.1)).qsort (· < ·)
  let mut out : Array (String × String) := #[(s!"Rules{H}T", write imp T)]
  for k in ks do out := out.push (s!"Rules{H}S{k}", write #[s!"import FourColor.FastHub.Rules{H}T"] (S.getD k #[]))
  out := out.push (s!"Rules{H}", write (if ks.isEmpty then #[s!"import FourColor.FastHub.Rules{H}T"] else ks.map (s!"import FourColor.FastHub.Rules{H}S{·}")) M)
  return out

end Gen558

namespace Gen558

private def numB (b : Int) : String := if b < 0 then s!"({b})" else toString b

structure HoistRec where
  H : Nat
  facts : Array (Nat × Nat × Nat × Nat × Int)      -- q kd i j b (i, j 1-based)
  parts : Array (Nat × String × Bool)              -- q, p-name or literal, isLiteral (record order = HQ order)
  leaves : Array (Array (Nat × Bool))              -- per leaf: fact index, via Fact.mono

def parseHoistRec (txt : String) : Except String HoistRec := do
  let mut H := 0; let mut facts := #[]; let mut parts := #[]; let mut leaves := #[]
  for l in txt.splitOn "\n" do
    if l.startsWith "H " then H := (l.drop 2).toString.toNat!
    else if l.startsWith "F " then
      match words l with
      | [_, q, kd, i, j, b] => facts := facts.push (q.toNat!, kd.toNat!, i.toNat!, j.toNat!, b.toInt!)
      | _ => throw s!"bad F line {l}"
    else if l.startsWith "Q " then
      let r := (l.drop 2).toString
      let q := r.takeWhile Char.isDigit
      let r := (r.drop (q.toString.length + 1)).toString
      if r.startsWith "L " then parts := parts.push (q.toString.toNat!, (r.drop 2).toString, true)
      else parts := parts.push (q.toString.toNat!, r, false)
    else if l.startsWith "L " then
      leaves := leaves.push ((words (l.drop 2).toString).toArray.map fun t =>
        if t.endsWith "m" then ((t.dropRight 1).toNat!, true) else (t.toNat!, false))
  return { H, facts, parts, leaves }

private def isWordB (b : UInt8) : Bool := isWordC (Char.ofNat b.toNat)

/-- hoist_emit.py (FPM facts per module, QPM ancestor parts per HQ module), from the record instead of plan/chain:
    in: pre-hoist Chk modules (number, text), Step modules (name, text), part literals by p-name.
    out: HQ modules, Facts modules, rewritten Chk and Step modules (file stem, text) -/
def hoist (R : HoistRec) (chk : Array (Nat × String)) (steps : Array (String × String))
    (plit : Std.HashMap String String) (FPM : Nat := 100) (QPM : Nat := 2500) :
    Except String (Array (String × String)) := do
  let H := R.H
  let OPT := "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 1000000 in\n"
  -- leaves of the pre-hoist Chk modules: theorem fH_k :\n    hubcapFit theRedpart rfH (pH_..)\n<hc> = true :=
  let mut leafmod : Std.HashMap Nat Nat := {}; let mut leafp : Std.HashMap Nat String := {}; let mut hct : Std.HashMap Nat String := {}
  let pre := s!"theorem f{H}_"
  for (j, s) in chk do
    let b := s.toUTF8
    let mut i := 0
    while true do
      match findFrom s pre i with
      | none => break
      | some t =>
        let mut e := t + pre.length
        while e < b.size && (Char.ofNat b[e]!.toNat).isDigit do e := e + 1
        let k := (sub b (t + pre.length) e).toNat!
        let h2 := s!" :\n    hubcapFit theRedpart rf{H} "
        if e == t + pre.length || !(sub b e (min b.size (e + h2.length)) == h2) then i := t + 1; continue
        let ps := e + h2.length
        -- (p<H>_\d+)\n
        let pp := s!"p{H}_"
        if sub b ps (min b.size (ps + pp.length)) != pp then i := t + 1; continue
        let mut pe := ps + pp.length
        while pe < b.size && (Char.ofNat b[pe]!.toNat).isDigit do pe := pe + 1
        if sub b pe (min b.size (pe + 1)) != "\n" then i := t + 1; continue
        let some q := findFrom s " = true :=" (pe + 1) | throw "no end of hubcap"
        leafmod := leafmod.insert (k - 1) j; leafp := leafp.insert (k - 1) (sub b ps pe); hct := hct.insert (k - 1) (sub b (pe + 1) q)
        i := q
  unless leafmod.size == R.leaves.size do throw s!"leaves {leafmod.size} vs record {R.leaves.size}"
  let factTy := fun (kd i j : Nat) (bb : Int) (pn : String) =>
    if kd == 1 then s!"Fact1 rf{H}.target rf{H}.source {pn} {i-1} {numB bb}" else s!"Fact2 rf{H}.target rf{H}.source {pn} {i-1} {j-1} {numB bb}"
  let mut out : Array (String × String) := #[]
  -- HQ modules (record order is sorted q)
  let nq := (R.parts.size + QPM - 1) / QPM
  for m in [1:nq+1] do
    let mut o : Array String := #["import FourColor.Part\n", "/-! Ancestor parts for hoisted hubcap facts (generated by hoist_emit.py). -/\n", "namespace FourColor\n"]
    for (q, t, isLit) in R.parts.extract ((m-1)*QPM) (m*QPM) do
      let lit ← if isLit then pure t else match plit[t]? with | some x => pure x | none => throw s!"no part {t}"
      o := o.push s!"set_option maxRecDepth 100000 in\ndef hq{H}_{q} : Part := {lit}\n"
    o := o.push "end FourColor\n"
    out := out.push (s!"Present{H}HQ{m}", "\n".intercalate o.toList)
  -- Facts modules
  let nmod := (R.facts.size + FPM - 1) / FPM
  let imps := s!"import FourColor.Present{H}Defs\nimport FourColor.FastHub.Rules{H}\nimport FourColor.HubFact\n" ++
    String.join ((List.range nq).map fun i => s!"import FourColor.Present{H}HQ{i+1}\n")
  for m in [1:nmod+1] do
    let mut o : Array String := #[imps, "/-! Hoisted hubcap facts (generated by hoist_emit.py): each spoke bound checked once on an ancestor part. -/\n",
      "set_option Elab.async false\n\nnamespace FourColor\n"]
    for fi in [(m-1)*FPM : min (m*FPM) R.facts.size] do
      let (q, kd, i, j, bb) := R.facts[fi]!
      let pn := s!"hq{H}_{q}"
      let (st, fast) := if kd == 1 then (s!"checkDbound2 theRedpart rf{H}\n      (hubcapRot {H} {i-1} {pn}) {numB bb} = true", s!"fast1_{H}")
        else (s!"check2Dbound2 theRedpart rf{H}\n      (hubcapRot {H} {i-1} {pn}) (hubSubn {H} {j-1} {i-1}) {numB bb}\n      = true", s!"fast2_{H}")
      o := o.push s!"{OPT}theorem hc{H}_{fi} :\n    {st} :=\n  {fast} (by decide +kernel)\n"
      let pr := if kd == 1 then s!"fact1_of_check hred rf{H} rfl (by decide) (by decide) hc{H}_{fi}"
        else s!"fact2_of_check hred rf{H} rfl (by decide) (by decide) (by decide) hc{H}_{fi}"
      o := o.push s!"theorem hf{H}_{fi} (hred : RedpartSound theRedpart) : {factTy kd i j bb pn} :=\n  {pr}\n"
    o := o.push "end FourColor\n"
    out := out.push (s!"Present{H}Facts{m}", "\n".intercalate o.toList)
  -- Chk modules
  let mut bymod : Std.HashMap Nat (Array Nat) := {}
  for (li, j) in leafmod.toList do bymod := bymod.insert j ((bymod.getD j #[]).push li)
  for (j, s) in chk do
    let lis := (bymod.getD j #[]).qsort (· < ·)
    let need := (lis.foldl (fun (acc : Array Nat) li => acc ++ R.leaves[li]!.map fun (fi, _) => fi / FPM + 1) #[]).qsort (· < ·)
    let need := need.foldl (fun (a : Array Nat) x => if a.size > 0 && a.back! == x then a else a.push x) #[]
    let impl := (s.splitOn "\n").filter (·.startsWith "import ")
    let head := "\n".intercalate impl ++ "\n" ++ String.join (need.toList.map fun m => s!"import FourColor.Present{H}Facts{m}\n")
    let mut o : Array String := #[head, "set_option Elab.async false\n\nnamespace FourColor\n"]
    for li in lis do
      let pn := leafp[li]!
      let terms := R.leaves[li]!.map fun (fi, mono) =>
        let (_, kd, i, jj, bb) := R.facts[fi]!
        let ty := factTy kd i jj bb pn
        if mono then s!"(Fact{kd}.mono (p := {pn}) (hf{H}_{fi} hred) (by decide +kernel) (by decide +kernel) : {ty})"
        else s!"(hf{H}_{fi} hred : {ty})"
      o := o.push (s!"{OPT}theorem hl{H}_{li + 1} (hred : RedpartSound theRedpart) :\n    HubFacts rf{H}.target rf{H}.source {pn}\n{hct[li]!} :=\n  ⟨" ++
        ",\n   ".intercalate terms.toList ++ ", trivial⟩\n")
    o := o.push "end FourColor\n"
    out := out.push (s!"Present{H}Chk{j}", "\n".intercalate o.toList)
  -- Steps: succeed_by_hubcapH hred(\s*\(.*?\))(\s*)rfl (by decide +kernel) (by decide +kernel) fH_(\d+)\b
  let key := s!"succeed_by_hubcap{H} hred"
  let tailP := s!"rfl (by decide +kernel) (by decide +kernel) f{H}_"
  for (nm, s) in steps do
    let b := s.toUTF8
    let mut o := ""; let mut pos := 0; let mut i := 0
    while true do
      match findFrom s key i with
      | none => break
      | some t =>
        let a := t + key.length
        let mut w := a
        while w < b.size && (b[w]! == 32 || b[w]! == 10 || b[w]! == 9 || b[w]! == 13) do w := w + 1
        if w ≥ b.size || b[w]! != 40 then i := t + 1; continue
        -- lazy .*? to a ')' followed by \s* tailP digits \b
        let mut c := w + 1; let mut done := false
        while !done && c < b.size do
          if b[c]! == 41 then
            let mut v := c + 1
            while v < b.size && (b[v]! == 32 || b[v]! == 10 || b[v]! == 9 || b[v]! == 13) do v := v + 1
            if sub b v (min b.size (v + tailP.length)) == tailP then
              let ds := v + tailP.length
              let mut de := ds
              while de < b.size && (Char.ofNat b[de]!.toNat).isDigit do de := de + 1
              if de > ds && (de ≥ b.size || !isWordB b[de]!) then
                o := o ++ sub b pos t ++ s!"succeed_by_facts rf{H}" ++ sub b a (c + 1) ++ sub b (c + 1) v ++
                  s!"rfl (by decide) (by decide +kernel) (hl{H}_{sub b ds de} hred)"
                pos := de; i := de; done := true
          c := c + 1
        if !done then i := t + 1
    o := o ++ sub b pos b.size
    if (o.splitOn "import FourColor.HubFact").length == 1 then o := "import FourColor.HubFact\n" ++ o
    out := out.push (nm, o)
  return out

end Gen558
