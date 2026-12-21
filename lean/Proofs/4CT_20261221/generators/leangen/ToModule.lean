import Lean

/-! Conversion of a built-from-source tree to Lean's module system.

Importing a module loads only what the module exports; on the static share-rule build this lowers
every module's memory by about 0.8-1 GB (the import floor) at the same build time. The pass rewrites
`FourColor/**.lean`, `Checks/**.lean` and `FourColor.lean` in place:

* every file starts with `module` (after any leading line or block comments), its imports become
  `public import`, and its body sits in `@[expose] public section` (definitions stay unfoldable for
  the kernel computations of importing modules);
* elaborator files (`META`) get `public meta section` instead; `elab` blocks of `WRAP_ELAB` files are
  wrapped in `meta section ... end`; files that evaluate code while elaborating (`literal_def`,
  `gen_nat`, `gen_ctree`, `gen_wtree`) also `public meta import` their `FourColor` imports;
* lemmas that other files reach by `open private ... from M` become public in `M` (the `open private`
  lines go); `CertBase` drops its private copies of two `CfReducible` lemmas (same statements: a
  private declaration may not shadow an imported public one);
* `FIX`: a few proofs that relied on unfolding definitions of other files.

Files already starting with `module` are left alone, so the pass can run twice.
Usage: `lean --run ToModule.lean ROOT` (ROOT holds `FourColor/`). -/

namespace ToModule

def META : List String := ["FourColor/LiteralDef.lean", "FourColor/KernelRfl.lean",
  "FourColor/Bulk/Lit.lean", "FourColor/FastHub/RuleFilter.lean", "FourColor/Count/Gen.lean"]
def EXTRA_META_IMPORT : List (String × List String) :=
  [("FourColor/FastHub/RuleFilter.lean", ["FourColor.FastHub.Check"])]
def WRAP_ELAB : List String := ["FourColor/Count/KBridge.lean"]
/-- Files whose bodies stay unexposed (none at present). -/
def NOEXPOSE : List String := []
def EVAL_CMDS : List String := ["literal_def", "gen_nat", "gen_ctree", "gen_wtree"]

def FIX : List (String × List (String × String)) := [
  -- private lemmas used inside the exposed def gmCutoutStep: public, renamed
  ("FourColor/GridMap.lean", [("private theorem isCyclicChain_imp {", "theorem gridMap_isCyclicChain_imp {"),
    ("private theorem isCyclicChain_imp_of_mem {", "theorem gridMap_isCyclicChain_imp_of_mem {"),
    ("private theorem isCyclicChain_of_map {", "theorem gridMap_isCyclicChain_of_map {"),
    ("private theorem perm_invariant_of_closed {", "theorem gridMap_perm_invariant_of_closed {"),
    ("exact ⟨isCyclicChain_imp (fun a b hab => (h_rlink a b).mp hab) (isCyclicChain_of_map hcyc),", "exact ⟨gridMap_isCyclicChain_imp (fun a b hab => (h_rlink a b).mp hab) (gridMap_isCyclicChain_of_map hcyc),"),
    ("fun x => perm_invariant_of_closed (f := C.map.node)", "fun x => gridMap_perm_invariant_of_closed (f := C.map.node)"),
    ("refine isCyclicChain_imp_of_mem (fun a ha b _ hab => ?_) (isCyclicChain_of_map hcy)", "refine gridMap_isCyclicChain_imp_of_mem (fun a ha b _ hab => ?_) (gridMap_isCyclicChain_of_map hcy)")]),
  ("FourColor/Seq.lean", [("    List.scanl g x l = x :: scanl g x l := by\n  induction l generalizing x with\n  | nil => rfl",
                           "    List.scanl g x l = x :: scanl g x l := by\n  induction l generalizing x with\n  | nil => rw [List.scanl_nil]; rfl")]),
  ("FourColor/Patch.lean", [("    List.scanl (· + ·) (c + c₀) l = (List.scanl (· + ·) c₀ l).map (c + ·) := by\n  induction l generalizing c₀ with\n  | nil => rfl",
                             "    List.scanl (· + ·) (c + c₀) l = (List.scanl (· + ·) c₀ l).map (c + ·) := by\n  induction l generalizing c₀ with\n  | nil => simp"),
                            ("private theorem gcomp_link ", "theorem gcomp_link ")]),
  ("FourColor/Genred/FlipProg.lean", [("private theorem mem_of_icp_mem_cpring_ecpN ", "theorem flipProg_mem_of_icp_mem_cpring_ecpN "),
                                      ("r.off1 (mem_of_icp_mem_cpring_ecpN h)", "r.off1 (flipProg_mem_of_icp_mem_cpring_ecpN h)"),
                                      ("r.off2 (mem_of_icp_mem_cpring_ecpN h)", "r.off2 (flipProg_mem_of_icp_mem_cpring_ecpN h)")]),
  ("FourColor/Present.lean", [("instance (i : SubpartLoc) (j k : ℕ) (p : Part) : Decidable (Part.GoodSplit i j k p) := by\n  unfold Part.GoodSplit\n  split\n  all_goals infer_instance\n",
                              "/-- `Part.GoodSplit` as a Boolean (same cases).  The decision procedure goes through it so that the\nkernel evaluates it in importing modules too (a `split`-tactic instance uses a private splitter). -/\ndef Part.goodSplitB (i : SubpartLoc) (j k : ℕ) (p : Part) : Bool :=\n  match i, p.drop j with\n  | .spoke, .cons s _ _ => decide (PRange.GoodRSplit k s)\n  | .hat, .cons _ h _ => decide (PRange.GoodRSplit k h)\n  | .hat, .cons6 h _ _ => decide (PRange.GoodRSplit k h)\n  | .hat, .cons7 h _ _ _ => decide (PRange.GoodRSplit k h)\n  | .hat, .cons8 h _ _ _ _ => decide (PRange.GoodRSplit k h)\n  | .fan1, .cons6 _ f1 _ => decide (PRange.GoodRSplit k f1)\n  | .fan1, .cons7 _ f1 _ _ => decide (PRange.GoodRSplit k f1)\n  | .fan1, .cons8 _ f1 _ _ _ => decide (PRange.GoodRSplit k f1)\n  | .fan1, .cons .pr66 _ _ => decide (PRange.GoodRSplit k .pr59)\n  | .fan1, .cons .pr77 _ _ => decide (PRange.GoodRSplit k .pr59)\n  | .fan1, .cons .pr88 _ _ => decide (PRange.GoodRSplit k .pr59)\n  | .fan2, .cons7 _ _ f2 _ => decide (PRange.GoodRSplit k f2)\n  | .fan2, .cons8 _ _ f2 _ _ => decide (PRange.GoodRSplit k f2)\n  | .fan2, .cons .pr77 _ _ => decide (PRange.GoodRSplit k .pr59)\n  | .fan2, .cons .pr88 _ _ => decide (PRange.GoodRSplit k .pr59)\n  | .fan3, .cons8 _ _ _ f3 _ => decide (PRange.GoodRSplit k f3)\n  | .fan3, .cons .pr88 _ _ => decide (PRange.GoodRSplit k .pr59)\n  | _, _ => false\n\ntheorem Part.goodSplitB_iff (i : SubpartLoc) (j k : ℕ) (p : Part) :\n    Part.goodSplitB i j k p = true ↔ Part.GoodSplit i j k p := by\n  unfold Part.goodSplitB Part.GoodSplit\n  generalize p.drop j = q\n  cases i <;> cases q <;> (try simp) <;> (try (rename_i s _ _; cases s <;> simp))\n\ninstance (i : SubpartLoc) (j k : ℕ) (p : Part) : Decidable (Part.GoodSplit i j k p) :=\n  decidable_of_iff _ (Part.goodSplitB_iff i j k p)\n")]),
  ("FourColor/CfQuiz.lean", [("      rw [cfquizH, ite_eq_left hk, ite_eq_right hb]\n", "      rw [cfquizH, ite_eq_left hk, ite_eq_right hb]; try rfl\n"),
                             ("      rw [cfquizH, ite_eq_right hk, ite_eq_right hb]\n", "      rw [cfquizH, ite_eq_right hk, ite_eq_right hb]; try rfl\n")])]

def CERTBASE_DROP : List String := ["rotate_one_eq_completeTrace", "kempeCoclosure_of_rotate"]

def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\'' || c == '.'

/-- Does `s` contain the word `w` (not inside a longer identifier)? -/
def hasWord (s w : String) : Bool := Id.run do
  let parts := s.splitOn w
  for i in [0:parts.length - 1] do
    let before := parts[i]!
    let after := parts[i+1]!
    let okB := before.isEmpty || !isIdChar before.back
    let okA := after.isEmpty || !isIdChar after.front
    if okB && okA then return true
  return false

def replaceOnce (s a b : String) : Option String :=
  match s.splitOn a with
  | [] | [_] => none
  | x :: rest => some (x ++ b ++ a.intercalate rest)

partial def walk (p : System.FilePath) : IO (Array System.FilePath) := do
  if !(← p.pathExists) then return #[]
  if ← p.isDir then
    let mut out := #[]
    for e in ← p.readDir do out := out ++ (← walk e.path)
    return out
  else if p.extension == some "lean" then return #[p] else return #[]

/-- Strip `private ` from the declaration line of `nm` (theorem/lemma/def/abbrev). -/
def unprivate (s nm : String) : Option String := do
  let mut found := false
  let mut out : Array String := #[]
  for l in s.splitOn "\n" do
    let mut l' := l
    for kw in ["theorem", "lemma", "def", "abbrev"] do
      let pre := s!"private {kw} {nm}"
      if l.startsWith pre then
        let rest := (l.drop pre.length).toString
        if rest.isEmpty || !isIdChar rest.front then
          l' := (l.drop 8).toString; found := true
    out := out.push l'
  if found then some ("\n".intercalate out.toList) else none

/-- Drop `private theorem nm ...` (with a doc comment just above it) up to the next blank line. -/
def dropPrivate (s nm : String) : Option String := do
  let ls := (s.splitOn "\n").toArray
  let mut i := 0
  let mut start := none
  while i < ls.size do
    let l := ls[i]!
    if l.startsWith s!"private theorem {nm} " then start := some i; break
    i := i + 1
  let st ← start
  -- include a doc comment that ends on the line before
  let mut a := st
  if a > 0 && (ls[a-1]!.endsWith "-/") then
    let mut k := a - 1
    while k > 0 && !(ls[k]!.startsWith "/--") do k := k - 1
    a := k
  let mut e := st
  while e < ls.size && ls[e]!.trim != "" do e := e + 1
  let keep := (ls.extract 0 a) ++ (ls.extract (e+1) ls.size)
  some ("\n".intercalate keep.toList)

def wrapElab (body : String) : String := Id.run do
  let ls := (body.splitOn "\n").toArray
  let mut out : Array String := #[]
  let mut i := 0
  while i < ls.size do
    let l := ls[i]!
    let startsBlock := l.startsWith "elab " ||
      (l.startsWith "open " && l.endsWith " in" &&
        ((ls.getD (i+1) "").startsWith "elab " || (ls.getD (i+2) "").startsWith "elab "))
    if startsBlock then
      let mut k := i
      while k < ls.size && ls[k]!.trim != "" do k := k + 1
      out := out.push "meta section" ++ ls.extract i k |>.push "end"
      i := k
    else
      out := out.push l; i := i + 1
  return "\n".intercalate out.toList

def conv (rel s0 : String) : IO String := do
  let mut s := s0
  for (f, fixes) in FIX do
    if f == rel then
      for (a, b) in fixes do
        match replaceOnce s a b with
        | some t => s := t
        | none => throw (IO.userError s!"ToModule: fix not found in {rel}")
  let ls := (s.splitOn "\n").toArray
  let mut i := 0
  let mut imps : Array String := #[]
  let mut head : Array String := #[]
  while i < ls.size && (ls[i]!.startsWith "import " || ls[i]!.trim == "" || ls[i]!.startsWith "--" ||
      (ls[i]!.startsWith "/-" && !ls[i]!.startsWith "/-!" && !ls[i]!.startsWith "/--")) do
    let l := ls[i]!
    if l.startsWith "import " then imps := imps.push (l.drop 7).trim.toString
    else if l.startsWith "--" then head := head.push l
    else if l.startsWith "/-" then
      let mut k := i
      while !((ls[k]!.splitOn "-/").length > 1) do k := k + 1
      head := head ++ ls.extract i (k+1)
      i := k
    i := i + 1
  let mut body := "\n".intercalate (ls.extract i ls.size).toList
  if WRAP_ELAB.contains rel then body := wrapElab body
  let mut metas : Array String := ((EXTRA_META_IMPORT.find? (·.1 == rel)).map (·.2)).getD [] |>.toArray
  if !META.contains rel && !WRAP_ELAB.contains rel && EVAL_CMDS.any (hasWord body ·) then
    metas := metas ++ imps.filter (·.startsWith "FourColor")
  let sec := if META.contains rel then "public meta section"
    else if NOEXPOSE.contains rel then "public section" else "@[expose] public section"
  let out := head ++ #["module", ""] ++ metas.map ("public meta import " ++ ·) ++ imps.map ("public import " ++ ·)
  return "\n".intercalate out.toList ++ s!"\n\n{sec}\n\n" ++ body

def startsWithModule (s : String) : Bool := Id.run do
  for l in s.splitOn "\n" do
    let t := l.trim
    if t.isEmpty || t.startsWith "--" then continue
    return t == "module"
  return false

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args[0]!
  let files := (← walk (root / "FourColor")) ++ (← walk (root / "Checks")) ++ #[root / "FourColor.lean"]
  let relOf (p : System.FilePath) : String := (p.toString.drop (root.toString.length + 1)).toString
  -- 1. `open private ... from M`: collect, drop the lines
  let mut pub : Array (String × String) := #[]
  for p in files do
    if !(← p.pathExists) then continue
    let s ← IO.FS.readFile p
    if startsWithModule s || (s.splitOn "open private").length < 2 then continue
    let ls := (s.splitOn "\n").toArray
    let mut out : Array String := #[]
    let mut i := 0
    while i < ls.size do
      if ls[i]!.startsWith "open private " then
        let mut k := i
        while !((ls[k]!.splitOn " from ").length > 1) do k := k + 1
        let txt := " ".intercalate (ls.extract i (k+1)).toList
        let parts := (txt.drop 13).toString.splitOn " from "
        let mname := parts[1]!.trim
        for nm in ((parts[0]!.replace "\n" " ").splitOn " ").filter (· != "") do
          pub := pub.push (mname.replace "." "/" ++ ".lean", nm)
        i := k + 1
      else
        out := out.push ls[i]!; i := i + 1
    IO.FS.writeFile p ("\n".intercalate out.toList)
  for (rel, nm) in pub do
    if rel == "FourColor/CertBase.lean" then continue
    let p := root / rel
    let s ← IO.FS.readFile p
    if startsWithModule s then continue
    match unprivate s nm with
    | some t => IO.FS.writeFile p t
    | none => if !((s.splitOn s!"theorem {nm}").length > 1 && !((s.splitOn s!"private theorem {nm}").length > 1)) then
        throw (IO.userError s!"ToModule: private {nm} not found in {rel}")
  let cb := root / "FourColor/CertBase.lean"
  if ← cb.pathExists then
    let mut s ← IO.FS.readFile cb
    if !startsWithModule s then
      for nm in CERTBASE_DROP do
        match dropPrivate s nm with
        | some t => s := t
        | none => pure ()
      IO.FS.writeFile cb s
  -- 2. convert
  let mut n := 0
  for p in files do
    if !(← p.pathExists) then continue
    let s ← IO.FS.readFile p
    if startsWithModule s then continue
    IO.FS.writeFile p (← conv (relOf p) s)
    n := n + 1
  IO.println s!"ToModule: converted {n} files, opened {pub.size} private lemmas"

end ToModule

def main (args : List String) : IO Unit := ToModule.main args
