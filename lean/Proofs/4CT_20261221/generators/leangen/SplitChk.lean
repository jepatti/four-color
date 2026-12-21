import Lean
import FourColor.FastHub.Split1
open Lean FourColor FastHub

/-! Branch splitting of heavy packed hub checks (static share-rule builds).

A packed hub check (`fast1`/`fast2`, plain or pre-filtered) is one kernel computation; a few of them
need 8-10 GB. This stage evaluates every check of the given modules, counts the nodes of each top-level branch of its
search, and rewrites each check whose search is heavy into theorems over groups of branches
(`FastHub.grp1`/`grp2`) joined by `fast1c_of_grp`/`fast2e_of_grp` (`FastHub.Split1`). The groups are
cut so that each one's node count stays under a budget; the count is deterministic, so the output is
the same on every machine, and every group is still checked by the kernel. The idea of splitting is
credited in `FastHub/Split1.lean`.

Usage, inside a built tree: `lake env lean --run SplitChk.lean H BUDGET MIN file...` (rewrites the
files in place; costs are node counts of the search: `BUDGET` per group, `MIN` = total below which a check is
left alone). Prints one line per split check. -/


/-! Deterministic cost of the packed hub searches, for `SplitChk`: the searches of `FastHub.Check`
re-written to also count their work (1 per node, 5 per `redc` leaf, and the length of
each list a node sorts). The Boolean result is
the original one (`SplitChk` checks this), so the count describes exactly the work the kernel does. -/

namespace FourColor.FastHub.Cost

abbrev KC := BS → BS → ℕ → ℕ → Bool × ℕ

def andC (x : Bool × ℕ) (y : Unit → Bool × ℕ) : Bool × ℕ :=
  if x.1 then let r := y (); (r.1, x.2 + r.2) else (false, x.2)

def leaf2C (redc : Part → ℕ → Bool) (ih : KC) (q q2 : Part) (c c2 : ℕ) (e₁ e₂ : List Rule) (i nt : ℕ)
    (a1 a2 a3 a4 : SR) : Bool × ℕ :=
  match a1.n + (a2.n + nt) - (a3.n + a4.n) with
  | 0 => (redc q c, 5)
  | nt' + 1 => ih ⟨q, c, a3.st, a1.st, e₁⟩ ⟨q2, c2, a4.st, a2.st, e₂⟩ i nt'

def pr2C (K : Kc) (redc : Part → ℕ → Bool) (ih : KC) (s₁ s₂ : BS) (rt₁ : List Rule) (q q2 : Part)
    (c c2 : ℕ) (e₁ : List Rule) (i nt : ℕ) : Bool × ℕ :=
  match pruneB K.lw c2 s₂.excluded with
  | none => (true, 1)
  | some e₂ =>
    let r := leaf2C redc ih q q2 c c2 e₁ e₂ i nt (sortB K.lw c s₁.source) (sortB K.lw c2 s₂.source)
      (sortB K.lw c rt₁) (sortB K.lw c2 s₂.target)
    (r.1, r.2 + (s₁.source.length + s₂.source.length + rt₁.length + s₂.target.length))

def pr1C (K : Kc) (redc : Part → ℕ → Bool) (ih : KC) (s₁ s₂ : BS) (rt₁ : List Rule) (q q2 : Part)
    (c c2 : ℕ) (i nt : ℕ) : Bool × ℕ :=
  match pruneB K.lw c s₁.excluded with
  | none => (true, 1)
  | some e₁ => pr2C K redc ih s₁ s₂ rt₁ q q2 c c2 e₁ i nt

def meetC (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (ih : KC) (s₁ s₂ : BS) (r : Rule)
    (rt₁ : List Rule) (i nt : ℕ) (c : ℕ) : Bool × ℕ :=
  pr1C K redc ih s₁ s₂ rt₁ (s₁.part.meet r.1) ((s₁.part.meet r.1).rot i) c (rotB n i c) i nt

def branchC (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (ih : KC) (s₁ s₂ : BS) (r : Rule)
    (rt₁ : List Rule) (i nt : ℕ) : Bool × ℕ :=
  if Nat.blt (lenB rt₁ + lenB s₂.target) nt then (true, 1) else
    let x := if isD (cmpB K.lw s₁.code r.2.1) then (false, 1)
      else meetC n K redc ih s₁ s₂ r rt₁ i nt (meetB K.kw K.rw s₁.code r.2.2)
    let r := andC x (fun _ => ih ⟨s₁.part, s₁.code, rt₁, s₁.source, r :: s₁.excluded⟩ s₂ i nt)
    (r.1, r.2 + 1)

def nodeC (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (ih : KC) (s₁ s₂ : BS) (i nt : ℕ) : Bool × ℕ :=
  match s₁.target with
  | [] => match s₂.target with
    | [] => (true, 1)
    | _ :: _ => ih s₂ s₁ (n - i) nt
  | r :: rt₁ => branchC n K redc ih s₁ s₂ r rt₁ i nt

def chk2C (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) : ℕ → KC
  | 0 => fun _ _ _ _ => (false, 1)
  | m + 1 => nodeC n K redc (chk2C n K redc m)

def take2C (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (m : ℕ) (s₁ s₂ : BS) (r : Rule) (rt₁ : List Rule)
    (i nt : ℕ) : Bool × ℕ :=
  if Nat.blt (lenB rt₁ + lenB s₂.target) nt then (true, 1) else
  if isD (cmpB K.lw s₁.code r.2.1) then (false, 1) else
    meetC n K redc (chk2C n K redc m) s₁ s₂ r rt₁ i nt (meetB K.kw K.rw s₁.code r.2.2)

/-- `br2` with its cost. -/
def br2C (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (s : BS × BS) (i nt k : ℕ) : Bool × ℕ :=
  let L3 := s.1.target.length
  let L4 := s.2.target.length
  if k < L3 then
    take2C n K redc (L3 + (L4 + 3) - k - 1)
      ⟨s.1.part, s.1.code, s.1.target.drop k, s.1.source, (s.1.target.take k).reverse⟩ s.2
      (s.1.target.getD k dRule) (s.1.target.drop (k + 1)) i nt
  else
    let j := k - L3
    take2C n K redc (L4 + 2 - j - 1)
      ⟨s.2.part, s.2.code, s.2.target.drop j, s.2.source, (s.2.target.take j).reverse⟩
      ⟨s.1.part, s.1.code, [], s.1.source, s.1.target.reverse⟩
      (s.2.target.getD j dRule) (s.2.target.drop (j + 1)) (n - i) nt

/-! The one-sided search. -/

abbrev KC1 := Part → ℕ → List Rule → List Rule → List Rule → ℕ → Bool × ℕ

def leaf1C (redc : Part → ℕ → Bool) (ih : KC1) (q : Part) (c : ℕ) (e : List Rule) (nt : ℕ)
    (a1 a3 : SR) : Bool × ℕ :=
  match a1.n + nt - a3.n with
  | 0 => (redc q c, 5)
  | nt' + 1 => ih q c a3.st a1.st e nt'

def pr1SC (K : Kc) (redc : Part → ℕ → Bool) (ih : KC1) (q : Part) (c : ℕ) (rt rs ru : List Rule)
    (nt : ℕ) : Bool × ℕ :=
  match pruneB K.lw c ru with
  | none => (true, 1)
  | some e =>
    let r := leaf1C redc ih q c e nt (sortB K.lw c rs) (sortB K.lw c rt)
    (r.1, r.2 + (rs.length + rt.length))

def node1C (K : Kc) (redc : Part → ℕ → Bool) (ih : KC1) (p : Part) (pc : ℕ) (rt rs ru : List Rule)
    (nt : ℕ) : Bool × ℕ :=
  match rt with
  | [] => (true, 1)
  | r :: rt' =>
    if Nat.blt (lenB rt') nt then (true, 1) else
      let x := if isD (cmpB K.lw pc r.2.1) then (false, 1)
        else pr1SC K redc ih (p.meet r.1) (meetB K.kw K.rw pc r.2.2) rt' rs ru nt
      let y := andC x (fun _ => ih p pc rt' rs (r :: ru) nt)
      (y.1, y.2 + 1)

def chk1C (K : Kc) (redc : Part → ℕ → Bool) : ℕ → KC1
  | 0 => fun _ _ _ _ _ _ => (false, 1)
  | m + 1 => node1C K redc (chk1C K redc m)

def take1C (K : Kc) (redc : Part → ℕ → Bool) (m : ℕ) (p : Part) (pc : ℕ) (r : Rule)
    (rt rs ru : List Rule) (nt : ℕ) : Bool × ℕ :=
  if Nat.blt (lenB rt) nt then (true, 1) else
  if isD (cmpB K.lw pc r.2.1) then (false, 1) else
    pr1SC K redc (chk1C K redc m) (p.meet r.1) (meetB K.kw K.rw pc r.2.2) rt rs ru nt

end FourColor.FastHub.Cost

open FourColor.FastHub.Cost

unsafe def evalC (env : Environment) (α : Type) (n : Name) : IO α := do
  match env.evalConst α {} n with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"evalConst {n}: {e}")

/-- Split `s` at top-level spaces (parenthesised groups stay whole). -/
def topWords (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut d := 0
  for c in s.toList do
    if c == '(' then d := d + 1
    if c == ')' then d := d - 1
    if (c == ' ' || c == '\n') && d == 0 then
      if cur != "" then out := out.push cur
      cur := ""
    else cur := cur.push c
  if cur != "" then out := out.push cur
  return out.toList

def unpar (s : String) : String :=
  if s.startsWith "(" && s.endsWith ")" then ((s.drop 1).dropEnd 1).toString else s

def parseInt (s : String) : Int :=
  let s := unpar s
  if s.startsWith "-" then -((s.drop 1).toString.toNat! : Int) else (s.toNat! : Int)

/-- Greedy groups of consecutive branches with time at most `B` each (a branch over `B` is alone). -/
def groups (ts : Array Nat) (B : Nat) : List (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut a := 0
  let mut acc := 0
  for k in [0:ts.size] do
    if k > a && acc + ts[k]! > B then
      out := out.push (a, k - a); a := k; acc := 0
    acc := acc + ts[k]!
  if ts.size > a then out := out.push (a, ts.size - a)
  return out.toList

/-- The join term of the groups `g_0 … g_m` (left fold). -/
def joinTerm (pfx kind : String) (gs : List (Nat × Nat)) : String := Id.run do
  let mut t := s!"{pfx}_g0"
  let mut acc := gs.head!.2
  let mut j := 1
  for (_, c) in gs.drop 1 do
    t := s!"(grp{kind}_join (b := {acc}) (c := {c}) {t} {pfx}_g{j})"
    acc := acc + c
    j := j + 1
  return t

unsafe def main (args : List String) : IO Unit := do
  let H := args[0]!.toNat!
  let B := args[1]!.toNat!
  let MIN := args[2]!.toNat!
  let files := args.drop 3
  enableInitializersExecution
  initSearchPath (← findSysroot)
  -- every module the checks name parts from: Defs, HQ (hubs 7/8) and the redpart
  let mut imps : Array Import := #[{ module := `FourColor.FastHub.Split1 }, { module := `FourColor.KeptTree },
    { module := .str `FourColor.FastHub s!"Rules{H}" }, { module := .str `FourColor s!"Present{H}Defs" }]
  for k in [1:41] do
    let m := Name.mkSimple "FourColor" |>.str s!"Present{H}HQ{k}"
    if ← (← findOLean m).pathExists then imps := imps.push { module := m }
  let env ← importModules imps {} (loadExts := true)
  let K : Kc ← evalC env Kc (.str `FourColor s!"fK{H}")
  let src : List Rule ← evalC env (List Rule) (.str `FourColor s!"fsrc{H}")
  let tgt : List Rule ← evalC env (List Rule) (.str `FourColor s!"ftgt{H}")
  let hubcapRot : Nat → Nat → Part → Part ← evalC env (Nat → Nat → Part → Part) `FourColor.hubcapRot
  let hubSubn : Nat → Nat → Nat → Nat ← evalC env (Nat → Nat → Nat → Nat) `FourColor.hubSubn
  let redp : Part → Bool ← evalC env (Part → Bool) `FourColor.theRedpart
  let redc : Part → ℕ → Bool := fun q _ => redp q
  for f in files do
    let t ← IO.FS.readFile f
    let blocks := t.splitOn "\ntheorem "
    let mut out := blocks.head!
    let mut nsplit := 0
    for blk in blocks.drop 1 do
      let nm := (blk.splitOn " ").head!
      let pieces := blk.splitOn ":="
      let st := pieces.head!
      let prf := (":=".intercalate (pieces.drop 1))
      let dec := s!"_{H} (by decide +kernel)"
      let decP := "(by decide +kernel))"
      let plain := (prf.splitOn dec).length == 2
      let pre := !plain && (prf.splitOn "P_sound ").length == 2 && (prf.splitOn decP).length == 2
      let ws := topWords st
      let i1 := ws.idxOf "checkDbound2"; let i2 := ws.idxOf "check2Dbound2"
      if !(plain || pre) || (i1 == ws.length && i2 == ws.length) then
        out := out ++ "\ntheorem " ++ blk; continue
      let two := i2 < ws.length
      let i0 := if two then i2 else i1
      let Ptxt := ws[i0 + 3]!
      let pw := topWords (unpar Ptxt)
      if pw.length != 4 || pw[0]! != "hubcapRot" then
        out := out ++ "\ntheorem " ++ blk; continue
      let P := hubcapRot H pw[2]!.toNat! (← evalC env Part (.str `FourColor pw[3]!))
      let pc := codeQ H P
      let (Itxt, btxt) := if two then (ws[i0 + 4]!, ws[i0 + 5]!) else ("", ws[i0 + 4]!)
      let b := parseInt btxt
      -- pre-filter group of the check: `fastkP_sound pS{g}_ok pT{g}_ok`
      let (gS, gT, ks, kt) ← if pre then do
          let w := topWords ((prf.splitOn "P_sound ")[1]!)
          let gS := ((w[0]!).dropEnd 3).toString; let gT := ((w[1]!).dropEnd 3).toString
          -- ks/kt from the `_ok` theorem statements in this file
          let okS := ((t.splitOn s!"theorem {gS}_ok : PreOK fK{H}.lw ")[1]!.splitOn " := ").head!
          let okT := ((t.splitOn s!"theorem {gT}_ok : PreOK fK{H}.lw ")[1]!.splitOn " := ").head!
          let kS := (topWords okS)[2]!; let kT := (topWords okT)[2]!
          pure (gS, gT, kS, kT)
        else pure ("", "", "", "")
      let lw := s!"fK{H}.lw"
      let pcT := s!"(codeQ {H} {Ptxt})"
      let srt := fun (code : String) (isSrc : Bool) =>
        if pre then s!"(sortBR {lw} {code} {if isSrc then gS else gT} {if isSrc then ks else kt} [])"
        else s!"(sortB {lw} {code} {if isSrc then s!"fsrc{H}" else s!"ftgt{H}"})"
      if two then
        let iw := topWords (unpar Itxt)
        let I := hubSubn H iw[2]!.toNat! iw[3]!.toNat!
        let c2 := rotB H I pc
        let s : Sorts := ⟨sortB K.lw pc src, sortB K.lw c2 src, sortB K.lw pc tgt, sortB K.lw c2 tgt⟩
        if (ntS s b).isNone then
          out := out ++ "\ntheorem " ++ blk; continue
        let nt := (ntS s b).getD 0
        let sd := sides P (P.rot I) pc c2 s
        let L := s.a3.st.length + s.a4.st.length
        let mut ts : Array Nat := #[]
        for k in [0:L] do
          let (r, cnt) := br2C H K redc sd I nt k
          unless r && br2 H K redc sd I nt k do throw (IO.userError s!"{f} {nm}: branch {k} fails")
          ts := ts.push cnt
        let tot := ts.foldl (· + ·) 0
        if tot < MIN || L < 2 || (groups ts B).length < 2 then out := out ++ "\ntheorem " ++ blk; continue
        let gs := groups ts B
        let c2T := s!"(rotB {H} {Itxt} {pcT})"
        let sT := s!"⟨{srt pcT true}, {srt c2T true}, {srt pcT false}, {srt c2T false}⟩"
        let mut pre_ := ""
        let mut j := 0
        for (a, c) in gs do
          pre_ := pre_ ++ s!"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem {nm}_g{j} : grp2 {H} fK{H} (fun q _ => theRedpart q) {Ptxt} ({Ptxt}.rot {Itxt}) {pcT} {c2T} {Itxt} {sT} {nt} {a} {c} = true := by decide +kernel\n\n"
          j := j + 1
        let core := s!"(fast2e_of_grp (s := {sT}) (by decide +kernel) (by decide +kernel) {joinTerm nm "2" gs})"
        let newPrf := if pre then
            s!" fast2_{H} (fast2P_sound {gS}_ok {gT}_ok (fast2P_of_core (by decide +kernel) (by decide +kernel) {core}))\n"
          else s!" fast2_{H} (fast2_of_core (by decide +kernel) {core})\n"
        -- keep the set_option lines that precede the next theorem (they end this block)
        let tail := (prf.splitOn (if pre then decP else dec)).getLast!
        out := out ++ "\n" ++ pre_ ++ "set_option maxRecDepth 100000 in\ntheorem " ++ st ++ ":=" ++ newPrf ++ tail
        IO.println s!"SPLIT {f} {nm} branches {L} groups {gs.length} cost {tot} max {ts.foldl max 0}"
        nsplit := nsplit + 1
      else
        let a1 := sortB K.lw pc src; let a3 := sortB K.lw pc tgt
        if (ntS1 a1 a3 b).isNone then
          out := out ++ "\ntheorem " ++ blk; continue
        let nt := (ntS1 a1 a3 b).getD 0
        let L := a3.st.length
        let mut ts : Array Nat := #[]
        for k in [0:L] do
          let (r, cnt) := take1C K redc (lenB a3.st + 2 - k - 1) P pc (a3.st.getD k dRule)
            (a3.st.drop (k + 1)) a1.st (a3.st.take k).reverse nt
          unless r && take1 K redc (lenB a3.st + 2 - k - 1) P pc (a3.st.getD k dRule)
            (a3.st.drop (k + 1)) a1.st (a3.st.take k).reverse nt do
            throw (IO.userError s!"{f} {nm}: branch {k} fails")
          ts := ts.push cnt
        let tot := ts.foldl (· + ·) 0
        if tot < MIN || L < 2 || (groups ts B).length < 2 then out := out ++ "\ntheorem " ++ blk; continue
        let gs := groups ts B
        let a1T := srt pcT true; let a3T := srt pcT false
        let mut pre_ := ""
        let mut j := 0
        for (a, c) in gs do
          pre_ := pre_ ++ s!"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem {nm}_g{j} : grp1 fK{H} (fun q _ => theRedpart q) {Ptxt} {pcT} {a1T} {a3T} {nt} {a} {c} = true := by decide +kernel\n\n"
          j := j + 1
        let core := s!"(fast1c_of_grp (a1 := {a1T}) (a3 := {a3T}) (by decide +kernel) (by decide +kernel) {joinTerm nm "1" gs})"
        let newPrf := if pre then
            s!" fast1_{H} (fast1P_sound {gS}_ok {gT}_ok (fast1P_of_core (by decide +kernel) (by decide +kernel) {core}))\n"
          else s!" fast1_{H} (fast1_of_core (by decide +kernel) {core})\n"
        let tail := (prf.splitOn (if pre then decP else dec)).getLast!
        out := out ++ "\n" ++ pre_ ++ "set_option maxRecDepth 100000 in\ntheorem " ++ st ++ ":=" ++ newPrf ++ tail
        IO.println s!"SPLIT {f} {nm} branches {L} groups {gs.length} cost {tot} max {ts.foldl max 0}"
        nsplit := nsplit + 1
    if nsplit > 0 then
      let o1 := if (out.splitOn "import FourColor.FastHub.Split1").length > 1 then out
        else "import FourColor.FastHub.Split1\n" ++ out
      let o2 := if (o1.splitOn "open FastHub").length > 1 then o1
        else o1.replace "namespace FourColor\n" "namespace FourColor\nopen FastHub\n"
      IO.FS.writeFile f o2
    IO.println s!"DONE {f} split {nsplit}"
