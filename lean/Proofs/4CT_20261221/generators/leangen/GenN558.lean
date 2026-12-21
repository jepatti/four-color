import Std.Data.HashMap

/-!
# GenN558: the native share-rule hub modules (FourColorGeometry.N7-N11), in Lean

Port of native558-gen/gen_native558.py (stages base + chk), emit_tree.py / chunk_tree.py (hub 9/10 proof trees)
and slottree.py (slot a fix or tree theorem in for a stuck leaf). Input = the static 558 hub modules before the
spoke-bound hoisting (Present<H>Chk/Step, Present<H>.lean, Present<H>Parts/Defs) plus small records:
class<H>.txt (`k R|B` per hubcap fit: receiver lists, or static lists + zero inflow), override<H>.txt
(new hubcap or split for a few fits), and for the trees the DFS records. Every record is only a hint: a wrong
entry gives a check the kernel rejects.
-/

namespace GenN558

/-- byte position of `pat` in `s` at or after byte `i` -/
def findFrom (s pat : String) (i : Nat) : Option Nat := Id.run do
  let b := s.toUTF8; let p := pat.toUTF8
  if p.size == 0 then return some i
  let n := b.size; let m := p.size
  let p0 := p[0]!
  let mut j := i
  while j + m ≤ n do
    if b[j]! == p0 then
      let mut ok := true
      let mut t := 1
      while ok && t < m do
        if b[j + t]! != p[t]! then ok := false
        t := t + 1
      if ok then return some j
    j := j + 1
  return none

def sub (b : ByteArray) (i j : Nat) : String := String.fromUTF8! (b.extract i j)

def isWord (c : UInt8) : Bool :=
  (c ≥ 48 && c ≤ 57) || (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122) || c == 95 || c ≥ 128

def isDig (c : UInt8) : Bool := c ≥ 48 && c ≤ 57

/-- digits at byte i: (value text, end) -/
def digitsAt (b : ByteArray) (i : Nat) : String × Nat := Id.run do
  let mut e := i
  while e < b.size && isDig b[e]! do e := e + 1
  return (sub b i e, e)

/-- replace whole-word occurrences of `w` (word boundaries on both sides), one pass -/
def subWord (s w repl : String) : String := Id.run do
  let b := s.toUTF8; let wl := w.toUTF8.size
  let mut o := ""; let mut pos := 0; let mut i := 0
  while true do
    match findFrom s w i with
    | none => break
    | some t =>
      let okL := t == 0 || !isWord b[t - 1]!
      let okR := t + wl ≥ b.size || !isWord b[t + wl]!
      if okL && okR then
        o := o ++ sub b pos t ++ repl; pos := t + wl
      i := t + wl
  return o ++ sub b pos b.size

def splitLines (s : String) : Array String := (s.splitOn "\n").toArray

/-- gen_native558.blocks: theorem blocks of a Chk module (with their set_option prefix lines) -/
def blocks (text : String) : Except String (Array String) := do
  let some i := findFrom text "namespace FourColor" 0 | throw "no namespace"
  let b := text.toUTF8
  let some nl := findFrom text "\n" i | throw "no newline"
  let body := sub b (nl + 1) b.size
  -- rindex('end FourColor')
  let bb := body.toUTF8; let pat := "end FourColor"
  let mut last := none; let mut k := 0
  while true do
    match findFrom body pat k with
    | none => break
    | some t => last := some t; k := t + 1
  let some e := last | throw "no end"
  let body := sub bb 0 e
  let mut out : Array String := #[]; let mut cur : Array String := #[]
  for line in splitLines body do
    if line.startsWith "set_option maxRecDepth" && cur.size > 0 && cur.any (·.startsWith "theorem") then
      out := out.push ("\n".intercalate cur.toList); cur := #[]
    cur := cur.push line
  if cur.size > 0 && cur.any (·.startsWith "theorem") then out := out.push ("\n".intercalate cur.toList)
  return out

/-- top-level comma split of a Lean list literal of parenthesised parts -/
def splitList (lit : String) : Array String := Id.run do
  let t := lit.trimAscii.toString
  let body := ((t.drop 1).toString.dropEnd 1).toString
  let mut items : Array String := #[]; let mut depth : Int := 0; let mut cur := ""
  for ch in body.toList do
    if ch == '(' then depth := depth + 1
    if ch == ')' then depth := depth - 1
    if ch == ',' && depth == 0 then items := items.push cur.trimAscii.toString; cur := ""
    else cur := cur.push ch
  if !cur.trimAscii.isEmpty then items := items.push cur.trimAscii.toString
  return items

/-- `def NAME : List Part := [...]\n` literal of a Defs module -/
def literal (s name : String) : Except String String := do
  let pre := s!"def {name} : List Part := "
  let some i := findFrom s pre 0 | throw s!"no {name}"
  let st := i + pre.toUTF8.size
  let some e := findFrom s "]\n" st | throw s!"no end of {name}"
  return sub s.toUTF8 st (e + 1)

def L (xs : Array String) : String := "[" ++ ", ".intercalate xs.toList ++ "]"

/-- stage base: Defs.lean (Parts modules are the static ones with the namespace changed: see `partsText`) -/
def defsText (H nParts kS kT : Nat) (staticDefs : String) : Except String String := do
  let src := splitList (← literal staticDefs s!"src{H}")
  let tgt := splitList (← literal staticDefs s!"tgt{H}")
  let NS := s!"FourColor.N{H}"; let MOD := s!"FourColorGeometry.N{H}"; let SL := "S558.slack558"
  let HDR := s!"namespace {NS}\n\nopen FourColor\n"
  let imps := String.join ((List.range nParts).map fun i => s!"import {MOD}.Parts{i+1}\n")
  let recv := H == 9   -- hub 9: receiver lists only, proof trees use RecvPres
  let h := toString H
  let mut t := imps ++ "import FourColorGeometry.S558.Slack\nimport FourColorGeometry.PresentN\n" ++
    (if recv then "import FourColorGeometry.PresentRF\n" else "") ++ s!"import FourColor.KeptTree

/-! Native share rule at arity {h}: the literal rule lists of the 558 static hub-{h} checks, shown equal to the
native lists (port RSST rules; donors `slack608` symmetrized as sources; their converses as targets). -/

" ++ HDR ++ s!"
set_option maxRecDepth 100000 in
def srcS{h} : List Part := {L src}
set_option maxRecDepth 100000 in
def srcR{h} : List Part := {L (src.extract 0 kS)}
set_option maxRecDepth 100000 in
def tgt{h} : List Part := {L tgt}
set_option maxRecDepth 100000 in
def tgtD{h} : List Part := {L (tgt.extract kT tgt.size)}

/-- static lists (box leaves) -/
def rfS{h} : L.RuleLists {h} := ⟨srcS{h}, tgt{h}⟩
/-- receiver lists -/
def rfR{h} : L.RuleLists {h} := ⟨srcR{h}, tgt{h}⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem lists{h}_ok : srcR{h} = pickSourceDrules {h} theDrules ∧
    srcS{h} = pickSourceDrules {h} theDrules ++ pickSourceDrules {h} (symmetrizeDrules {SL}) ∧
    tgtD{h} = pickTargetDrules Part.conversePart {h} (symmetrizeDrules {SL}) ∧
    tgt{h} = pickTargetDrules Part.conversePart {h} theDrules ++ tgtD{h} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rfS{h}_eq : rfS{h} = L.statLists Part.conversePart {h} (symmetrizeDrules {SL}) := by
  obtain ⟨-, h2, h3, h4⟩ := lists{h}_ok
  simp only [rfS{h}, L.statLists, h2, h4, h3]
theorem rfR{h}_eq : rfR{h} = L.Hypermap.recvLists Part.conversePart {h} (symmetrizeDrules {SL}) := by
  obtain ⟨h1, -, h3, h4⟩ := lists{h}_ok
  simp only [rfR{h}, L.Hypermap.recvLists, h1, h4, h3]

theorem sbR{h} (hredp : RedpartSound theRedpart) (hc : Hubcap)
    \{p₀ p : Part} (hsz : p.size = {h}) (h2 : 2 ≤ p.size)
    (hcover : hubcapCover p.size hc = true)
    (hfitc : L.hubcapFitL theRedpart rfR{h} p hc = true) :
    {if recv then "RecvPres" else "NativePres"}.SucceedsIn {SL} p₀ p := by
  refine {if recv then "RecvPres.succeed_by_hubcap" else "NativePres.succeed_by_hubcapR"} hredp hc h2 hcover ?_
  rw [hsz, ← rfR{h}_eq]
  exact hfitc
"
  unless recv do
    t := t ++ s!"
theorem sbB{h} (hredp : RedpartSound theRedpart) (hc : Hubcap)
    \{p₀ p : Part} (hsz : p.size = {h}) (h2 : 2 ≤ p.size)
    (hcover : hubcapCover p.size hc = true)
    (hfitc : L.hubcapFitL theRedpart rfS{h} p hc = true)
    (hz : (List.range {h}).all (fun i => L.zeroCheck theRedpart tgtD{h} (Part.rot i p)) = true) :
    NativePres.SucceedsIn {SL} p₀ p := by
  refine NativePres.succeed_by_hubcapB hredp hc h2 hcover ?_ ?_
  · rw [hsz, ← rfS{h}_eq]; exact hfitc
  · rw [hsz]; simp only [L.zLists]; rw [← lists{h}_ok.2.2.1]; exact hz
"
  return t ++ s!"\nend {NS}\n"

def partsText (H : Nat) (s : String) : String :=
  (s.replace "namespace FourColor\n" s!"namespace FourColor.N{H}\n\nopen FourColor\n").replace "end FourColor" s!"end FourColor.N{H}"

/-- override record: k HC|HCB <hubcap>  |  k SPLITM loc j a R|B <hc_lo> ## R|B <hc_hi>  |  k SPLIT loc j a <lo> ## <hi> -/
inductive Ovr where
  | hc (box : Bool) (hc : String)
  | split (loc : String) (j a : Nat) (lo hi : String) (klo khi : String)

def parseOvr (txt : String) : Except String (Std.HashMap Nat Ovr) := do
  let mut m : Std.HashMap Nat Ovr := {}
  for l0 in txt.splitOn "\n" do
    let l := l0.trimAscii.toString
    if l.isEmpty then continue
    match l.splitOn " " with
    | k :: kind :: _ =>
      let rest := (l.drop (k.length + kind.length + 2)).toString
      if kind == "HC" || kind == "HCB" then m := m.insert k.toNat! (.hc (kind == "HCB") rest)
      else
        match rest.splitOn " " with
        | loc :: j :: a :: _ =>
          let hcs := (rest.drop (loc.length + j.length + a.length + 3)).toString
          match hcs.splitOn " ## " with
          | [lo, hi] =>
            if kind == "SPLITM" then
              let klo := (lo.take 1).toString; let khi := (hi.take 1).toString
              m := m.insert k.toNat! (.split loc j.toNat! a.toNat! (lo.drop 2).toString (hi.drop 2).toString klo khi)
            else m := m.insert k.toNat! (.split loc j.toNat! a.toNat! lo hi "R" "R")
          | _ => throw s!"bad override {l}"
        | _ => throw s!"bad override {l}"
    | _ => throw s!"bad override {l}"
  return m

def parseCls (txt : String) : Std.HashMap Nat String := Id.run do
  let mut m := {}
  for l in txt.splitOn "\n" do
    match l.trimAscii.toString.splitOn " " with
    | [k, c] => m := m.insert k.toNat! c
    | _ => pure ()
  return m

/-- `theorem PRE<digits>` in block b: the digits -/
def thmNum (b pre : String) : Option (Nat × Nat) := Id.run do
  let bb := b.toUTF8
  let mut i := 0
  while true do
    match findFrom b pre i with
    | none => return none
    | some t =>
      let (d, e) := digitsAt bb (t + pre.toUTF8.size)
      if d.isEmpty then i := t + 1; continue
      return some (d.toNat!, e)
  return none

def PRE : String := "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\n"
def PREZ : String := "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 1000000 in\n"

/-- the part name after `L.hubcapFitL theRedpart rfS<H> ` -/
def pkOf (b : String) (H : Nat) (X : String := "S") : Except String String := do
  let pre := s!"L.hubcapFitL theRedpart rf{X}{H} p{H}_"
  let some t := findFrom b pre 0 | throw "no part name"
  let bb := b.toUTF8; let st := t + s!"L.hubcapFitL theRedpart rf{X}{H} ".toUTF8.size
  let (_, e) := digitsAt bb (t + pre.toUTF8.size)
  return sub bb st e

/-- stage chk, one Chk module -/
def chkText (H : Nat) (static : String) (cls : Std.HashMap Nat String) (ovr : Std.HashMap Nat Ovr) :
    Except String String := do
  let NS := s!"FourColor.N{H}"; let MOD := s!"FourColorGeometry.N{H}"
  let HDR := s!"namespace {NS}\n\nopen FourColor\n"
  let ccls := fun (k : Nat) => if ovr.contains k then "S" else cls.getD k "?"
  let mut out : Array String := #[]
  for b0 in ← blocks static do
    let mut b := b0
    if let some (k, _) := thmNum b s!"theorem c{H}_" then
      -- c<H>_<k>_<i> :
      let X := if ccls k == "R" then "R" else "S"
      if ovr.contains k then continue
      b := b.replace s!"checkDbound2 theRedpart rf{H}" s!"L.checkDbound2L theRedpart rf{X}{H}"
      b := b.replace s!"check2Dbound2 theRedpart rf{H}" s!"L.check2Dbound2L theRedpart rf{X}{H}"
      b := b.replace s!"fast1_{H} (by decide +kernel)" "by decide +kernel"
      b := b.replace s!"fast2_{H} (by decide +kernel)" "by decide +kernel"
      -- proof by an earlier c theorem of another class: recompute
      let tr := b.trimAsciiEnd.toString
      let key := s!":=\n  c{H}_"
      let mut lastK := none; let mut q := 0
      while true do
        match findFrom tr key q with
        | none => break
        | some t => lastK := some t; q := t + 1
      if let some t := lastK then
        let tb := tr.toUTF8
        let (d1, e1) := digitsAt tb (t + key.toUTF8.size)
        if !d1.isEmpty && e1 < tb.size && tb[e1]! == 95 then
          let (d2, e2) := digitsAt tb (e1 + 1)
          if !d2.isEmpty && e2 == tb.size then
            let k2 := d1.toNat!
            if ccls k2 != ccls k || ovr.contains k2 then
              b := sub b.toUTF8 0 t ++ ":=\n  by decide +kernel\n"
      out := out.push b; continue
    let some (k, _) := thmNum b s!"theorem f{H}_" | throw s!"unknown block {(b.take 200).toString}"
    let X := if ccls k == "R" then "R" else "S"
    b := (b.replace s!"hubcapFit theRedpart rf{H} " s!"L.hubcapFitL theRedpart rf{X}{H} ").replace "simp [hubcapFit," "simp [L.hubcapFitL,"
    if let some o := ovr[k]? then
      let pk ← pkOf b H
      match o with
      | .hc box hc =>
        out := out.push (PRE ++ s!"theorem f{H}_{k} :\n    L.hubcapFitL theRedpart rf{if box then "S" else "R"}{H} {pk}\n    {hc} = true := by\n  decide +kernel\n")
      | .split loc j a lo hi klo khi =>
        for (nm, flag, hc, kd) in [("lo", "true", lo, klo), ("hi", "false", hi, khi)] do
          let sp := s!"(Part.splitPart .{loc} {j} {a} {flag} {pk})"
          out := out.push (PRE ++ s!"theorem f{H}_{k}_{nm} :\n    L.hubcapFitL theRedpart rf{if kd == "R" then "R" else "S"}{H} {sp}\n    {hc} = true := by\n  decide +kernel\n")
          if kd == "B" then
            out := out.push (PREZ ++ s!"theorem z{H}_{k}_{nm} :\n    (List.range {H}).all (fun i => L.zeroCheck theRedpart tgtD{H} (Part.rot i {sp})) = true := by\n  decide +kernel\n")
    else out := out.push b
    if cls.getD k "?" == "B" then
      let pk ← pkOf b H
      out := out.push (PREZ ++ s!"theorem z{H}_{k} :\n    (List.range {H}).all (fun i => L.zeroCheck theRedpart tgtD{H} (Part.rot i {pk})) = true := by\n  decide +kernel\n")
  return s!"import {MOD}.Defs\n\nset_option Elab.async false\n\n" ++ HDR ++ "\n" ++ "\n".intercalate out.toList ++ s!"\nend {NS}\n"

/-- stage chk, one Step module -/
def stepText (H : Nat) (t0 : String) (cls : Std.HashMap Nat String) (ovr : Std.HashMap Nat Ovr) :
    Except String String := do
  let NS := s!"FourColor.N{H}"; let MOD := s!"FourColorGeometry.N{H}"; let SL := "S558.slack558"
  let HDR := s!"namespace {NS}\n\nopen FourColor\n"
  let mut t := (t0.replace s!"import FourColor.Present{H}Chk" s!"import {MOD}.Chk").replace s!"import FourColor.Present{H}Step" s!"import {MOD}.Step"
  t := t.replace "import FourColor.KeptTree\n" ""
  -- succeed_by_hubcapH hred(.*?)fH_(\d+)\b
  let key := s!"succeed_by_hubcap{H} hred"; let fk := s!"f{H}_"
  let b := t.toUTF8
  let D3 := "(by decide +kernel)"
  let mut o := ""; let mut pos := 0; let mut i := 0
  while true do
    match findFrom t key i with
    | none => break
    | some st =>
      let a := st + key.toUTF8.size
      -- lazy: first fH_<digits> followed by a non-word char
      let mut q := a; let mut found := none
      while found.isNone do
        match findFrom t fk q with
        | none => break
        | some u =>
          let (d, e) := digitsAt b (u + fk.toUTF8.size)
          if !d.isEmpty && (e ≥ b.size || !isWord b[e]!) then found := some (u, d.toNat!, e) else q := u + 1
      let some (u, k, e) := found | throw "unterminated hubcap step"
      let c := cls.getD k "?"
      let rep ← match ovr[k]? with
        | some (.hc false hc) => pure s!"sbR{H} hred {hc} rfl {D3} {D3} f{H}_{k}"
        | some (.hc true hc) => pure s!"sbB{H} hred {hc} rfl {D3} {D3} f{H}_{k} z{H}_{k}"
        | some (.split loc j a lo hi klo khi) =>
          let half := fun (nm hc kd : String) =>
            if kd == "B" then s!"sbB{H} hred {hc} {D3} {D3} {D3} f{H}_{k}_{nm} z{H}_{k}_{nm}"
            else s!"sbR{H} hred {hc} {D3} {D3} {D3} f{H}_{k}_{nm}"
          pure s!"succeed_by_split .{loc} {j} {a} true {D3} ({half "lo" lo klo}) (fun _ => {half "hi" hi khi})"
        | none =>
          pure ((if c == "R" then s!"sbR{H} hred" else s!"sbB{H} hred") ++ sub b a u ++ s!"f{H}_{k}" ++ (if c == "R" then "" else s!" z{H}_{k}"))
      o := o ++ sub b pos st ++ rep; pos := e; i := e
  t := o ++ sub b pos b.size
  for w in ["succeed_by_split", "succeed_by_similarity", "succeed_by_reducibility"] do
    t := subWord t w s!"NativePres.{w}"
  t := subWord t "SucceedsIn" s!"NativePres.SucceedsIn {SL}"
  t := subWord t "Successful" s!"NativePres.Successful {SL}"
  t := (t.replace "namespace FourColor\n" HDR).replace "end FourColor\n" s!"end {NS}\n"
  if (t.splitOn s!"import {MOD}").length == 1 then t := s!"import {MOD}.Defs\n" ++ t
  -- hub 9 is proved with receiver lists only (RecvPres)
  return if H == 9 then t.replace "NativePres." "RecvPres." else t

def topText (H : Nat) (top0 : String) : Except String String := do
  let NS := s!"FourColor.N{H}"; let MOD := s!"FourColorGeometry.N{H}"
  let HDR := s!"namespace {NS}\n\nopen FourColor\n"
  let mut t := top0.replace s!"import FourColor.Present{H}Step" s!"import {MOD}.Step"
  t := (t.replace "namespace FourColor\n" HDR).replace "end FourColor" s!"end {NS}"
  t := t.replace s!"theorem exclude{H} : ExcludedArity (RedpartSound theRedpart) {H}"
    s!"theorem exclude{H} : NativePres.ExcludedArity S558.slack558 (RedpartSound theRedpart) {H}"
  t := t.replace "  apply exclude_arity" "  apply NativePres.exclude_arity"
  unless (t.splitOn "NativePres.ExcludedArity").length > 1 do throw "top: no ExcludedArity"
  return if H == 9 then t.replace "NativePres." "RecvPres." else t

end GenN558

namespace GenN558

/-! ## Proof trees for hub 9/10 leaves (emit_tree.py, chunk_tree.py) and slotting (slottree.py) -/

structure TrCase where
  k : Nat
  X : String
  pk : String
  nodes : Std.HashMap String (Option (String × Nat × Nat))   -- path -> split (nm, j, a) or leaf
  order : Array String
deriving Inhabited

/-- record: `CASE k X pk`, then `S path nm j a` (root: `S nm j a`) and `L path` (root: `L`) -/
def parseDfs (txt : String) : Array TrCase := Id.run do
  let mut out : Array TrCase := #[]
  for l in txt.splitOn "\n" do
    let w := (l.splitOn " ").filter (· != "")
    match w with
    | ["CASE", k, X, pk] => out := out.push { k := k.toNat!, X, pk, nodes := {}, order := #[] }
    | "S" :: rest =>
      let (p, nm, j, a) := match rest with
        | [p, nm, j, a] => (p, nm, j, a)
        | [nm, j, a] => ("", nm, j, a)
        | _ => ("?", "", "0", "0")
      let c := out.back!
      out := out.pop.push { c with nodes := c.nodes.insert p (some (nm, j.toNat!, a.toNat!)), order := c.order.push p }
    | "L" :: rest =>
      let p := match rest with | [p] => p | _ => ""
      let c := out.back!
      out := out.pop.push { c with nodes := c.nodes.insert p none, order := c.order.push p }
    | _ => pure ()
  return out

/-- hubcap file lines `k <hubcap> ChkN` -> k -> hubcap -/
def parseHc (txt : String) : Std.HashMap Nat String := Id.run do
  let mut m := {}
  for l in txt.splitOn "\n" do
    if l.trimAscii.isEmpty then continue
    let k := (l.takeWhile (· != ' ')).toString
    let rest := (l.drop (k.length + 1)).toString
    -- drop the last token
    let ws := rest.splitOn " "
    m := m.insert k.toNat! (" ".intercalate (ws.dropLast))
  return m

inductive Ent where
  | one (i : Nat) (v : String)
  | two (i j : Nat) (v : String)

def entries (hc : String) : Array Ent := Id.run do
  let toks := (hc.splitOn " ").toArray
  let mut out := #[]
  let mut i := 0
  let clean := fun (t : String) => (t.dropWhile (· == '(')).toString
  while i < toks.size do
    let t := clean toks[i]!
    if t == "Hubcap.one" && i + 2 < toks.size then
      out := out.push (.one toks[i+1]!.toNat! toks[i+2]!); i := i + 3
    else if t == "Hubcap.two" && i + 3 < toks.size then
      out := out.push (.two toks[i+1]!.toNat! toks[i+2]!.toNat! toks[i+3]!); i := i + 4
    else i := i + 1
  return out

/-- Python sort key (-len(p), p) on paths of H/L -/
def pathLt (a b : String) : Bool := if a.length != b.length then a.length > b.length else a < b

def emitTree (H : Nat) (NS : String) (c : TrCase) (hc : String) : String := Id.run do
  let es := entries hc
  let part := fun (path : String) => Id.run do
    let mut q := c.pk
    let cs := path.toList
    for i in [0:cs.length] do
      let pre := String.ofList (cs.take i)
      if let some (some (nm, j, a)) := c.nodes[pre]? then
        q := s!"(Part.splitPart .{nm} {j} {a} {if cs[i]! == 'L' then "true" else "false"} {q})"
    return q
  let PRE := "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 1000000 in\n"
  let mut out : Array String := #[s!"import FourColorGeometry.N{H}.Defs\n\nset_option Elab.async false\n\nnamespace FourColor.N{H}\n\nopen FourColor\n"]
  let D := "(by decide +kernel)"
  for path in c.order.qsort pathLt do
    let Q := part path
    let pf ← match c.nodes[path]? with
      | some none =>
        let mut cs : Array String := #[]; let mut seen : Std.HashMap String String := {}
        let mut i := 0
        for e in es do
          i := i + 1
          let cn := s!"c{H}_{c.k}_r{path}_{i}"
          let st := match e with
            | .one a v => s!"L.checkDbound2L theRedpart rf{c.X}{H}\n      (hubcapRot {H} {a} {Q}) {v}"
            | .two a b v => s!"L.check2Dbound2L theRedpart rf{c.X}{H}\n      (hubcapRot {H} {a} {Q}) (hubSubn {H} {b} {a}) {v}"
          if let some prev := seen[st]? then cs := cs.push prev; continue
          seen := seen.insert st cn; cs := cs.push cn
          out := out.push (PRE ++ s!"theorem {cn} :\n    {st} = true :=\n  by decide +kernel\n")
        let csu := cs.foldl (fun (acc : Array String) x => if acc.contains x then acc else acc.push x) #[]
        out := out.push (PRE ++ s!"theorem f{H}_{c.k}_r{path} :\n    L.hubcapFitL theRedpart rf{c.X}{H} {Q}\n    {hc} = true := by\n  simp [L.hubcapFitL, {", ".intercalate csu.toList}]\n")
        pure s!"sbR{H} hred {hc} {D} {D} {D} f{H}_{c.k}_r{path}"
      | some (some (nm, j, a)) =>
        pure s!"{NS}.succeed_by_split .{nm} {j} {a} true {D} (t{H}_{c.k}_r{path}L hred) (fun _ => t{H}_{c.k}_r{path}H hred)"
      | none => pure "?"
    out := out.push s!"theorem t{H}_{c.k}_r{path} (hred : RedpartSound theRedpart) \{p₀ : Part} :\n    {NS}.SucceedsIn S558.slack558 p₀\n      {Q} :=\n  {pf}\n"
  out := out.push s!"end FourColor.N{H}\n"
  return "\n".intercalate out.toList

/-- chunk_tree.py: leaf checks into `Tr<k>_P<i>` modules of at most N blocks -/
def chunkTree (H : Nat) (base s : String) (N : Nat := 120) : Except String (Array (String × String)) := do
  let key := "open FourColor\n"
  let some i := findFrom s key 0 | throw "no open"
  let b := s.toUTF8; let he := i + key.toUTF8.size
  let head := sub b 0 he
  let body := (sub b he b.size).replace s!"end FourColor.N{H}\n" ""
  -- (?m)^(?=set_option maxRecDepth|theorem tH_)
  let bl := (splitPieces body [ "set_option maxRecDepth", s!"theorem t{H}_" ]).filter (!·.trimAscii.isEmpty)
  let mut leaves : Array (Array String) := #[]; let mut tree : Array String := #[]; let mut cur : Array String := #[]
  for x in bl do
    if x.startsWith s!"theorem t{H}_" then tree := tree.push x; continue
    cur := cur.push x
    if (x.splitOn s!"theorem f{H}_").length > 1 then leaves := leaves.push cur; cur := #[]
  unless cur.isEmpty do throw "dangling leaf blocks"
  if leaves.foldl (· + ·.size) 0 ≤ N then return #[(base, s)]
  let mut parts : Array (Array (Array String)) := #[]; let mut p : Array (Array String) := #[]
  for l in leaves do
    if p.size > 0 && p.foldl (· + ·.size) 0 + l.size > N then parts := parts.push p; p := #[]
    p := p.push l
  if p.size > 0 then parts := parts.push p
  let mut out : Array (String × String) := #[]; let mut imps := ""
  for i in [0:parts.size] do
    let nm := s!"{base}_P{i+1}"
    out := out.push (nm, head ++ "\n" ++ String.join (parts[i]!.toList.map fun l => String.join l.toList) ++ s!"\nend FourColor.N{H}\n")
    imps := imps ++ s!"import FourColorGeometry.N{H}.{nm}\n"
  let h2 := head.replace s!"import FourColorGeometry.N{H}.Defs\n" imps
  return out.push (base, h2 ++ "\n" ++ String.join tree.toList ++ s!"\nend FourColor.N{H}\n")
where
  /-- byte-exact re.split with a multiline zero-width lookahead at line starts -/
  splitPieces (s : String) (pres : List String) : Array String := Id.run do
    let b := s.toUTF8
    let mut cuts : Array Nat := #[0]
    let mut i := 0
    while i < b.size do
      let lineStart := i == 0 || b[i - 1]! == 10
      if lineStart && i > 0 && pres.any (fun p => sub b i (min b.size (i + p.toUTF8.size)) == p) then cuts := cuts.push i
      -- jump to next line start
      match findFrom s "\n" i with
      | some n => i := n + 1
      | none => i := b.size
    cuts := cuts.push b.size
    let mut out := #[]
    for j in [0:cuts.size - 1] do out := out.push (sub b cuts[j]! cuts[j+1]!)
    return out

/-- slottree.py on texts: leaf `fH_k` of a Step replaced by `thm hred` (+ import), its c/f/z checks dropped from Chk -/
def slotStep (H k : Nat) (step imp thm : String) : Option String := Id.run do
  let tail := s!"rfl (by decide +kernel) (by decide +kernel) f{H}_{k}"
  let b := step.toUTF8
  let mut i := 0
  let mut hit := none
  while true do
    match findFrom step tail i with
    | none => break
    | some t =>
      let e := t + tail.toUTF8.size
      if e ≥ b.size || !isWord b[e]! then hit := some (t, e); break
      i := t + 1
  let some (t, e) := hit | return none
  -- last `sbR<H> hred` before t
  let key := s!"sbR{H} hred"
  let mut st := none; let mut q := 0
  while true do
    match findFrom step key q with
    | none => break
    | some u => if u < t then st := some u; q := u + 1 else break
  let some s0 := st | return none
  let t2 := sub b 0 s0 ++ s!"{thm} hred" ++ sub b e b.size
  let im := s!"import {imp}\n"
  return some (if (t2.splitOn im).length > 1 then t2 else im ++ t2)

def slotChk (H k : Nat) (chk : String) : Option String := Id.run do
  let bl := chunkTree.splitPieces chk ["set_option maxRecDepth"]
  let isK := fun (x : String) => Id.run do
    for pre in [s!"theorem c{H}_{k}", s!"theorem f{H}_{k}", s!"theorem z{H}_{k}"] do
      let xb := x.toUTF8
      let mut i := 0
      while true do
        match findFrom x pre i with
        | none => break
        | some t =>
          let mut e := t + pre.toUTF8.size
          -- (_\d+)? then " :"
          if e < xb.size && xb[e]! == 95 then
            let (d, e2) := digitsAt xb (e + 1)
            if !d.isEmpty then e := e2
          if sub xb e (min xb.size (e + 2)) == " :" then return true
          i := t + 1
    return false
  let keep := bl.filter (!isK ·)
  if bl.size - keep.size < 2 then return none
  let last := keep.back!
  let keep := if (last.splitOn "end FourColor").length > 1 then keep else keep.pop.push (last ++ s!"\nend FourColor.N{H}\n")
  return some (String.join keep.toList)

end GenN558

namespace GenN558

/-- Split an Em558 output `Fix<H>_<k>` into part modules of N leaf theorems + the tree -/
def chunkFix (H : Nat) (base t : String) (N : Nat := 100) : Except String (Array (String × String)) := do
  let some i := findFrom t "set_option maxRecDepth" 0 | throw "no blocks"
  let b := t.toUTF8
  let head := sub b 0 i; let body := sub b i b.size
  let key := "set_option maxRecDepth 100000 in\ntheorem fix"
  let mut jj := none; let mut q := 0
  while true do
    match findFrom body key q with
    | none => break
    | some u => jj := some u; q := u + 1
  let some j := jj | throw "no fix theorem"
  let bb := body.toUTF8
  let leaves := sub bb 0 j; let tree := sub bb j bb.size
  let sep := "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem "
  -- re.split with a lookahead (not line-anchored)
  let lb := leaves.toUTF8
  let mut cuts : Array Nat := #[0]; let mut r := 0
  while true do
    match findFrom leaves sep r with
    | none => break
    | some u =>
      if u > 0 then cuts := cuts.push u
      r := u + 1
  cuts := cuts.push lb.size
  let mut blocks : Array String := #[]
  for x in [0:cuts.size - 1] do
    let s := sub lb cuts[x]! cuts[x+1]!
    if !s.trimAscii.isEmpty then blocks := blocks.push s
  let ns := s!"namespace FourColor.N{H}\nopen FourColor\n\n"
  let mut out : Array (String × String) := #[]; let mut imps : Array String := #[]
  let mut a := 0
  while a < blocks.size do
    let nm := s!"{base}_P{a / N + 1}"; imps := imps.push nm
    out := out.push (nm, s!"import FourColorGeometry.N{H}.Defs\n\n" ++ ns ++ String.join (blocks.extract a (a + N)).toList ++ s!"end FourColor.N{H}\n")
    a := a + N
  let hb := head.toUTF8
  let some d0 := findFrom head "/-!" 0 | throw "no doc"
  let some d1 := findFrom head "-/" 0 | throw "no doc end"
  let doc := sub hb d0 (d1 + 2)
  out := out.push (base, String.join (imps.toList.map fun m => s!"import FourColorGeometry.Fix.{m}\n") ++ "\n" ++ doc ++ "\n" ++ ns ++ tree ++ "\n")
  return out

/-- S558/Slack.lean: the donor list = the static Discharge's `slackDrules`, renamed -/
def slackText (discharge : String) : Except String String := do
  let key := "def slackDrules : List Part :=\n"
  let some i := findFrom discharge key 0 | throw "no slackDrules"
  let some e := findFrom discharge "]\n" i | throw "no end of slackDrules"
  let blk := (sub discharge.toUTF8 i (e + 1)).replace "def slackDrules" "def slack558"
  return "import FourColor.Part\n\n/-! Donor rules of the 558 list (exact donors of the share558 bundle, one per mirror pair, port orientation; copied from the v558 static Discharge.lean slackDrules). -/\n\nnamespace FourColor.S558\nopen FourColor\n\nset_option maxRecDepth 100000 in\n" ++ blk ++ "\n\nend FourColor.S558\n"

end GenN558
