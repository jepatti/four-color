import GenFan
import GenFan3
import GenG0F7
import GenKempe
import GenFiles
import GenF7
/-! Heptagon (F7) even n: the joined proof's class steps from the even search record (records/f7_0.txt, one line per
part: `level split tail codes`, codes = 2 base-62 chars per class sig (#a, #c, #d capped at 4, first y, last two y)).
The target ladder of the even search (rung j = G0 + 6 color copies of the pattern-filtered
lower classes of final level < j; the first rung that wins), and K (the minimal DFA of every class word,
output = part index). Everything here is untrusted: it only writes Lean that the kernel checks. Caches (K, each part's
rung and certificate) live in `.cache/` of the build directory; they are hints only (a wrong cache fails the kernel). -/
namespace GenFan
open Lean

def F7E_MINJ : Nat := 3
def F7E_CAP : Nat := 4

structure UQ where
  ph : Nat
  mx : Nat
  j : Nat
  cnt : List Nat
  fy : Nat          -- 9 = none
  l2 : List Nat
  tl : List Nat
  last : Nat        -- 9 = none
deriving BEq, Hashable, Inhabited

/-- the even word language: words a b (y b)^j X (j ≥ 3), class = (sig3(y), X); keys = (sig, tail), sig = [#a, #c, #d, fy, l2₀, l2₁] -/
def uLang (keys : Array Key) : NFA UQ := Id.run do
  let keyS : Std.HashSet Key := keys.foldl (·.insert ·) {}
  let mut pre : Std.HashSet (List Nat) := {}
  for (_, t) in keys do
    for i in [0:10] do pre := pre.insert (t.take i)
  let pre' := pre
  let step := fun (s : UQ) (c : Nat) => Id.run do
    if c > s.mx || c == s.last then return #[]
    let mx2 := max s.mx (c + 1)
    match s.ph with
    | 0 => return if c == 0 then #[{ s with ph := 1, mx := mx2, j := 0, last := c }] else #[]
    | 1 => return if c == 1 then #[{ s with ph := 2, mx := mx2, j := 0, last := c }] else #[]
    | 2 =>
      let mut out := #[]
      if c != 1 then
        let i := if c == 0 then 0 else if c == 2 then 1 else 2
        let cn := (s.cnt.zipIdx).map fun (v, k) => min (v + (if k == i then 1 else 0)) F7E_CAP
        let l2 := (s.l2 ++ [c]); let l2 := l2.drop (l2.length - 2)
        out := out.push { ph := 3, mx := mx2, j := min (s.j + 1) F7E_MINJ, cnt := cn, fy := (if s.fy == 9 then c else s.fy),
                          l2, tl := s.tl, last := c }
      if s.j ≥ F7E_MINJ && pre'.contains [c] then out := out.push { s with ph := 5, mx := mx2, tl := [c], last := c }
      return out
    | 3 => return if c == 1 then #[{ s with ph := 2, mx := mx2, last := c }] else #[]
    | 5 =>
      let t2 := s.tl ++ [c]
      return if pre'.contains t2 then #[{ s with ph := (if t2.length < 9 then 5 else 6), mx := mx2, tl := t2, last := c }] else #[]
    | _ => return #[]
  return NFA.build #[⟨0, 0, 0, [0, 0, 0], 9, [], [], 9⟩] step
    (fun s => s.ph == 6 && keyS.contains (s.cnt ++ [s.fy] ++ s.l2, s.tl))

def b62 (ch : Char) : Nat :=
  if ch.isDigit then ch.toNat - 48 else if ch.isLower then ch.toNat - 97 + 10 else ch.toNat - 65 + 36
def L2S : Array (List Nat) := #[[0,0],[0,2],[0,3],[2,0],[2,2],[2,3],[3,0],[3,2],[3,3]]
def lett (ch : Char) : Nat := ch.toNat - 97

def f7eDecode (a b : Char) : List Nat :=
  let v := b62 a * 62 + b62 b
  let l2 := L2S[v % 9]!; let v := v / 9
  let fy := if v % 2 == 0 then 0 else 2; let v := v / 2
  let d := v % 5; let v := v / 5; let cc := v % 5; let aa := v / 5
  [aa, cc, d, fy] ++ l2

/-- records/f7_0.txt -> one Win per part (key P<idx>) -/
def f7eLoad (path : String) : IO (Array Win) := do
  let mut out := #[]
  for l in (← IO.FS.readFile path).splitOn "\n" do
    match l.splitOn " " with
    | [lv, sp, t, codes] =>
      let tl := t.toList.map lett
      let cs := codes.toList.toArray
      let keys := (Array.range (cs.size / 2)).map fun k => ((f7eDecode cs[2*k]! cs[2*k+1]!, tl) : Key)
      out := out.push { key := s!"P{out.size}", keys, level := lv.toNat!, split := sp.toNat! }
    | _ => pure ()
  return out

def f7eCls (ws : Array Win) (_canonical : Bool) : NFA Unit := forget (uLang (ws.flatMap (·.keys)))

/-- the even patterns -/
def f7ePat (t : List Nat) (A : List Nat) : String :=
  let p := String.ofList (t.map fun x => if A.contains x then '0' else '1')
  let q := String.ofList (t.map fun x => if A.contains x then '1' else '0')
  if q < p then q else p
def f7ePats (t : List Nat) : Array String := Id.run do
  let mut o := #[]
  for A in [[0, 1], [0, 2], [0, 3]] do
    let p := f7ePat t A
    unless o.contains p do o := o.push p
  return o

/-- kbuild2.py: K = DFA of u_lang(every class), Moore-minimised with output = part index, renumbered BFS from the start -/
def kbuildE (W : Array Win) : KA := Id.run do
  let mut owner : Std.HashMap Key Nat := {}
  for i in [0:W.size] do
    for k in W[i]!.keys do owner := owner.insert k i
  let V := uLang (W.flatMap (·.keys))
  let lab := fun (q : Nat) => let s := V.names[q]!; if s.ph == 6 then owner[(s.cnt ++ [s.fy] ++ s.l2, s.tl)]? else none
  let key := fun (S : Array Nat) => S.qsort (· < ·)
  let s0 := key (V.start.foldl (fun a x => if a.contains x then a else a.push x) #[])
  let mut ids : Std.HashMap (Array Nat) Nat := ({} : Std.HashMap (Array Nat) Nat).insert s0 0
  let mut order := #[s0]; let mut tr : Array (Array Int) := #[]; let mut i := 0
  while i < order.size do
    let S := order[i]!; let mut row := #[]
    for c in [0:4] do
      let mut T : Array Nat := #[]
      for s in S do for j in (V.tr[s]!)[c]! do unless T.contains j do T := T.push j
      if T.isEmpty then row := row.push (-1) else
        let T2 := key T
        match ids[T2]? with
        | some k => row := row.push (k : Int)
        | none => ids := ids.insert T2 order.size; row := row.push (order.size : Int); order := order.push T2
    tr := tr.push row; i := i + 1
  let n := order.size
  let out : Array Int := order.map fun S =>
    let ks := S.filterMap lab
    if ks.isEmpty then -1 else
      (ks.foldl (fun b k => if W[k]!.level < W[b]!.level || (W[k]!.level == W[b]!.level && k < b) then k else b) ks[0]! : Nat)
  let mut c0 : Std.HashMap Int Nat := {}
  let mut cls : Array Nat := #[]
  for o in out do
    match c0[o]? with
    | some v => cls := cls.push v
    | none => c0 := c0.insert o c0.size; cls := cls.push (c0.size - 1)
  repeat
    let mut sig : Std.HashMap (List Int) Nat := {}; let mut nw := #[]
    for s in [0:n] do
      let k : List Int := (cls[s]! : Int) :: (tr[s]!).toList.map fun (t : Int) => if t ≥ 0 then (cls[t.toNat]! : Int) else -1
      match sig[k]? with
      | some v => nw := nw.push v
      | none => sig := sig.insert k sig.size; nw := nw.push (sig.size - 1)
    let done := sig.size == (cls.foldl (fun (a : Std.HashSet Nat) x => a.insert x) {}).size
    cls := nw
    if done then break
  let mut rep : Std.HashMap Nat Nat := {}
  for s in [0:n] do unless rep.contains cls[s]! do rep := rep.insert cls[s]! s
  let mut num : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert cls[0]! 0
  let mut q := #[cls[0]!]; let mut j := 0
  while j < q.size do
    let c := q[j]!; j := j + 1
    for t in tr[rep[c]!]! do
      if t ≥ 0 && !num.contains cls[t.toNat]! then num := num.insert cls[t.toNat]! num.size; q := q.push cls[t.toNat]!
  let m := num.size
  let mut ktr : Array (Array Int) := Array.replicate m #[]
  let mut klab : Array Int := Array.replicate m (-1)
  for (c, k) in num.toArray do
    ktr := ktr.set! k ((tr[rep[c]!]!).map fun (t : Int) => if t ≥ 0 then (num[cls[t.toNat]!]! : Int) else -1)
    klab := klab.set! k out[rep[c]!]!
  return ⟨m, ktr, klab⟩

def kaText (K : KA) : String :=
  s!"{K.n}\n" ++ "\n".intercalate (K.tr.toList.map fun r => " ".intercalate (r.toList.map toString)) ++ "\n" ++
    " ".intercalate (K.lab.toList.map toString) ++ "\n"
def kaParse (t : String) : Option KA := do
  let ls := (t.splitOn "\n").toArray
  let n ← ls[0]!.toNat?
  guard (ls.size ≥ n + 2)
  let pI := fun (s : String) => (s.splitOn " ").toArray.filterMap String.toInt?
  let tr := (Array.range n).map fun k => pI ls[k + 1]!
  let lab := pI ls[n + 1]!
  guard (lab.size == n && tr.all (·.size == 4))
  return ⟨n, tr, lab⟩

def f7eRecPath : String := "records/f7_0.txt"
def f7eEvenPath : String := "F7Link/F7Even.lean"
def f7eCache (root : String) : String := s!"{root}/.cache/f7e"

/-- the even contract-word automaton `F7Link.VallJ` (edges of `VallJE`, accepting states of `VallJ`) -/
def f7eParseVall (txt : String) : IO (Array (Nat × Nat × Nat) × List Nat) := do
  let mut out := #[]
  let mut accs : List Nat := []
  for line in txt.splitOn "\n" do
    if line.startsWith "def VallJE : Edges := [" then
      let body := ((line.splitOn ":= [")[1]!)
      for t in body.splitOn "), (" do
        let t := String.ofList (t.toList.filter fun ch => ch.isDigit || ch == ',')
        match ((t.splitOn ",").filter (· ≠ "")) with
        | [a, c, b] => out := out.push (a.toNat!, c.toNat!, b.toNat!)
        | _ => throw (IO.userError s!"bad VallJ edge {t}")
    if line.startsWith "def VallJ : VA" then
      let lst := ((line.splitOn "[0], [")[1]!.splitOn "]")[0]!
      accs := (parseNats (lst.replace " " "")).toList
  return (out, accs)

def atomicWrite (f t : String) : IO Unit := do
  let tmp := s!"{f}.tmp{← IO.monoNanosNow}"
  IO.FS.writeFile tmp t; IO.FS.rename tmp f

/-! ### Parts (search record lines) and their target ladder -/

/-- the pattern of part `w` that a lower class's tail must share for it to be in the part's target (the
part's `need`; it is one of the part's own patterns, so the second target condition is implied) -/
def f7eNeed (w : Win) : String := f7ePat w.keys[0]!.2 [0, w.split + 1]

/-- the lower classes allowed by pattern `need`, with their (record) levels -/
def f7eFilteredBy (parts : Array Win) (need : String) (below : Nat) : Array (Key × Nat) := Id.run do
  let mut memo : Std.HashMap (List Nat) Bool := {}
  let mut out := #[]
  for v in parts do
    if v.level < below then
      let tk := v.keys[0]!.2
      let ok ← match memo[tk]? with
        | some b => pure b
        | none => do
          let b := (f7ePats tk).contains need
          memo := memo.insert tk b; pure b
      if ok then for k in v.keys do out := out.push (k, v.level)
  return out

def f7eTgt (f : Array (Key × Nat)) (rung : Nat) : Array Win :=
  (f.filter (·.2 < rung)).map fun (k, _) => { key := "", keys := #[k], level := 0, split := 0 }

/-- a context over the parts themselves (only `stepIn` is used: no K) -/
def f7ePartCtx (parts : Array Win) : Ctx :=
  { par := 0, X := "F7EP", W := parts, K := ⟨0, #[], #[]⟩, G0 := forget G0F7, cls := f7eCls, KN := "", CN := "", AN := "",
    vall := #[], vacc := 0, vname := "" }

/-- The ladder for part `i`: the first rung (target = G0 + copies of the `need`-filtered classes of record level
< rung) whose Kempe search wins -/
def f7eLadder (parts : Array Win) (i : Nat) : Except String Nat := Id.run do
  let w := parts[i]!
  let f := f7eFilteredBy parts (f7eNeed w) w.level
  let c := f7ePartCtx parts
  let mut prev : Option Nat := none
  for j in [0:w.level + 1] do
    let n := (f.filter (·.2 < j)).size
    if prev == some n then continue
    prev := some n
    let c' := { c with tgt := some fun _ => f7eTgt f j }
    let (v, _) := GenKempe.solve (stepIn c' i) (emit := false) (early := true)
    if v.startsWith "WIN" then return .ok j
  return .error s!"even part {i}: no rung won"

/-! ### Steps = parts grouped by the target they win against: (rung, need, split); rung 0 (bare G0): (split) -/
structure F7EGroup where
  rung : Nat
  need : String
  split : Nat
  members : Array Nat
deriving Inhabited

def f7eGroups (parts : Array Win) (rungs : Array Nat) : Array F7EGroup := Id.run do
  let mut m : Std.HashMap (Nat × String × Nat) (Array Nat) := {}
  for i in [0:parts.size] do
    let w := parts[i]!; let r := rungs[i]!
    let k := (r, (if r == 0 then "" else f7eNeed w), w.split)
    m := m.insert k ((m.getD k #[]).push i)
  let gs := m.toArray.map fun ((r, nd, sp), ms) => ({ rung := r, need := nd, split := sp, members := ms } : F7EGroup)
  -- order: level (min member level), then rung, split, need
  let lvl := fun (g : F7EGroup) => g.members.foldl (fun a i => min a parts[i]!.level) 1000
  return gs.qsort fun a b =>
    let la := lvl a; let lb := lvl b
    la < lb || (la == lb && (a.rung < b.rung || (a.rung == b.rung && (a.split < b.split ||
      (a.split == b.split && a.need < b.need)))))

def f7eGroupWin (parts : Array Win) (g : F7EGroup) : Win :=
  { key := s!"r{g.rung}s{g.split}{if g.need.isEmpty then "" else "p" ++ g.need}",
    keys := g.members.flatMap (parts[·]!.keys),
    level := g.members.foldl (fun a i => min a parts[i]!.level) 1000, split := g.split }

/-- rung of every part: from `.cache/f7e/rungs_<hash>.txt`, else run every ladder (JOBS at once) and write it -/
def f7eRungs (root : String) (parts : Array Win) (h : UInt64) (jobs : Nat := 1) : IO (Array Nat) := do
  let dir := f7eCache root
  IO.FS.createDirAll dir
  let rf := s!"{dir}/rungs_{h}.txt"
  if ← System.FilePath.pathExists rf then
    let rs := ((← IO.FS.readFile rf).splitOn " ").toArray.filterMap String.toNat?
    if rs.size == parts.size then return rs
  let t0 ← IO.monoMsNow
  let mut rs : Array Nat := Array.replicate parts.size 0
  -- slow (high level) parts first
  let order := (Array.range parts.size).qsort fun a b => parts[a]!.level > parts[b]!.level
  let mut b := 0
  while b < order.size do
    let chunk := order.extract b (b + jobs)
    let ts ← chunk.mapM fun i => IO.asTask (do
      let pf := s!"{dir}/R{i}.txt"
      if ← System.FilePath.pathExists pf then
        if let some r := (← IO.FS.readFile pf).trim.toNat? then return r
      let r ← IO.ofExcept (f7eLadder parts i)
      atomicWrite pf s!"{r}"; return r)
    for (i, t) in chunk.zip ts do rs := rs.set! i (← IO.ofExcept t.get)
    b := b + jobs
    if b % 60 < jobs then IO.println s!"  even ladders {min b order.size}/{order.size} [{(← IO.monoMsNow) - t0} ms]"
  atomicWrite rf (" ".intercalate (rs.toList.map toString))
  return rs

/-- cached certificate path of a step win -/
def f7eCertPath (root : String) (w : Win) : String :=
  s!"{f7eCache root}/G_{w.key}_{hash (toString w.keys.size ++ w.key)}.txt"

/-- certificate size cap (bytes) above which a grouped step is halved: a step's Tree module needs roughly
300x its certificate in RAM (e.g. 35 MB -> >10 GB). Env F7E_CERTCAP overrides. -/
def f7eCap : IO Nat := return ((← IO.getEnv "F7E_CERTCAP").bind String.toNat?).getD 16000000

/-- solve (or read the cached certificate of) step `w` placed at index `i` of `c`; returns its size -/
def f7eCertSize (c : Ctx) (root : String) (i : Nat) (w : Win) : IO Nat := do
  let f := f7eCertPath root w
  if ← System.FilePath.pathExists f then return (← System.FilePath.metadata f).byteSize.toNat
  let cj := { c with W := c.W.set! i w }
  let (v, cTxt) := GenKempe.solve (stepIn cj i)
  unless v.startsWith "WIN" do throw (IO.userError s!"even step {w.key}: no certificate found ({v})")
  atomicWrite f cTxt
  return cTxt.utf8ByteSize

/-- halve step `w` (contiguous key halves, keys suffixed a/b) until each piece's certificate is ≤ cap or a
single class. A piece wins against the same target as its group: the search from fewer start classes
explores a subset (and the kernel checks every piece anyway). -/
partial def f7eSplit (c : Ctx) (root : String) (i : Nat) (cap : Nat) (w : Win) : IO (Array Win) := do
  let sz ← f7eCertSize c root i w
  if sz ≤ cap || w.keys.size ≤ 1 then return #[w]
  let h := w.keys.size / 2
  let wa := { w with keys := w.keys.extract 0 h, key := w.key ++ "a" }
  let wb := { w with keys := w.keys.extract h w.keys.size, key := w.key ++ "b" }
  -- keep a split only if both halves are smaller than the whole (a subset's search can grow: a 14.5 MB
  -- group had halves of 45-60 MB)
  let sa ← f7eCertSize c root i wa; let sb ← f7eCertSize c root i wb
  if max sa sb ≥ sz then return #[w]
  return (← f7eSplit c root i cap wa) ++ (← f7eSplit c root i cap wb)

def mkF7ECtx (root : String := ".") (jobs : Nat := 1) : IO Ctx := do
  let rec_ ← IO.FS.readFile s!"{root}/{f7eRecPath}"
  let parts ← f7eLoad s!"{root}/{f7eRecPath}"
  let rungs ← f7eRungs root parts (hash rec_) jobs
  let gs := f7eGroups parts rungs
  let W0 := gs.map (f7eGroupWin parts)
  let tg0 : Nat → Array Win := fun k =>
    let g := gs[k]!
    if g.rung == 0 then #[] else f7eTgt (f7eFilteredBy parts g.need g.rung) g.rung
  let (vall, accs) ← f7eParseVall (← IO.FS.readFile s!"{root}/{f7eEvenPath}")
  let c0 : Ctx := { par := 0, X := "F7E", W := W0, K := ⟨0, #[], #[]⟩, G0 := forget G0F7, cls := f7eCls, g0N := "G0F7",
                    fam := "heptagon", famW := "heptagon", wordsFile := "F7Link/F7Even.lean", KN := "F7EK", CN := "F7ECover",
                    AN := "F7EAll", vall, vacc := accs.headD 0, vaccs := accs, vname := "VallJ", tgt := some tg0 }
  -- split over-cap groups (JOBS groups at once; cached certificate sizes make this a file-size lookup)
  let cap ← f7eCap
  let mut pieces : Array (Array Win) := Array.replicate W0.size #[]
  let mut b := 0
  while b < W0.size do
    let idx := (Array.range W0.size).extract b (b + jobs)
    let ts ← idx.mapM fun i => IO.asTask (f7eSplit c0 root i cap W0[i]!)
    for (i, t) in idx.zip ts do pieces := pieces.set! i (← IO.ofExcept t.get)
    b := b + jobs
  let mut W : Array Win := #[]; let mut gi : Array Nat := #[]
  for i in [0:W0.size] do
    for w in pieces[i]! do W := W.push w; gi := gi.push i
  let kf := s!"{f7eCache root}/KG_{hash (rec_ ++ toString rungs ++ (if W.size == W0.size then "" else String.join (W.toList.map (·.key ++ " "))))}.txt"
  let Kc : Option KA ← (do if ← System.FilePath.pathExists kf then return kaParse (← IO.FS.readFile kf) else return none)
  let K ← match Kc with
    | some K => pure K
    | none => do let K := kbuildE W; atomicWrite kf (kaText K); pure K
  let giA := gi
  return { c0 with W, K, tgt := some (fun k => tg0 giA[k]!) }

/-- certificate of grouped step `i` (cached in `.cache/f7e/G_<step key>.txt`: a hint only) -/
def f7eCert (c : Ctx) (root : String) (i : Nat) : IO String := do
  let f := f7eCertPath root c.W[i]!
  if ← System.FilePath.pathExists f then return (← IO.FS.readFile f)
  if (minimise (c.cls #[c.W[i]!] true)).accSet.isEmpty then
    throw (IO.userError s!"even step {i}: its class automaton accepts no word")
  let (v, cTxt) := GenKempe.solve (stepIn c i)
  unless v.startsWith "WIN" do throw (IO.userError s!"even step {i} ({c.W[i]!.key}): no certificate found ({v})")
  atomicWrite f cTxt
  return cTxt

/-- the step's computed content; its derivation hints are cached next to the certificate (hints only: the kernel
checks everything), so the step's many modules do not each redo the search -/
def f7eOut (c : Ctx) (root : String) (i : Nat) : IO GenCore.Out := do
  let cTxt ← f7eCert c root i
  let f := s!"{f7eCache root}/H_{c.W[i]!.key}_{hash (toString c.W[i]!.keys.size ++ c.W[i]!.key)}.txt"
  let inTxt := stepIn c i
  if ← System.FilePath.pathExists f then
    match GenCore.compute inTxt cTxt (some (← IO.FS.readFile f)) with
    | .ok o => return o
    | .error _ => pure ()
  let o ← IO.ofExcept (GenCore.compute inTxt cTxt)
  atomicWrite f (GenCore.hintsText o)
  return o

end GenFan

namespace GenFan
open Lean Elab Command GenCore

def f7eLoadStep (i : Nat) : IO Out := do
  let c ← mkF7ECtx
  f7eOut c "." i

syntax (name := f7edata) "f7e_step_data " num : command
@[command_elab f7edata] def elabF7EData : CommandElab := fun stx => do
  let t0 ← IO.monoMsNow
  let o ← f7eLoadStep stx[1].isNatLit?.get!
  liftCoreM (addAll o (← getCurrNamespace))
  let t1 ← IO.monoMsNow
  elabText (files o 0).treeBody
  logInfo m!"f7e_step_data: {o.C.size} summaries, {o.A.size} atoms; generate+add {t1-t0} ms, tree {(← IO.monoMsNow)-t1} ms"

syntax (name := f7epart) "f7e_step_part " num num : command
@[command_elab f7epart] def elabF7EPart : CommandElab := fun stx => do
  let o ← f7eLoadStep stx[1].isNatLit?.get!
  elabText (partJobs (files o 0) stx[2].isNatLit?.get!)

syntax (name := f7efinal) "f7e_step_final " num : command
@[command_elab f7efinal] def elabF7EFinal : CommandElab := fun stx => do
  let o ← f7eLoadStep stx[1].isNatLit?.get!
  elabText (files o 0).finalBody

/-- the shared modules (K, KF, cover, All chunks) by name; J files of step i are `F7E<i>J` (computed alone) -/
def f7eShared (c : Ctx) : Array (String × String) :=
  #[(c.KN, kTxt c), (c.KN ++ "F", kfTxt c)] ++ coverFiles c c.vall c.vacc c.vname ++ allFiles c

def f7eModText (name : String) : IO String := do
  let c ← mkF7ECtx
  if name.startsWith "F7E" && name.endsWith "J" then
    if let some i := (String.ofList ((name.toList.drop 3).dropLast)).toNat? then
      return jTxt c i
  match (f7eShared c).find? (·.1 == name) with
  | some (_, t) => return t
  | none => throw (IO.userError s!"no generated module {name}")

syntax (name := f7emod) "f7e_module " str : command
@[command_elab f7emod] def elabF7EMod : CommandElab := fun stx => do
  elabText (dropImports (← f7eModText stx[1].isStrLit?.get!))

/-- generation phase: every part's target ladder (JOBS at once), the grouped steps' certificates, then the stubs -/
def writeStubsF7E (root : String) (jobs : Nat := 3) : IO Unit := do
  let sym := s!"{root}/FourColorGeometry/Sym"
  let H := HDR
  let t0 ← IO.monoMsNow
  let c ← mkF7ECtx root jobs
  IO.println s!"even: {c.W.size} grouped steps, K {c.K.n} states [{(← IO.monoMsNow) - t0} ms]"
  -- certificates, biggest steps first, JOBS at once
  let order := (Array.range c.W.size).qsort fun a b => c.W[a]!.keys.size > c.W[b]!.keys.size
  let mut b := 0
  while b < order.size do
    let chunk := order.extract b (b + jobs)
    let ts ← chunk.mapM fun i => IO.asTask (f7eCert c root i)
    for t in ts do let _ ← IO.ofExcept t.get
    b := b + jobs
  IO.println s!"even: certificates done [{(← IO.monoMsNow) - t0} ms]"
  b := 0
  while b < order.size do
    let chunk := order.extract b (b + jobs)
    let ts ← chunk.mapM fun i => IO.asTask (f7eOut c root i)
    for t in ts do let _ ← IO.ofExcept t.get
    b := b + jobs
  IO.println s!"even: derivation hints done [{(← IO.monoMsNow) - t0} ms]"
  for i in [0:c.W.size] do
    let o ← f7eOut c root i
    let np := (files o 0).np
    let ln := s!"{c.X}{i}"
    let ns := s!"namespace FourColor.Sym.{ln}\nopen FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse\n"
    let e := s!"end FourColor.Sym.{ln}\n"
    IO.FS.createDirAll s!"{sym}/{ln}"
    writeIfChanged s!"{sym}/{ln}/Tree.lean" ("import FourColorGeometry.Sym.SparseChunk\nimport GenF7E\n" ++ H ++ ns ++ s!"f7e_step_data {i}\n" ++ e)
    for k in [0:np] do
      writeIfChanged s!"{sym}/{ln}/P{k}.lean" (s!"import FourColorGeometry.Sym.{ln}.Tree\n" ++ H ++ ns ++ s!"f7e_step_part {i} {k}\n" ++ e)
    writeIfChanged s!"{sym}/{ln}.lean" (String.join ((List.range np).map (s!"import FourColorGeometry.Sym.{ln}.P{·}\n")) ++ H ++ ns ++ s!"f7e_step_final {i}\n" ++ e)
    let jimp := s!"import FourColorGeometry.Sym.{ln}\nimport FourColorGeometry.Sym.{c.KN}F\nimport FourColorGeometry.Sym.JoinSim\n{if (jTxt c i).contains "Sym.FwdChunk" then "import FourColorGeometry.Sym.FwdChunk\n" else ""}import FourColorGeometry.Sym.{c.g0N}\n"
    writeIfChanged s!"{sym}/{ln}J.lean" (jimp ++ "import GenF7E\n" ++ H ++ s!"f7e_module \"{ln}J\"\n")
  for (m, t) in f7eShared c do
    let imps := String.join (((t.splitOn "\n").filter (·.startsWith "import ")).map (· ++ "\n"))
    writeIfChanged s!"{sym}/{m}.lean" (imps ++ "import GenF7E\n" ++ H ++ s!"f7e_module \"{m}\"\n")
  IO.println s!"even: stubs written [{(← IO.monoMsNow) - t0} ms]"

end GenFan
