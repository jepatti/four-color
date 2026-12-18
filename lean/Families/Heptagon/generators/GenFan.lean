import GenCore
/-! In-Lean version of the n−3 fan class-step generators from our search tools. Inputs: the clean search record `fanclean_<par>.json` (class keys, round, Kempe
split), `vall.json` (contract words) and the per-step Kempe certificates. Everything here is untrusted: it only
writes Lean that the kernel checks. -/
namespace GenFan
open Lean

/-! ### NFA helpers: BFS numbering, then trim to co-reachable states -/
structure NFA (σ : Type) where
  names : Array σ
  tr : Array (Array (Array Nat))
  start : Array Nat
  acc : Array Bool
deriving Inhabited

def NFA.n {σ} (a : NFA σ) : Nat := a.names.size

def NFA.build {σ} [BEq σ] [Hashable σ] [Inhabited σ] (start : Array σ) (step : σ → Nat → Array σ) (accept : σ → Bool) :
    NFA σ := Id.run do
  let mut ids : Std.HashMap σ Nat := {}
  let mut order : Array σ := #[]
  let mut st : Array Nat := #[]
  for s in start do
    match ids[s]? with
    | some k => st := st.push k
    | none => ids := ids.insert s order.size; st := st.push order.size; order := order.push s
  let mut tr : Array (Array (Array Nat)) := #[]
  let mut i := 0
  while i < order.size do
    let s := order[i]!
    let mut row : Array (Array Nat) := #[]
    for c in [0:4] do
      let mut out : Array Nat := #[]
      for t in step s c do
        let k ← match ids[t]? with
          | some k => pure k
          | none => do
            let k := order.size
            ids := ids.insert t k; order := order.push t
            pure k
        unless out.contains k do out := out.push k
      row := row.push (out.qsort (· < ·))
    tr := tr.push row; i := i + 1
  let acc := order.map accept
  -- trim
  let mut rev : Array (Array Nat) := Array.replicate order.size #[]
  for ii in [0:tr.size] do
    for c in [0:4] do
      for j in (tr[ii]!)[c]! do rev := rev.modify j (·.push ii)
  let mut good : Array Bool := acc
  let mut todo : Array Nat := (Array.range order.size).filter (acc[·]!)
  while todo.size > 0 do
    let j := todo.back!; todo := todo.pop
    for i2 in rev[j]! do
      unless good[i2]! do good := good.set! i2 true; todo := todo.push i2
  let keep := (Array.range order.size).filter (good[·]!)
  let mut nw : Array (Option Nat) := Array.replicate order.size none
  for k in [0:keep.size] do nw := nw.set! keep[k]! (some k)
  let tr2 := keep.map fun o => (tr[o]!).map fun l => l.filterMap (nw[·]!)
  return ⟨keep.map (order[·]!), tr2, st.filterMap (nw[·]!), keep.map (acc[·]!)⟩

def NFA.accSet {σ} (a : NFA σ) : Array Nat := (Array.range a.n).filter (a.acc[·]!)

/-- disjoint union (nfa.union): states (k, i) -/
def union (ns : Array (NFA Unit)) : NFA (Nat × Nat) :=
  let starts := Id.run do
    let mut s := #[]
    for k in [0:ns.size] do
      for i in ns[k]!.start do s := s.push (k, i)
    return s
  NFA.build starts (fun (k, i) c => ((ns[k]!.tr[i]!)[c]!).map (k, ·)) (fun (k, i) => ns[k]!.acc[i]!)

def forget {σ} (a : NFA σ) : NFA Unit := { a with names := a.names.map fun _ => () }

/-- dfamin.minimise: subset construction, Moore refinement, rebuilt through NFA.build over class ids -/
def minimise {σ} (V : NFA σ) : NFA Nat := Id.run do
  let key := fun (S : Array Nat) => S.qsort (· < ·)
  let s0 := key (V.start.foldl (fun a x => if a.contains x then a else a.push x) #[])
  let mut ids : Std.HashMap (Array Nat) Nat := ({} : Std.HashMap (Array Nat) Nat).insert s0 0
  let mut order : Array (Array Nat) := #[s0]
  let mut tr : Array (Array Int) := #[]
  let mut i := 0
  while i < order.size do
    let S := order[i]!
    let mut row : Array Int := #[]
    for c in [0:4] do
      let mut T : Array Nat := #[]
      for s in S do
        for j in (V.tr[s]!)[c]! do unless T.contains j do T := T.push j
      if T.isEmpty then row := row.push (-1) else
        let T2 := key T
        match ids[T2]? with
        | some k => row := row.push (k : Int)
        | none => ids := ids.insert T2 order.size; row := row.push (order.size : Int); order := order.push T2
    tr := tr.push row; i := i + 1
  let n := order.size
  let acc := order.map fun S => S.any (V.acc[·]!)
  let mut cls : Array Nat := acc.map fun a => if a then 1 else 0
  repeat
    let mut sig : Std.HashMap (List Int) Nat := {}
    let mut nw : Array Nat := #[]
    for s in [0:n] do
      let k : List Int := (cls[s]! : Int) :: (tr[s]!).toList.map fun (t : Int) => if t ≥ 0 then (cls[t.toNat]! : Int) else -1
      match sig[k]? with
      | some v => nw := nw.push v
      | none => sig := sig.insert k sig.size; nw := nw.push (sig.size - 1)
    let nold := (cls.foldl (fun (a : Std.HashSet Nat) x => a.insert x) {}).size
    cls := nw
    if sig.size == nold then break
  let mut rep : Std.HashMap Nat Nat := {}
  for s in [0:n] do unless rep.contains cls[s]! do rep := rep.insert cls[s]! s
  let cls' := cls; let tr' := tr; let rep' := rep
  return NFA.build #[cls'[0]!] (fun q c => let t := (tr'[rep'[q]!]!)[c]!; if t ≥ 0 then #[cls'[t.toNat]!] else #[])
    (fun q => acc[rep'[q]!]!)

/-- ren(n, pm): read color c as pm[c] -/
def ren {σ} (a : NFA σ) (pm : Array Nat) : NFA Nat :=
  NFA.build a.start (fun i c => (a.tr[i]!)[pm[c]!]!) (fun i => a.acc[i]!)

/-! ### trace_nfa (trace2.py): states (v, c) and FIN -/
structure Trace where
  n : Nat
  start : Array Nat
  fin : Nat
  tr : Array (Array (Array Nat))      -- tr[i][e], e = 1..3 (index 0 unused)
  names : Array (Option (Nat × Nat))  -- none = FIN

def traceNfa {σ} (V : NFA σ) : Trace := Id.run do
  let mut ids : Std.HashMap (Option (Nat × Nat)) Nat := {}
  let mut names : Array (Option (Nat × Nat)) := #[]
  let mut start := #[]
  for s in V.start do
    for v in (V.tr[s]!)[0]! do
      let x := some (v, 0)
      match ids[x]? with
      | some k => start := start.push k
      | none => ids := ids.insert x names.size; start := start.push names.size; names := names.push x
  let fin := match ids[(none : Option (Nat × Nat))]? with
    | some k => k
    | none => names.size
  if !ids.contains none then ids := ids.insert none fin; names := names.push none
  let mut tr : Array (Array (Array Nat)) := #[]
  let mut i := 0
  while i < names.size do
    let mut row : Array (Array Nat) := #[#[], #[], #[], #[]]
    match names[i]! with
    | none => pure ()
    | some (v, c) =>
      for e in [1:4] do
        let c2 := c ^^^ e
        for v2 in (V.tr[v]!)[c2]! do
          let x := some (v2, c2)
          let k ← match ids[x]? with
            | some k => pure k
            | none => do let k := names.size; ids := ids.insert x k; names := names.push x; pure k
          row := row.modify e (·.push k)
        if e == c && V.acc[v]! then row := row.modify e (·.push fin)
    tr := tr.push row; i := i + 1
  return ⟨names.size, start, fin, tr, names⟩

def ser (t : Trace) : String := Id.run do
  let mut lines : Array String := #[]
  for i in [0:t.n] do
    for e in [1:4] do
      for j in (t.tr[i]!)[e]! do lines := lines.push s!"{i} {e} {j}"
  return s!"{t.n} {t.start.size} {t.fin} {lines.size}\n{" ".intercalate (t.start.toList.map toString)}\n" ++
    "\n".intercalate lines.toList ++ "\n"

/-! ### G0Fan (g0fan.py) -/
def g0step (s : List Nat) (c : Nat) : Array (List Nat) := Id.run do
  let C := [0, 1, 2, 3]; let mut out := #[]
  match s with
  | [0] => for h in C do for f2 in C do for f3 in C do
      if f2 != h && f3 != h && f3 != f2 && c != f2 && c != f3 then out := out.push [1, h, f2, f3]
  | [1, h, f2, f] =>
      if c != f then
        for g in C do if g != h && g != f && c != g then out := out.push [1, h, f2, g]
        out := out.push [2, h, f2, f]
  | [2, h, f2, fk] => if c != fk && c != h then out := out.push [3, h, f2]
  | [3, h, f2] => if c != h then out := out.push [4, h, f2]
  | [4, h, f2] => if c != h then for f0 in C do if f0 != h && f0 != c then out := out.push [5, h, f2, f0]
  | [5, h, f2, f0] => if c != f0 then out := out.push [6, h, f2, f0]
  | [6, h, f2, f0] => if c != f0 then for f1 in C do
        if f1 != h && f1 != f0 && f1 != f2 && f1 != c then out := out.push [7, f2, f1]
  | [7, f2, f1] => if c != f1 && c != f2 then out := out.push [8]
  | _ => pure ()
  return out
def G0Fan : NFA (List Nat) := NFA.build #[[0]] g0step (· == [8])

/-! ### class_nfa (fanrun.py), CAP = 1, B = 0 -/
structure CS where
  ph : Nat             -- 0 B0, 1 Y, 2 B, 3 YT, 4 T, 5 ACC
  mp : List Nat
  cnt : List Nat
  tpi : Nat
  tpt : List Nat
deriving BEq, Hashable, Inhabited

abbrev Key := List Nat × List Nat    -- (sig, tail)

def classNfa (par : Nat) (keys : Array Key) (canonical : Bool := true) : NFA CS := Id.run do
  let TL := if par == 0 then 8 else 9
  let keyS : Std.HashSet Key := keys.foldl (·.insert ·) {}
  let mut pref : Std.HashSet (List Nat) := {}
  let mut sigs : Std.HashSet (List Nat) := {}
  for (sg, t) in keys do
    sigs := sigs.insert sg
    for i in [0:TL+1] do pref := pref.insert (t.take i)
  let pref' := pref; let sigs' := sigs
  let inc := fun (cnt : List Nat) (x : Nat) => (cnt.zipIdx).map fun (v, i) => min (v + (if i == x then 1 else 0)) 1
  let step := fun (s : CS) (c : Nat) => Id.run do
    let (x, mp) := match s.mp.idxOf? c with
      | some x => (x, s.mp)
      | none => (s.mp.length, s.mp ++ [c])
    if s.mp.idxOf? c == none && canonical && c != x then return #[]
    let res : Array CS := match s.ph with
      | 1 => if x == 0 then #[] else #[⟨2, mp, inc s.cnt x, s.tpi, []⟩]
      | 0 => if x == 0 then #[⟨1, mp, s.cnt, s.tpi, []⟩] else #[]
      | 2 => if x == 0 then #[⟨3, mp, s.cnt, s.tpi, []⟩] else #[]
      | 3 => Id.run do
          let mut out := #[]
          if x != 0 then
            out := out.push ⟨2, mp, inc s.cnt x, s.tpi, []⟩
            if s.tpi ≥ 2 && sigs'.contains s.cnt && pref'.contains [x] then out := out.push ⟨4, mp, s.cnt, 0, [x]⟩
          return out
      | 4 =>
          let t2 := s.tpt ++ [x]
          if !pref'.contains t2 then #[]
          else if t2.length == TL then (if keyS.contains (s.cnt, t2) then #[⟨5, [], [], 0, []⟩] else #[])
          else #[⟨4, mp, s.cnt, 0, t2⟩]
      | _ => #[]
    -- step2: entering B from an int-tp phase counts a y (capped at 2)
    return res.map fun r => if r.ph == 2 && s.ph ≤ 3 then { r with tpi := min (s.tpi + 1) 2 } else r
  return NFA.build #[⟨0, [], [0, 0, 0, 0], 0, []⟩] step (·.ph == 5)

/-! ### fanlib text helpers (no packed leaves) -/
def L := GenCore.L
def LL (xs : Array Nat) : String := "[" ++ ", ".intercalate (xs.toList.map L) ++ "]"
partial def stGo (it : Array (Nat × Array Nat)) (lo hi : Nat) : String :=
  if hi == lo then ".nil" else if hi - lo == 1 then s!"(.leaf {L it[lo]!.1} {LL it[lo]!.2})"
  else let mid := (lo + hi) / 2
    s!"(.node {L it[mid]!.1} {stGo it lo mid} {stGo it mid hi})"
def st (items : Array (Nat × Array Nat)) : String :=
  let it := items.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.toList < b.2.toList)); stGo it 0 it.size
def pyL (xs : Array Nat) : String := "[" ++ ", ".intercalate (xs.toList.map toString) ++ "]"
def sortN (xs : Array Nat) : Array Nat := xs.qsort (· < ·)
def COL (c : Nat) : String := #["c0", "c1", "c2", "c3"][c]!
def HDR : String := "set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option Elab.async false\nset_option linter.all false\n"
def ALLP : Array String := #["123", "132", "213", "231", "312", "321"]
def PM : Array (Array Nat) := #[#[0,1,2,3], #[0,1,3,2], #[0,2,1,3], #[0,2,3,1], #[0,3,1,2], #[0,3,2,1]]
def SKIP (sp : Nat) : Nat := sp + 1

/-! ### the record -/
structure Win where
  key : String
  keys : Array Key
  level : Nat
  split : Nat
  cap : Nat := 1
deriving Inhabited

def k2n (kn : String) : Key :=
  match kn.splitOn "|" with
  | [a, b] => (a.toList.map (fun ch => ch.toNat - 48), b.toList.map fun ch => ch.toNat - 97)
  | _ => ([], [])

def loadWins (path : String) : IO (Array Win) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let rec_ ← IO.ofExcept (j.getObjValAs? (Array Json) "rec")
  let mut sp : Std.HashMap String Nat := {}
  for r in rec_ do
    if let .ok k := r.getObjValAs? String "key" then
      if let .ok s := r.getObjValAs? Nat "split" then sp := sp.insert k s
  let lv ← IO.ofExcept (j.getObjVal? "level")
  let obj ← IO.ofExcept lv.getObj?
  let mut g : Std.HashMap (Nat × Nat) (Array String) := {}
  for ⟨k, v⟩ in obj.toArray do
    let r ← IO.ofExcept v.getNat?
    let key := (r - 1, sp[k]!)
    g := g.insert key ((g.getD key #[]).push k)
  let gs := g.toArray.qsort (fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2))
  return gs.map fun ((lv, s), ks) =>
    let ks := ks.qsort (· < ·)
    ⟨s!"L{lv}s{s}", ks.map k2n, lv, s, 1⟩

/-! ### K (kbuild.py): minimal DFA of all class words, output = class index (lowest level wins) -/
structure KA where
  n : Nat
  tr : Array (Array Int)
  lab : Array Int

def kbuild (cls : Array Win → Bool → NFA Unit) (W : Array Win) : KA := Id.run do
  let comps := W.map fun w => cls #[w] true
  let V := union comps
  let lab := fun (q : Nat) => let (k, i) := V.names[q]!; if comps[k]!.acc[i]! then some k else none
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

end GenFan

/-! ### Emission -/
namespace GenFan
open Lean

def pyLI (xs : Array Int) : String := "[" ++ ", ".intercalate (xs.toList.map toString) ++ "]"

/-- everything one parity needs, computed once -/
structure Ctx where
  par : Nat
  X : String
  W : Array Win
  K : KA
  G0 : NFA Unit
  /-- canonical (or not) class words of a list of WINs -/
  cls : Array Win → Bool → NFA Unit
  g0N : String := "G0Fan"
  fam : String := "n-3 fan"
  famW : String := "fan"
  wordsFile : String := "FanWords.lean"
  KN : String
  CN : String
  AN : String
  vall : Array (Nat × Nat × Nat)
  vacc : Nat
  vname : String
  /-- several accepting states of the contract-word automaton (empty: just `vacc`) -/
  vaccs : List Nat := []
  /-- per-step target override (heptagon even: the ladder's pattern-filtered lower classes); none = every lower WIN -/
  tgt : Option (Nat → Array Win) := none

def Ctx.plev (c : Ctx) (n : Nat) : Nat := c.W[n]!.level
def Ctx.LMAX (c : Ctx) : Nat := (c.W.foldl (fun a w => max a w.level) 0) + 1
def Ctx.par' (c : Ctx) : String := if c.par == 0 then "even" else "odd"

def accRows (c : Ctx) (maxlev : Nat) : Array (Nat × Array Nat) := Id.run do
  let mut out := #[]
  for q in [0:c.K.n] do
    let l := c.K.lab[q]!
    if l ≥ 0 && c.plev l.toNat < maxlev then out := out.push (q, #[l.toNat])
  return out

def kTxt (c : Ctx) : String := Id.run do
  let mut pre : Std.HashMap Nat (Array Nat) := {}
  let mut keys : Array Nat := #[]
  for q in [0:c.K.n] do
    for cc in [0:4] do
      let q2 := (c.K.tr[q]!)[cc]!
      if q2 ≥ 0 then
        let k := 4 * q2.toNat + cc
        unless pre.contains k do keys := keys.push k
        pre := pre.insert k ((pre.getD k #[]).push q)
  let rows := keys.map fun k => (k, sortN (pre[k]!))
  let acc := String.join ((List.range c.LMAX).map fun j0 => let j := j0 + 1
    s!"/-- accepting states of WINs of level < {j} -/\ndef acc{j} : ST := {st (accRows c j)}\n")
  return s!"import FourColorGeometry.Sym.JoinCover
/-! Generated by GenFan: shared key automaton of the {c.fam} {c.par'}-n proof ({c.K.n} states). -/
{HDR}namespace FourColor.Sym.{c.KN}
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
def KR : ST := {st rows}
def K : KA := ⟨KR, [0]⟩
theorem K_wf : wf K.KR = true := by decide +kernel
" ++ acc ++ s!"end FourColor.Sym.{c.KN}\n"

def kfTxt (c : Ctx) : String := Id.run do
  let mut KF := #[]
  for q in [0:c.K.n] do
    for cc in [0:4] do
      let q2 := (c.K.tr[q]!)[cc]!
      if q2 ≥ 0 then KF := KF.push (4 * q + cc, #[q2.toNat])
  let mut G0T := #[]
  for v in [0:c.G0.n] do
    for cc in [0:4] do
      let t := (c.G0.tr[v]!)[cc]!
      unless t.isEmpty do G0T := G0T.push (4 * v + cc, sortN t)
  return s!"import FourColorGeometry.Sym.{c.KN}
import FourColorGeometry.Sym.JoinFast
import FourColorGeometry.Sym.{c.g0N}
/-! Generated by GenFan: forward trees of the shared key automaton and of {c.g0N} (successor oracle). -/
{HDR}namespace FourColor.Sym.{c.KN}
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
def KF : ST := {st KF}
def G0T : ST := {st G0T}
theorem hKF : ckKF KF K.KR = true := by decide +kernel
theorem hG0 : ckG0 G0T {c.g0N}.V0 = true := by decide +kernel
end FourColor.Sym.{c.KN}
"

/-- cover files: name -> text -/
def coverFiles (c : Ctx) (edges : Array (Nat × Nat × Nat)) (vacc : Nat) (vname : String) : Array (String × String) := Id.run do
  let inv : Array (Array Nat) := PM.map fun p => (Array.range 4).map fun x => p.idxOf x
  let mut E : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for (a, cc, b) in edges do E := E.insert a ((E.getD a #[]).push (cc, b))
  let g0s := sortN (c.G0.start.foldl (fun a x => if a.contains x then a else a.push x) #[])
  let st0 : Nat × Array Nat × Array Int := (0, g0s, PM.map fun _ => 0)
  let mut seen : Std.HashMap (Nat × Array Nat × Array Int) Nat := ({} : Std.HashMap _ _).insert st0 0
  let mut order := #[st0]; let mut i := 0
  let mut nx : Array (Array (Nat × Nat × Nat)) := #[]
  while i < order.size do
    let (a, g, ks) := order[i]!
    let mut row := #[]
    for (cc, b) in E.getD a #[] do
      let mut g2 : Array Nat := #[]
      for x in g do for j in (c.G0.tr[x]!)[cc]! do unless g2.contains j do g2 := g2.push j
      let g3 := sortN g2
      let k2 : Array Int := (ks.zipIdx).map fun (k, n) => if k ≥ 0 then (c.K.tr[k.toNat]!)[(inv[n]!)[cc]!]! else -1
      let y := (b, g3, k2)
      let j ← match seen[y]? with
        | some j => pure j
        | none => do seen := seen.insert y order.size; order := order.push y; pure (order.size - 1)
      row := row.push (cc, b, j)
    nx := nx.push row; i := i + 1
  let ents : Array String := (order.zipIdx).map fun ((a, g, ks), i) =>
    let S := g.toList.map (fun x => (0, x)) ++ ((ks.zipIdx).toList.filterMap fun (k, n) => if k ≥ 0 then some (n + 1, k.toNat) else none)
    let sS := "[" ++ ", ".intercalate (S.map fun (cc, v) => s!"({L cc}, {L v})") ++ "]"
    let sN := "[" ++ ", ".intercalate ((nx[i]!).toList.map fun (cc, b, j) => s!"({COL cc}, {L b}, {L j})") ++ "]"
    s!"⟨{L a}, {sS}, {sN}⟩"
  let rec et (lo hi : Nat) (fuel : Nat) : String :=
    match fuel with
    | 0 => ""
    | f + 1 => if hi == lo then ".nil" else if hi - lo == 1 then s!"(.leaf {L lo} {ents[lo]!})"
      else let mid := (lo + hi) / 2
        s!"(.node {L mid} {et lo mid f} {et mid hi f})"
  let BLK := 400; let NB := (ents.size + BLK - 1) / BLK
  let blocks := (Array.range NB).map fun k => et (k * BLK) (min ents.size ((k + 1) * BLK)) 64
  let MODB := 700000
  let mut dmods : Array (Array Nat) := #[]; let mut cur : Array Nat := #[]; let mut sz := 0
  for k in [0:NB] do
    let e := blocks[k]!
    if cur.size > 0 && sz + e.length > MODB then dmods := dmods.push cur; cur := #[]; sz := 0
    cur := cur.push k; sz := sz + e.length
  dmods := dmods.push cur
  let CH := s!"{HDR}namespace FourColor.Sym.{c.CN}\nopen FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot\n"
  let mut out : Array (String × String) := #[]
  for m in [0:dmods.size] do
    out := out.push (s!"{c.CN}D{m}", "import FourColorGeometry.Sym.JoinCoverChunk\n" ++ CH ++
      String.join ((dmods[m]!).toList.map fun k =>
        let b := blocks[k]!
        let b := if b.startsWith "(" then ((b.drop 1).dropEnd 1).toString else b
        s!"def B{k} : ETree := {b}\n") ++ s!"end FourColor.Sym.{c.CN}\n")
  -- inner nodes, post-order
  let rec bt (lo hi : Nat) (inner : Array (String × Nat × String × String)) (fuel : Nat) :
      String × Array (String × Nat × String × String) :=
    match fuel with
    | 0 => ("", inner)
    | f + 1 => if hi - lo == 1 then (s!"B{lo}", inner) else
      let mid := (lo + hi) / 2
      let (l, inner) := bt lo mid inner f
      let (r, inner) := bt mid hi inner f
      let nm := s!"N{inner.size}"
      (nm, inner.push (nm, mid * BLK, l, r))
  let (top, inner) := bt 0 NB #[] 64
  let VJE := ", ".intercalate (edges.toList.map fun (a, cc, b) => s!"({a}, {COL cc}, {b})")
  out := out.push (s!"{c.CN}T", s!"import FourColorGeometry.Sym.{c.KN}F\n" ++
    String.join ((List.range dmods.size).map (s!"import FourColorGeometry.Sym.{c.CN}D{·}\n")) ++
    s!"/-! Generated by GenFan: the contract-word automaton {vname} (copied verbatim from {c.wordsFile}) is covered by {c.g0N} and
the 6 color copies of the shared key automaton with all accepting states ({ents.size} macro-states in {NB} blocks). -/
" ++ CH ++ s!"def VallJE : Edges := [{VJE}]
def VallJ : VA := ⟨VallJE, [0], [{if c.vaccs.isEmpty then toString vacc else ", ".intercalate (c.vaccs.map toString)}]⟩
" ++ String.join (inner.toList.map fun (nm, p, l, r) => s!"def {nm} : ETree := .node {L p} {l} {r}\n") ++
    s!"def T : ETree := {top}
abbrev O := kOrc3 {c.g0N}.V0 1 {c.KN}.K {c.KN}.acc{c.LMAX} {c.KN}.G0T {c.KN}.hG0
abbrev rf : IEnt → Bool := rowF O VallJ T
end FourColor.Sym.{c.CN}
")
  let NPC := 2
  for m in [0:NPC] do
    out := out.push (s!"{c.CN}P{m}", s!"import FourColorGeometry.Sym.{c.CN}T\n" ++ CH ++
      String.join (((List.range NB).filter (· % NPC == m)).map fun k => s!"theorem r_B{k} : B{k}.rows.all rf = true := by decide +kernel\n") ++
      s!"end FourColor.Sym.{c.CN}\n")
  out := out.push (c.CN, String.join ((List.range NPC).map (s!"import FourColorGeometry.Sym.{c.CN}P{·}\n")) ++ CH ++
    String.join (inner.toList.map fun (nm, _, l, r) => s!"theorem r_{nm} : {nm}.rows.all rf = true := rows_node r_{l} r_{r}\n") ++
    s!"theorem coverR : T.rows.all rf = true := r_{top}
theorem coverS : stF O VallJ T [0] = true := by decide +kernel
end FourColor.Sym.{c.CN}
")
  return out

/-- gen_all.py (CH = 40) -/
def allFiles (c : Ctx) : Array (String × String) := Id.run do
  let n := c.W.size; let CHN := 40
  let chunks := (Array.range ((n + CHN - 1) / CHN)).map fun k => (Array.range n).filter (fun i => i / CHN == k)
  let LEVS := sortN ((Array.range n).foldl (fun a i => if a.contains (c.plev i) then a else a.push (c.plev i)) #[])
  let hl := LEVS.filter (· > 0)
  let HLOWT := fun (lv : Nat) (cs : String) =>
    s!"(hlow{lv} : ∀ u, ({c.KN}.K.va (accOf {c.KN}.acc{lv})).Acc u → ∃ c' ∈ lower {cs} {lv}, ∃ a : EdgePerm, c'.Vf.Acc (u.map a))"
  let chain := fun (items : List String) =>
    String.join (items.map (s!"(List.forall_mem_cons.2 ⟨{·}, ")) ++ "(List.forall_mem_nil _)" ++ String.join (items.map fun _ => "⟩)")
  let mut out := #[]
  for ci in [0:chunks.size] do
    let ch := chunks[ci]!.toList
    out := out.push (s!"{c.AN}C{ci}", String.join (ch.map (s!"import FourColorGeometry.Sym.{c.X}{·}J\n")) ++
      s!"/-! Generated by GenFan: chunk {ci} of the {c.fam} part classes. -/
{HDR}namespace FourColor.Sym.{c.AN}
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
def ks{ci} : List KCls := [{", ".intercalate (ch.map (s!"{c.X}{·}.cls"))}]
theorem sim{ci} : ∀ k ∈ ks{ci}, SimOK {c.KN}.K k := {chain (ch.map (s!"{c.X}{·}.simOK"))}
theorem step{ci} (cs : List Cls) {" ".intercalate (hl.toList.map (HLOWT · "cs"))} :
    ∀ k ∈ ks{ci}, StepP {c.g0N}.V0 cs k.toCls :=
  {chain (ch.map fun i => s!"{c.X}{i}.stepP cs" ++ (if c.plev i > 0 then s!" hlow{c.plev i}" else ""))}
end FourColor.Sym.{c.AN}
")
  let rec app : List String → String
    | [] => ""
    | [x] => x
    | x :: xs => s!"(List.forall_mem_append.2 ⟨{x}, {app xs}⟩)"
  let ksdef := " ++ (".intercalate ((List.range chunks.size).map (s!"ks{·}")) ++ String.join ((List.range (chunks.size - 1)).map fun _ => ")")
  out := out.push (c.AN, String.join ((List.range chunks.size).map (s!"import FourColorGeometry.Sym.{c.AN}C{·}\n")) ++
    s!"import FourColorGeometry.Sym.{c.CN}
/-! Generated by GenFan: {n} part classes of the {c.fam} {c.par'}-n record joined into one all-length statement. -/
{HDR}namespace FourColor.Sym.{c.AN}
open FourColor Color FourColor.Sym FourColor.Sym.Sparse FourColor.Sym.Quot
def ks : List KCls := {ksdef}
theorem hsim : ∀ k ∈ ks, SimOK {c.KN}.K k := {app ((List.range chunks.size).map (s!"sim{·}"))}
" ++ String.join ((hl.toList ++ [c.LMAX]).map fun lv => s!"theorem hacc{lv} : ckAcc ks {lv} {c.KN}.acc{lv} = true := by decide +kernel\n") ++
    String.join (hl.toList.map fun lv => s!"theorem hlow{lv} : ∀ u, ({c.KN}.K.va (accOf {c.KN}.acc{lv})).Acc u → ∃ c' ∈ lower (ks.map KCls.toCls) {lv}, ∃ a : EdgePerm, c'.Vf.Acc (u.map a) :=\n  low_of_mem {c.KN}.K_wf hsim hacc{lv}\n") ++
    s!"theorem hstep : ∀ k ∈ ks, StepP {c.g0N}.V0 (ks.map KCls.toCls) k.toCls :=
  {app ((List.range chunks.size).map fun ci => s!"(step{ci} (ks.map KCls.toCls) {" ".intercalate (hl.toList.map (s!"hlow{·}"))})")}
/-- **H** ({c.fam} {c.par'} n): every trace of a contract word of `VallJ` lies in the Kempe co-closure of the
extending traces of `G0Fan.V0`. -/
theorem H : ∀ et, WordTr {c.CN}.VallJ et → KempeCoclosure (GoodTr {c.g0N}.V0) et :=
  coclosure_of_chunks {c.KN}.K_wf hsim hstep hacc{c.LMAX} {c.CN}.O {c.CN}.coverS {c.CN}.coverR
end FourColor.Sym.{c.AN}
")
  return out

end GenFan

namespace GenFan
open Lean

/-- J modules: tables with more rows than this check `FwdOK` in chunks of `FWD_M` rows -/
def FWD_ROWS : Nat := 400
def FWD_M : Nat := 20

/-- The J file of class step `part`. -/
def jTxt (c : Ctx) (part : Nat) : String := Id.run do
  let w := c.W[part]!; let Lv := w.level; let sp := w.split; let s := SKIP sp
  let br := #[1, 2, 3].filter (· ≠ s)
  let H : Nat → Nat := fun x => if x == 0 then 0 else if x == s then 1 else if x == br[0]! then 2 else 3
  let gR := s!"EdgePerm.e{H 1}{H 2}{H 3}"
  let Vf := minimise (c.cls #[w] true)
  let Wt := traceNfa Vf
  let fj := match c.tgt with | some f => f part | none => c.W.filter (·.level < Lv)
  let M? : Option (NFA Nat) := if fj.isEmpty then none else some (minimise (c.cls fj true))
  let CP : Array (NFA Nat) := match M? with | some M => PM.map (ren M ·) | none => #[]
  let U := union (#[forget c.G0] ++ CP.map forget)
  let Gt := traceNfa U
  let ln := s!"{c.X}{part}"
  -- Q: product of K and M
  let mut Q : Std.HashMap Nat (Array Nat) := {}
  if let some M := M? then
    let mut seen : Std.HashSet (Nat × Nat) := ({} : Std.HashSet _).insert (0, M.start[0]!)
    let mut todo := #[(0, M.start[0]!)]
    while todo.size > 0 do
      let (q, i) := todo.back!; todo := todo.pop
      unless (Q.getD i #[]).contains q do Q := Q.insert i ((Q.getD i #[]).push q)
      for d in [0:4] do
        let q2 := (c.K.tr[q]!)[d]!
        for i2 in (M.tr[i]!)[d]! do
          if q2 ≥ 0 && !seen.contains (q2.toNat, i2) then seen := seen.insert (q2.toNat, i2); todo := todo.push (q2.toNat, i2)
  -- tabB
  let mut tabB : Array (Nat × Array Nat) := #[]
  for gi in [0:Gt.n] do
    match Gt.names[gi]! with
    | none => pure ()
    | some (v, cc) =>
      let (k, i) := U.names[v]!
      if k == 0 then tabB := tabB.push (gi, #[32 * i + H cc])
      else
        let i := CP[k-1]!.names[i]!; let pm := PM[k-1]!
        let pi := (Array.range 4).map fun z => H (pm.idxOf z)
        let comp := 1 + ALLP.idxOf s!"{pi[1]!}{pi[2]!}{pi[3]!}"
        tabB := tabB.push (gi, #[32 * i + 4 * comp + H cc])
  let qk := (Array.range c.K.n).filter fun q => c.K.lab[q]! == (part : Int)
  -- co-reachable from qk in K
  let mut pre : Std.HashMap Nat (Array Nat) := {}
  for q in [0:c.K.n] do
    for d in [0:4] do
      let q2 := (c.K.tr[q]!)[d]!
      if q2 ≥ 0 then pre := pre.insert q2.toNat ((pre.getD q2.toNat #[]).push q)
  let mut co : Std.HashSet Nat := qk.foldl (·.insert ·) {}
  let mut todo := qk
  while todo.size > 0 do
    let q := todo.back!; todo := todo.pop
    for p in pre.getD q #[] do
      unless co.contains p do co := co.insert p; todo := todo.push p
  -- sim: product of K and Vf
  let mut sim : Std.HashMap Nat (Array Nat) := {}
  let mut seen2 : Std.HashSet (Nat × Nat) := ({} : Std.HashSet _).insert (0, Vf.start[0]!)
  let mut todo2 := #[(0, Vf.start[0]!)]
  while todo2.size > 0 do
    let (q, i) := todo2.back!; todo2 := todo2.pop
    if co.contains q then unless (sim.getD q #[]).contains i do sim := sim.insert q ((sim.getD q #[]).push i)
    for d in [0:4] do
      let q2 := (c.K.tr[q]!)[d]!
      for i2 in (Vf.tr[i]!)[d]! do
        if q2 ≥ 0 && !seen2.contains (q2.toNat, i2) then seen2 := seen2.insert (q2.toNat, i2); todo2 := todo2.push (q2.toNat, i2)
  let VT := Id.run do
    let mut o := #[]
    for v in [0:Vf.n] do
      for cc in [0:4] do
        let t := (Vf.tr[v]!)[cc]!
        unless t.isEmpty do o := o.push (4 * v + H cc, sortN t)
    return o
  let tabF := (Wt.names.zipIdx).filterMap fun (x, i) => x.map fun (v, cc) => s!"({v}, {COL (H cc)}, {i})"
  let Wf := Wt.fin; let Gf := Gt.fin
  let KN := c.KN
  let CHUNK := 3000
  let mut bounds := #[0]; let mut acc := 0
  for (gi, codes) in tabB do
    let deg := (Gt.tr[gi]!)[1]!.size + (Gt.tr[gi]!)[2]!.size + (Gt.tr[gi]!)[3]!.size
    if acc ≥ CHUNK then bounds := bounds.push gi; acc := 0
    acc := acc + codes.size * max deg 1
  bounds := bounds.push (Gt.n + 1)
  let rs := (Array.range (bounds.size - 1)).map fun k => (bounds[k]!, bounds[k+1]!)
  let RS := "[" ++ ", ".intercalate (rs.toList.map fun (a, b) => s!"({a}, {b})") ++ "]"
  let BWDS := String.join ((rs.zipIdx).toList.map fun ((a, b), i) =>
    s!"theorem bwd_{i} : ckRange O Nx G {Gf} tabB {a} {b} = true := by decide +kernel\n")
  let BWDP := String.join ((List.range rs.size).map (s!"(List.forall_mem_cons.2 ⟨bwd_{·}, ")) ++ "(List.forall_mem_nil _)" ++
    String.join ((List.range rs.size).map fun _ => "⟩)")
  let hlow := if Lv > 0 then
    s!"(hlow : ∀ u, ({KN}.K.va (accOf {KN}.acc{Lv})).Acc u → ∃ c' ∈ lower cs {Lv}, ∃ a : EdgePerm, c'.Vf.Acc (u.map a))" else ""
  let hl := if M?.isSome then s!"(fun u hu => hlow u (fsim fsimOK hMw {KN}.hKF hu))" else "(fun u ⟨s, hs, _⟩ => absurd hs (List.not_mem_nil))"
  -- forward check: one kernel decision, or (for a table of more than FWD_ROWS rows) row chunks of FWD_M rows
  -- joined by `fwdOK_of_chunks` (FourColorGeometry/Sym/FwdChunk.lean; one decision over 865 rows needed > 13 GB)
  let FWDI := if tabF.size ≤ FWD_ROWS then "" else "\nimport FourColorGeometry.Sym.FwdChunk"
  let FWD := if tabF.size ≤ FWD_ROWS then s!"theorem fwdOK : FwdOK cls.toCls.Vf W Ws {Wf} tabF := by decide +kernel\n"
    else Id.run do
      let n := (tabF.size + FWD_M - 1) / FWD_M
      let mut o := s!"theorem fwd_s : FwdStart cls.toCls.Vf Ws tabF := by decide +kernel\n"
      for k in [0:n] do
        o := o ++ s!"theorem fwd_{k} : FwdRows cls.toCls.Vf W {Wf} tabF ((tabF.drop ({k} * {FWD_M})).take {FWD_M}) := by decide +kernel\n"
      let P := String.join ((List.range n).map (s!"(List.forall_mem_cons.2 ⟨fwd_{·}, ")) ++ "(List.forall_mem_nil _)" ++
        String.join ((List.range n).map fun _ => "⟩)")
      return o ++ s!"theorem fwdOK : FwdOK cls.toCls.Vf W Ws {Wf} tabF := fwdOK_of_chunks {FWD_M} {n} (by decide) (by decide) fwd_s {P}\n"
  let (MRs, MFs, Mst, MAs, Qs, FSIM) := match M? with
    | some M => Id.run do
      let mut mr : Std.HashMap Nat (Array Nat) := {}
      for i in [0:M.n] do
        for cc in [0:4] do
          for i2 in (M.tr[i]!)[cc]! do mr := mr.insert (4 * i2 + cc) ((mr.getD (4 * i2 + cc) #[]).push i)
      let mut mf := #[]
      for i in [0:M.n] do
        for cc in [0:4] do
          let t := (M.tr[i]!)[cc]!
          unless t.isEmpty do mf := mf.push (4 * i + cc, sortN t)
      return (st (mr.toArray.map fun (k, v) => (k, sortN v)), st mf, pyL (sortN M.start),
        st ((sortN M.accSet).map (·, #[0])), st (Q.toArray.map fun (i, v) => (i, sortN v)),
        s!"theorem fsimOK : ckFsim Mk {KN}.K MaccT {KN}.KF {KN}.acc{Lv} Q = true := by decide +kernel\n")
    | none => (".nil", ".nil", "[]", ".nil", ".nil", "")
  return s!"import FourColorGeometry.Sym.{ln}
import FourColorGeometry.Sym.{KN}F
import FourColorGeometry.Sym.JoinSim{FWDI}
import FourColorGeometry.Sym.{c.g0N}
/-! Generated by GenFan: {c.fam} {c.par'} n, part {part} = class cap {w.cap} {w.key} (level {Lv}, split {sp}; target: {fj.size} lower classes). -/
{HDR}namespace FourColor.Sym.{ln}
open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse FourColor.Sym.Quot
def VT : ST := {st VT}
def SIM : ST := {st (sim.toArray.map fun (q, v) => (q, sortN v))}
def cls : KCls := ⟨VT, {pyL (sortN Vf.start)}, {pyL (sortN Vf.accSet)}, {gR}, {pyL qk}, SIM, {gR}, {Lv}⟩
def tabF : List (ℕ × Color × ℕ) := [{", ".intercalate tabF.toList}]
def tabB : ST := {st tabB}
{FWD}theorem simOK : SimOK {KN}.K cls := by unfold SimOK; decide +kernel
def MR : ST := {MRs}
def MF : ST := {MFs}
def Mk : KA := ⟨MR, {Mst}⟩
def MaccT : ST := {MAs}
def Q : ST := {Qs}
theorem hMw : wf MR = true := by decide +kernel
theorem hMKF : ckKF MF Mk.KR = true := by decide +kernel
{FSIM}def O : Orc (comps {c.g0N}.V0 cls.toCls.h Mk (accOf MaccT)) := kOrc2 {c.g0N}.V0 cls.toCls.h Mk MaccT
def Nx : Nxt (comps {c.g0N}.V0 cls.toCls.h Mk (accOf MaccT)) := kNxt2 {c.g0N}.V0 cls.toCls.h Mk MaccT MF {KN}.G0T hMKF {KN}.hG0
def RS : List (ℕ × ℕ) := {RS}
theorem bwdS : ckStart O Gs tabB = true := by decide +kernel
theorem bwdC : ckCov G RS = true := by decide +kernel
{BWDS}theorem bwdOK : ckBwd2 O Nx G Gs {Gf} tabB = true := ckBwd2_of_ranges RS bwdS bwdC {BWDP}
theorem gf_not_start : {Gf} ∉ Gs := by decide +kernel
/-- **The class step** of {c.famW} class {w.key} (cap {w.cap}). -/
theorem stepP (cs : List Cls) {hlow} : StepP {c.g0N}.V0 cs cls.toCls :=
  stepP_gen _ _ fwdOK check bwdOK gf_not_start {hl}
end FourColor.Sym.{ln}
"

/-- gen_g0fan.py: Sym/G0Fan.lean -/
def g0Txt : String := Id.run do
  let A := G0Fan
  let mut edges := #[]
  for i in [0:A.n] do
    for cc in [0:4] do
      for j in (A.tr[i]!)[cc]! do edges := edges.push (i, cc, j)
  let nch := (edges.size + 399) / 400
  let mut out := #["import FourColorGeometry.Sym.Classes",
    s!"/-! Generated by GenFan: the hand-named extension automaton of the n-3 fan, rotated frame ({A.n} states, {edges.size} edges).",
    "CHECKED in Python against brute-force extendability at n = 9..12.",
    "Soundness (every accepted word extends) is LEAN-PROVEN in G0FanSound.lean. -/",
    "set_option maxRecDepth 100000", "namespace FourColor.Sym.G0Fan", "open FourColor Color FourColor.Sym"]
  for k in [0:nch] do
    out := out.push (s!"def E{k} : Edges := [" ++ ", ".intercalate ((edges.extract (400*k) (400*k+400)).toList.map fun (i, cc, j) => s!"({i}, {COL cc}, {j})") ++ "]")
  out := out.push ("def E : Edges := " ++ " ++ ".intercalate ((List.range nch).map (s!"E{·}")))
  out := out.push s!"def V0 : VA := ⟨E, {pyL (sortN A.start)}, {pyL (sortN A.accSet)}⟩"
  out := out.push "end FourColor.Sym.G0Fan"
  return "\n".intercalate out.toList ++ "\n"

/-! ### contract-word automata (gen_vall.py): closed form, in the rotated frame (word starts at stretch position 3)
VE: even n >= 12, reducer JE:  B (y B)^m  ha hb hc  B p1 p2, m >= 3
VO: odd n >= 13, reducer R1:   B (y B)^j  t0 X t2 X  hb hc  B p1 p2, j >= 2 (X = position k-2 = h_a) -/
def sortEdges (E : Array (Nat × Nat × Nat)) : Array (Nat × Nat × Nat) :=
  let lt := fun (x y : Nat × Nat × Nat) => x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 < y.2.2)))
  let E := E.qsort lt
  E.foldl (fun acc e => if acc.size > 0 && acc.back! == e then acc else acc.push e) #[]

def vallVE : Array (Nat × Nat × Nat) := Id.run do
  let mut E : Array (Nat × Nat × Nat) := #[(0, 0, 1), (1, 1, 2), (2, 0, 3), (4, 0, 5), (6, 0, 7), (8, 0, 7)]
  let ACC := 40
  let A := fun c => 10 + c; let Bq := fun c => 14 + c; let Cq := 18; let D := 19; let Ee := fun c => 20 + c
  for y in [1, 2, 3] do
    E := E ++ #[(3, y, 4), (5, y, 6), (7, y, 8), (7, y, A y)]
    for hb in [1, 2, 3] do if hb != y then E := E.push (A y, hb, Bq hb)
    for hc in [1, 2, 3] do if hc != y then E := E.push (Bq y, hc, Cq)
    E := E.push (D, y, Ee y)
    for p2 in [1, 2, 3] do if p2 != y then E := E.push (Ee y, p2, ACC)
  E := E.push (Cq, 0, D)
  return sortEdges E

def vallVO : Array (Nat × Nat × Nat) := Id.run do
  let mut E : Array (Nat × Nat × Nat) := #[(0, 0, 1), (1, 1, 2), (2, 0, 3), (4, 0, 5), (6, 0, 5)]
  let ACC := 40
  let T0 := fun c => 8 + c; let S := fun c => 12 + c; let S2 := fun c => 16 + c; let S3 := fun c => 20 + c
  let S4 := fun c => 24 + c; let S5 := 28; let S6 := 29; let S7 := fun c => 30 + c
  for y in [1, 2, 3] do
    E := E ++ #[(3, y, 4), (5, y, 6), (5, y, T0 y)]
    for X in [1, 2, 3] do if X != y then E := E.push (T0 y, X, S X)
    for t2 in [0, 1, 2, 3] do if t2 != y then E := E.push (S y, t2, S2 y)
    E := E.push (S2 y, y, S3 y)
    for hb in [1, 2, 3] do if hb != y then E := E.push (S3 y, hb, S4 hb)
    for hc in [1, 2, 3] do if hc != y then E := E.push (S4 y, hc, S5)
    E := E.push (S6, y, S7 y)
    for p2 in [1, 2, 3] do if p2 != y then E := E.push (S7 y, p2, ACC)
  E := E.push (S5, 0, S6)
  return sortEdges E

def fanCls (par : Nat) (ws : Array Win) (canonical : Bool) : NFA Unit :=
  forget (classNfa par (ws.flatMap (·.keys)) canonical)

def mkCtx (par : Nat) (cleanPath : String) : IO Ctx := do
  let W ← loadWins cleanPath
  let E := if par == 0 then "E" else "O"
  return { par, X := "F" ++ E, W, K := kbuild (fanCls par) W, G0 := forget G0Fan, cls := fanCls par,
           KN := s!"Fan{E}K", CN := s!"Fan{E}Cover", AN := s!"Fan{E}All",
           vall := if par == 0 then vallVE else vallVO, vacc := 40, vname := if par == 0 then "VE" else "VO" }

/-- the contract-word automaton `name` ("VE" or "VO"), accepting state 40 (no file is read) -/
def loadVall (_path : String) (name : String) : IO (Array (Nat × Nat × Nat) × Nat) :=
  return (if name == "VE" then vallVE else vallVO, 40)

def parityFiles (c : Ctx) (vallPath : String) : IO (Array (String × String)) := do
  let _ := vallPath
  let mut out := #[(c.KN, kTxt c), (c.KN ++ "F", kfTxt c)] ++ coverFiles c c.vall c.vacc c.vname ++ allFiles c
  for i in [0:c.W.size] do out := out.push (s!"{c.X}{i}J", jTxt c i)
  return out

end GenFan
