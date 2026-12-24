module

public import Plan.Glue

@[expose] public section

/-!
# The side conditions of a contraction

Compiled search, not part of the proof: the kernel checks everything found here. Only core Lean, so that it can be precompiled.
-/
namespace Plan
open Tool

structure Cf where
  m : Nat
  nL : Array Nat
  ni : Array Nat
  E : Array Nat
  F : Array Nat
  ring : Array Nat
  k : Nat
  nF : Nat
  fid : Array Nat

def Cf.of (d : CData) : Cf :=
  { m := d.m, nL := d.nL, ni := d.niL, E := d.eL, F := d.faceL, ring := d.ringL, k := d.ringL.size, nF := d.nF, fid := d.faceOf }

namespace Cf
def inner (C : Cf) (y : Nat) : Bool := C.E[y]! != y
def fC (C : Cf) (y : Nat) : Nat := C.ni[C.E[y]!]!
def fpath (C : Cf) : Nat → Nat → Nat → Bool
  | i, y, y2 => if y == y2 then true else match i with
    | 0 => false
    | i + 1 => if !C.inner y then false else C.fpath i (C.fC y) y2
def sameF (C : Cf) (y y2 : Nat) : Bool := y < C.m && y2 < C.m && (C.fpath C.m y y2 || C.fpath C.m y2 y)
def kernelNe (C : Cf) (a b : Nat) : Bool :=
  a < C.m && b < C.m && ((C.k ≤ C.F[a]! && C.F[b]! != C.F[a]!) || (C.k ≤ C.F[b]! && C.F[a]! != C.F[b]!))
def known (C : Cf) (pr : List (Nat × Nat)) (a b : Nat) : Bool :=
  C.kernelNe a b || pr.any fun (u, v) => (C.sameF a u && C.sameF b v) || (C.sameF a v && C.sameF b u)
def apart (C : Cf) (pr : List (Nat × Nat)) (r r' : Nat) : Bool :=
  C.k ≤ C.F[r]! && (List.range C.m).all fun d => C.F[d]! != C.F[r]! || C.known pr C.ni[d]! r'
def factOK (C : Cf) (pr : List (Nat × Nat)) (u v : Nat) (j : List Nat) : Bool :=
  if !(u < C.m && v < C.m) then false
  else if j == [0] then C.kernelNe u v
  else match j with
  | [1, d1, d2] => d1 < C.m && d2 < C.m && d1 != d2 && C.sameF d1 d2 && C.sameF u C.ni[d1]! && C.sameF v C.ni[d2]!
  | [2, p, x, q] => p < C.m && x < C.m && q < C.m && C.inner x && C.sameF u p && C.sameF q v &&
      C.sameF C.ni[p]! x && C.sameF C.ni[x]! C.ni[q]! && C.known pr p x && C.known pr x C.ni[q]! &&
      C.known pr C.ni[q]! p && C.known pr p C.nL[x]! && C.known pr p C.nL[C.E[x]!]!
  | [3, p, x, y, q] =>
      let b := C.ni[q]!
      C.k ≤ C.F[x]! && C.k ≤ C.F[y]! && C.sameF u p && C.sameF q v && C.sameF C.ni[p]! x && C.sameF C.ni[x]! y && C.sameF C.ni[y]! b &&
      C.known pr p x && C.known pr p y && C.known pr p b && C.known pr x y && C.known pr x b && C.known pr y b &&
      C.apart pr y p && C.apart pr x b
  | _ => false
/-- a witness that `u` and `v` lie on different faces, by a ring of four faces -/
def quad (C : Cf) (pr : List (Nat × Nat)) (u v : Nat) : Option (List Nat) := Id.run do
  let on (f : Nat) := (List.range C.m).filter (C.F[·]! == f)
  let ps := (on C.F[u]!).filter (C.sameF u); let qs := (on C.F[v]!).filter (C.sameF · v)
  for p in ps do
    let K1 := C.F[C.ni[p]!]!
    if K1 < C.k then continue
    for x in on K1 do
      let K2 := C.F[C.ni[x]!]!
      if K2 < C.k || K2 == K1 then continue
      for y in on K2 do
        for q in qs do
          if C.sameF C.ni[y]! C.ni[q]! && C.factOK pr u v [3, p, x, y, q] then return some [3, p, x, y, q]
  return none
end Cf

def labN (al be : List Nat) : Nat → Nat → Nat
  | 0, t => t
  | j + 1, t =>
    let a := labN al be j t
    if a == labN al be j be[j]! then labN al be j al[j]! else a

structure Cert where
  xs : List Nat
  rp : List Nat
  al : List Nat
  be : List Nat
  facts : List (Nat × Nat × List Nat)
  naL : List (Nat × Nat × Nat × Nat)
  naL4 : List (Nat × Nat × Nat × Nat × Nat)
  P : List (Nat × Nat)
  N : List (Nat × Nat)
  frep : Array Nat
  Xd : List Nat
  labs : List Nat
  touched : List Nat

def insSorted (xs : List Nat) (a : Nat) : List Nat := if xs.contains a then xs else (a :: xs).mergeSort (· ≤ ·)

/-- Facts that the pairs `targets` of outer countries differ: by common neighbors, by triangles, by rings of four. -/
def Cf.findFacts (C : Cf) (frep : Array Nat) (targets : List (Nat × Nat)) : Except String (List (Nat × Nat × List Nat)) := do
  let m := C.m; let F := C.F; let ni := C.ni
  let mut facts : List (Nat × Nat × List Nat) := []
  let mut pr : List (Nat × Nat) := []
  for _ in [0:8] do
    if targets.all fun (fa, fb) => C.known pr frep[fa]! frep[fb]! then break
    let mut prog := false
    for fa in [0:C.k] do
      for fb in [fa+1:C.k] do
        if C.known pr frep[fa]! frep[fb]! then continue
        let mut done := false
        for d1 in [0:m] do
          if done then break
          if F[ni[d1]!]! != fa then continue
          for d2 in [0:m] do
            if d2 != d1 && F[ni[d2]!]! == fb && C.sameF d1 d2 then
              let u := frep[fa]!; let v := frep[fb]!
              unless C.factOK pr u v [1, d1, d2] do throw "factOK1"
              facts := facts ++ [(u, v, [1, d1, d2])]; pr := pr ++ [(u, v)]
              prog := true; done := true; break
    for fa in [0:C.k] do
      for fb in [fa+1:C.k] do
        if C.known pr frep[fa]! frep[fb]! || !targets.contains (fa, fb) then continue
        let u := frep[fa]!; let v := frep[fb]!
        let mut done := false
        for pp in [0:m] do
          if done then break
          if F[pp]! != fa then continue
          for x in [0:m] do
            if done then break
            if !C.inner x || !C.sameF ni[pp]! x then continue
            for q in [0:m] do
              if F[q]! == fb && C.sameF ni[x]! ni[q]! && C.factOK pr u v [2, pp, x, q] then
                facts := facts ++ [(u, v, [2, pp, x, q])]; pr := pr ++ [(u, v)]
                prog := true; done := true; break
    -- rings of four faces, only when nothing shorter helps
    if !prog then
      for fa in [0:C.k] do
        for fb in [fa+1:C.k] do
          if C.known pr frep[fa]! frep[fb]! then continue
          if let some j := C.quad pr frep[fa]! frep[fb]! then
            facts := facts ++ [(frep[fa]!, frep[fb]!, j)]; pr := pr ++ [(frep[fa]!, frep[fb]!)]; prog := true
    if !prog then break
  for (fa, fb) in targets do
    unless C.known pr frep[fa]! frep[fb]! do throw s!"missing fact {fa} {fb}"
  return facts

def cert (C : Cf) (X : List (Nat × Nat)) : Except String Cert := do
  let m := C.m; let F := C.F; let E := C.E; let ni := C.ni; let nL := C.nL
  let Xf := X.map fun (a, b) => (C.fid[a]!, C.fid[b]!)
  let mut xs : List Nat := []
  for (a, b) in Xf do
    let ys := (List.range m).filter fun y => C.inner y && F[y]! == a && F[E[y]!]! == b
    if ys.length != 1 then throw s!"xs {a} {b}"
    xs := xs ++ [ys[0]!]
  let touched := (Xf.foldl (fun acc (a, b) => insSorted (insSorted acc a) b) [])
  let Xd := (xs ++ xs.map (E[·]!)).foldl insSorted []
  let rep (f : Nat) : Nat := if f < C.k then C.ring[f]! else
    ((List.range m).find? fun y => F[y]! == f && !Xd.contains y).getD 0
  let rp := touched.map rep
  let tix (t : Nat) := touched.idxOf t
  let al := Xf.map (tix ·.1); let be := Xf.map (tix ·.2)
  let n := xs.length; let p := rp.length
  for i in [0:n] do
    if labN al be i al[i]! == labN al be i be[i]! then throw "not a forest"
  let lab := fun t => labN al be n t
  let frep := (List.range C.nF).toArray.map fun f =>
    if touched.contains f then rep f else if f < C.k then C.ring[f]! else
      ((List.range m).find? fun y => F[y]! == f).getD 0
  let mut targets : List (Nat × Nat) := []
  let need := fun (targets : List (Nat × Nat)) (a b : Nat) => Id.run do
    if C.kernelNe a b then return targets
    let fa := F[a]!; let fb := F[b]!
    let e := (min fa fb, max fa fb)
    return if targets.contains e then targets else targets ++ [e]
  for t in [0:p] do
    for t2 in [t+1:p] do targets := need targets rp[t]! rp[t2]!
  let mut naL : List (Nat × Nat × Nat × Nat) := []
  let mut naL4 : List (Nat × Nat × Nat × Nat × Nat) := []
  for t in [0:p] do
    for t2 in [0:p] do
      if t == t2 || lab t != lab t2 then continue
      let r := rp[t]!; let r2 := rp[t2]!
      if C.k ≤ F[r]! then
        for d in [0:m] do
          if F[d]! == F[r]! && !Xd.contains d then targets := need targets ni[d]! r2
      else if C.k ≤ F[r2]! then pure ()
      else
        let mut found : Option (Nat × Nat) := none
        for px in [0:m] do
          if found.isSome then break
          if !(C.inner px && C.sameF r px) then continue
          for qv in [0:m] do
            if C.sameF r2 qv && C.sameF ni[px]! ni[qv]! && C.k ≤ F[ni[px]!]! then
              found := some (px, qv); break
        match found with
        | some (px, qv) =>
          naL := naL ++ [(r, r2, px, qv)]
          for (a, b) in [(r2, px), (px, ni[qv]!), (ni[qv]!, r2), (r2, nL[px]!), (r2, nL[E[px]!]!)] do
            targets := need targets a b
        | none =>
          -- distance four: A ~ K1 ~ K2 ~ B with inner K1, K2; K2 not next to A, K1 not next to B
          let fA := F[r]!; let fB := F[r2]!
          let mut q4 : Option (Nat × Nat × Nat) := none
          for px in [0:m] do
            if q4.isSome || !(C.inner px && C.sameF r px) then continue
            let K1 := F[ni[px]!]!
            if K1 < C.k || K1 == fA || K1 == fB then continue
            for y1 in [0:m] do
              if q4.isSome || !(F[y1]! == K1 && C.inner y1) then continue
              let K2 := F[ni[y1]!]!
              if K2 < C.k || K2 == fA || K2 == fB || K2 == K1 then continue
              for y2 in [0:m] do
                if !(F[y2]! == K2 && C.inner y2 && C.sameF ni[y2]! r2) then continue
                if (List.range m).any (fun d => F[d]! == K2 && F[ni[d]!]! == fA) then continue
                if (List.range m).any (fun d => F[d]! == K1 && F[ni[d]!]! == fB) then continue
                q4 := some (px, y1, y2); break
          match q4 with
          | none => throw s!"no NA witness (3 or 4) {t} {t2}"
          | some (px, y1, y2) =>
            naL4 := naL4 ++ [(r, r2, px, y1, y2)]
            for (a, b) in [(r, y1), (r, y2), (r, r2), (y1, y2), (y1, r2), (y2, r2)] do
              targets := need targets a b
            for d in [0:m] do
              if F[d]! == F[y2]! then targets := need targets ni[d]! r
              if F[d]! == F[y1]! then targets := need targets ni[d]! r2
  for t in [0:p] do
    for t2 in [0:p] do
      if t != t2 && lab t == lab t2 && C.k ≤ F[rp[t2]!]! && !(C.k ≤ F[rp[t]!]!) then
        for d in [0:m] do
          if F[d]! == F[rp[t2]!]! && !Xd.contains d then targets := need targets ni[d]! rp[t]!
  let facts ← C.findFacts frep targets
  -- ring pairs
  let mut P : List (Nat × Nat) := []
  for t in [0:p] do
    if touched[t]! < C.k then
      let root := ((List.range p).filter (fun t2 => lab t2 == lab t && touched[t2]! < C.k)).map (touched[·]!) |>.foldl min 1000000
      if root != touched[t]! then P := P ++ [(touched[t]!, root)]
  let Ps := P.mergeSort (fun a b => pairLt a b || a == b)
  -- cls f: ring class (Nat) or kernel class (none)
  let cls := fun (f : Nat) => if touched.contains f then
      let r := ((List.range p).filter (fun t2 => lab t2 == lab (tix f) && touched[t2]! < C.k)).map (touched[·]!)
      if r.isEmpty then none else some (r.foldl min 1000000)
    else some f
  let mut Nl : List (Nat × Nat) := []
  for d in [0:m] do
    if !C.inner d || Xd.contains d then continue
    match cls F[d]!, cls F[E[d]!]! with
    | some a, some b => if a < C.k && b < C.k && a != b then Nl := Nl ++ [(a, b)]
    | _, _ => pure ()
  return { xs, rp, al, be, facts, naL, naL4, P := Ps, N := sortDedup Nl, frep, Xd, labs := (List.range p).map lab, touched }

end Plan
