module


@[expose] public section

/-!
# From the table of configurations to their maps

Compiled, not part of the proof: the kernel checks that every map made here is well formed. The darts are the corners of the
triangles between the countries of a configuration.
-/
namespace Tool

structure RConf where
  n : Nat
  r : Nat
  adj : Array (List Nat)
deriving Inhabited

def RConf.of (x : Nat × List (List Nat)) : RConf :=
  { n := x.1 + x.2.length, r := x.1, adj := Array.replicate (x.1 + 1) [] ++ x.2.toArray }

def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLt as bs)

/-- Inner triangles, each rotated to start at its least vertex, sorted (shell.tris / conf). -/
def tris (c : RConf) : Array (List Nat) := Id.run do
  let mut T : Array (List Nat) := #[]
  for v in [c.r+1 : c.n+1] do
    let ns := c.adj[v]!
    let L := ns.length
    for i in [0:L] do
      let t := [v, ns[i]!, ns[(i+1) % L]!]
      let m := t.foldl min t[0]!
      let k := t.idxOf m
      let t' := t.drop k ++ t.take k
      unless T.contains t' do T := T.push t'
  return T.qsort lexLt

structure CData where
  m : Nat
  nL : Array Nat
  niL : Array Nat
  eL : Array Nat
  faceL : Array Nat
  ringL : Array Nat
  nF : Nat
  faceOf : Array Nat   -- faceOf[v], v = 1..n
deriving Inhabited

def tnext (t : List Nat) (w : Nat) : Nat := t[(t.idxOf w + 1) % 3]!
def tprev (t : List Nat) (w : Nat) : Nat := t[(t.idxOf w + 2) % 3]!

def conf (c : RConf) : CData := Id.run do
  let T := tris c
  let mut darts : Array (List Nat × Nat) := #[]
  for t in T do
    for w in t do darts := darts.push (t, w)
  let idx (d : List Nat × Nat) : Nat := darts.findIdx? (· == d) |>.getD 0
  let N := darts.map fun (t, w) => idx (t, tprev t w)
  -- tri_by_edge.setdefault: first triangle (sorted order) with directed edge (w, next w)
  let triByEdge (a b : Nat) : Option (List Nat) := T.find? fun t => t.contains a && tnext t a == b
  let E := darts.map fun (t, w) =>
    let u := tnext t w
    match triByEdge u w with
    | some t2 => idx (t2, u)
    | none => idx (t, w)
  let m := darts.size
  let mut ninv := Array.replicate m 0
  for i in [0:m] do ninv := ninv.set! N[i]! i
  let inner := (List.range m).toArray.map fun i => E[i]! != i
  let f := fun i => ninv[E[i]!]!
  let cut := (List.range m).toArray.filter fun i => !inner[i]!
  let ringprev := fun s => Id.run do
    let mut z := ninv[s]!
    let mut fuel := m + 1
    while inner[z]! && fuel > 0 do z := f z; fuel := fuel - 1
    return z
  -- rn = {ringprev(s): s}  (later s wins on duplicate keys, as in a dict comprehension)
  let rn := fun z => (cut.toList.filter fun s => ringprev s == z).getLast!
  let mut ring := #[cut[0]!]
  while ring.size < cut.size do ring := ring.push (rn ring.back!)
  let face := fun i => (darts[i]!).2
  let rf := ring.map face
  let mut fid : Array Nat := Array.replicate (c.n + 1) 0
  for i in [0:rf.size] do fid := fid.set! rf[i]! i
  let mut cnt := rf.size
  for v in [c.r+1 : c.n+1] do fid := fid.set! v cnt; cnt := cnt + 1
  return { m, nL := N, niL := ninv, eL := E, faceL := (List.range m).toArray.map (fun i => fid[face i]!),
           ringL := ring, nF := c.n, faceOf := fid }

end Tool
