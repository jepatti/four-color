import HGen.Tree
/-!
# Generator, part 3: Lean text for the case tree (chunk modules and the root module)

Cuts the tree into chunks by estimated kernel cost (as the earlier Python emitter did): each chunk
`C{k}` states its root table `T{k}` as a literal and proves `Refuted T{k}` by `decide +kernel`,
importing the chunks below it; `Root` proves `checkFRoot` and the theorem.  A chunk imports only
chunks with larger numbers.  Tables are printed exactly as the checker computes them.
-/

namespace HG

open FT
local notation "ℕ" => Nat

def ntS : NT → String
  | .nil => ".nil"
  | .node none z o => s!"(.node none {ntS z} {ntS o})"
  | .node (some v) z o => s!"(.node (some {v}) {ntS z} {ntS o})"

def ftS (t : FT) : String := s!"⟨{t.n}, {ntS t.E}, {ntS t.F}, {ntS t.Fi}, {ntS t.A}, {ntS t.P}⟩"

def lS : L3 → String | .e => ".e" | .f => ".f" | .fi => ".fi"
def bS : Bool → String | true => "true" | false => "false"
def wS (w : List L3) : String := "[" ++ ", ".intercalate (w.map lS) ++ "]"

def actS : FAct → String
  | .nw l x => s!".nw {lS l} {x}"
  | .lk f x i => s!".lk {bS f} {x} {i}"
  | .mg f x i => s!".mg {bS f} {x} {i}"
  | .cg l a b => s!".cg {lS l} {a} {b}"
  | .ap l x => s!".ap {lS l} {x}"

def actsS (a : Array FAct) : String := "[" ++ ", ".intercalate (a.toList.map actS) ++ "]"

def witS : Wit → String
  | .ar x y => s!"(.ar {x} {y})"
  | .al l x => s!"(.al {lS l} {x})"
  | .ed x => s!"(.ed {x})"
  | .sf x k => s!"(.sf {x} {k})"

/-- the tree with chunk cuts marked on `B` nodes -/
inductive CT where
  | B (cut : Bool) (w : List L3) (a5 a7 : Array FAct) (c5 c7 : CT)
  | L (g : GT)
  deriving Inhabited

def wB : Float := 0.25
def leafCost : GT → Float
  | .P => 1.1
  | _ => 0.05

/-- cost of a node with cuts below it; children over the budget become chunks (largest first) -/
partial def plan (budget : Float) : GT → Float × CT
  | .B w a5 a7 c5 c7 =>
    let kids := #[c5, c7].map fun c => match c with
      | .B .. => let (r, ct) := plan budget c; (r, ct, true)
      | g => (leafCost g, CT.L g, false)
    let r0 := wB + (kids.map (·.1)).foldl (· + ·) 0
    -- indices of B kids, largest first
    let order := ((Array.range 2).filter fun i => kids[i]!.2.2).qsort fun i j => kids[i]!.1 > kids[j]!.1
    let (r, cuts) := order.foldl (fun (r, cuts) i =>
      if r ≤ budget then (r, cuts) else (r - kids[i]!.1, cuts.push i)) (r0, (#[] : Array ℕ))
    let mk := fun (i : ℕ) => match kids[i]!.2.1 with
      | .B _ w' b5 b7 d5 d7 => CT.B (cuts.contains i) w' b5 b7 d5 d7
      | ct => ct
    (r, CT.B false w a5 a7 (mk 0) (mk 1))
  | g => (leafCost g, .L g)

def certL : GT → String
  | .P => ".P"
  | .K => ".K"
  | .X => ".X"
  | .I w => s!"(.I {witS w})"
  | .R i w mir => s!"(.R {i} {wS w} {bS mir})"
  | .B .. => "BAD"

structure Chunk where
  body : String
  head : String := ""
  headE : String := ""
  tab : String
  ext : Array ℕ
  deriving Inhabited

/-- certificate text of `n` at table `t`; cut children become new chunks, referenced as `.E k` -/
partial def walkC (chunks : IO.Ref (Array Chunk)) (n : CT) (t : FT) (ext : IO.Ref (Array ℕ)) : IO String := do
  match n with
  | .L g => return certL g
  | .B cut w a5 a7 c5 c7 =>
    if cut then
      let k ← newChunk chunks w a5 a7 c5 c7 t
      ext.modify (·.push k)
      return s!"(.E {(← ext.get).size - 1})"
    else
      let body ← bodyB chunks w a5 a7 c5 c7 t ext
      return body
where
  bodyB (chunks : IO.Ref (Array Chunk)) (w : List L3) (a5 a7 : Array FAct) (c5 c7 : CT) (t : FT)
      (ext : IO.Ref (Array ℕ)) : IO String := do
    let some d0 := walkD t 0 w | throw (IO.userError "emit: word does not walk")
    let mut parts := #[]
    for (d, a, c) in [(5, a5, c5), (7, a7, c7)] do
      match fclose t d0 d a.toList with
      | none => parts := parts.push ".X"
      | some q => parts := parts.push (← walkC chunks c q ext)
    return s!"(.B {wS w} {actsS a5} {actsS a7} {parts[0]!} {parts[1]!})"
  newChunk (chunks : IO.Ref (Array Chunk)) (w : List L3) (a5 a7 : Array FAct) (c5 c7 : CT) (t : FT) : IO ℕ := do
    let k := (← chunks.get).size
    chunks.modify (·.push default)
    let ext ← IO.mkRef (#[] : Array ℕ)
    let body ← bodyB chunks w a5 a7 c5 c7 t ext
    let ex ← ext.get
    let hd := "(.B " ++ wS w ++ " " ++ actsS a5
    let hdE := "(.B " ++ wS w ++ " []"
    let c : Chunk := { body := body, tab := ftS t, ext := ex, head := hd, headE := hdE }
    chunks.modify (·.set! k c)
    return k

def NS : String := "FourColor.WinnMayer.Heesch.Dis.F"

def extList (ks : Array ℕ) : String := "[" ++ ", ".intercalate (ks.toList.map (s!"T{·}")) ++ "]"
def proofs (ks : Array ℕ) : String :=
  if ks.isEmpty then "trivial" else if ks.size == 1 then s!"R{ks[0]!}"
  else "⟨" ++ ", ".intercalate (ks.toList.map (s!"R{·}")) ++ "⟩"

def modText (imports : Array ℕ) (body : String) : String :=
  "import Heesch.Dis.FTree\n" ++ String.join (imports.toList.map (s!"import Heesch.Cert.C{·}\n")) ++
  s!"\nnamespace {NS}.Cert\n\n{body}\nend {NS}.Cert\n"

/-- replace the first occurrence of `a` in `s` by `b` -/
def repl1 (s a b : String) : String :=
  match s.splitOn a with
  | x :: rest@(_ :: _) => x ++ b ++ a.intercalate rest
  | _ => s

def hasSub (s a : String) : Bool := (s.splitOn a).length > 1

/-- negative controls on one chunk: each mutated certificate must be rejected by the checker -/
def controls (cs : Array Chunk) (cdir : String) : IO ℕ := do
  let some k := (Array.range cs.size).find? fun k =>
      let c := cs[k]!
      c.ext.size ≥ 2 && hasSub c.body " .P" && hasSub c.body "(.R " && hasSub c.body "(.E 0)"
    | throw (IO.userError "no chunk suitable for the controls")
  let c := cs[k]!
  -- the configuration index of the first configuration leaf, and another used index
  let i := ((((c.body.splitOn "(.R ")[1]!).splitOn " ")[0]!).toNat!
  let i' := if i + 1 = 10 || i + 1 = 14 then i + 2 else if i + 1 ≥ 19 then 0 else i + 1
  let muts : List (String × String × String) := [
    ("Ctl5CanonLeaf", "a charge leaf replaced by a canonical-root leaf", repl1 c.body " .P" " .K"),
    ("Ctl6WrongConfig", s!"a configuration leaf pointing at the wrong configuration (index {i} -> {i'})",
      repl1 c.body s!"(.R {i} " s!"(.R {i'} "),
    ("Ctl7WrongTable", "an external leaf pointing at the wrong refuted table", repl1 c.body "(.E 0)" "(.E 1)"),
    ("Ctl8NoDeductions", "the deduction list of one branch emptied", repl1 c.body c.head c.headE)]
  IO.FS.createDirAll cdir
  for (nm, what, body) in muts do
    IO.FS.writeFile s!"{cdir}/{nm}.lean" s!"import Heesch.Cert.C{k}
namespace {NS}.Cert
/-! Control (must fail; written by the generator): chunk {k} of the no-6s certificate with {what}. -/
def M : FCert := {body}
set_option maxRecDepth 100000 in
theorem ctl : checkF {extList c.ext} M T{k} = true := by decide +kernel
end {NS}.Cert
"
  return k

/-- write `dir/C{k}.lean` and `dir/Root.lean` (and controls into `cdir`); returns the number of chunks -/
def emit (dir cdir : String) (a0 : Array FAct) (tree : GT) (budget : Float) : IO ℕ := do
  let (_, ct) := plan budget tree
  let some r0 := fclose finit 0 5 a0.toList | throw (IO.userError "emit: root close")
  let chunks ← IO.mkRef (#[] : Array Chunk)
  let rext ← IO.mkRef (#[] : Array ℕ)
  let rbody ← walkC chunks ct r0 rext
  IO.FS.createDirAll dir
  let cs ← chunks.get
  for k in [0:cs.size] do
    let c := cs[k]!
    IO.FS.writeFile s!"{dir}/C{k}.lean" (modText c.ext s!"def T{k} : FT := {c.tab}

def S{k} : FCert := {c.body}

set_option maxRecDepth 100000 in
theorem R{k} : Refuted T{k} :=
  .mk T{k} {extList c.ext} S{k} (refuted_list {proofs c.ext}) (by decide +kernel)
")
  let re ← rext.get
  IO.FS.writeFile s!"{dir}/Root.lean" (modText re s!"def a0 : List FAct := {actsS a0}

def S : FCert := {rbody}

set_option maxRecDepth 100000 in
theorem root_ok : checkFRoot {extList re} a0 S = true := by decide +kernel

/-- **Heesch's no-6s theorem** (17 configurations; R11 and R15 not used): a minimal
counter-example to the four color theorem has a face whose arity is neither 5 nor 7. -/
theorem heesch_no6 \{D : Type} [Finite D] \{G : FourColor.Hypermap D}
    (hmin : G.MinimalCounterExample) : ¬ ∀ y, G.arity y = 5 ∨ G.arity y = 7 :=
  not_all57_of_fcert {extList re} (refuted_list {proofs re}) a0 S root_ok hmin
")
  let k ← controls cs cdir
  IO.println s!"controls written on chunk {k}"
  return cs.size

end HG
