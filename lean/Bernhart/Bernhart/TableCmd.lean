module

public import Bernhart.Finite
public import KempeSearch.Table
public meta import KempeSearch.Table
public meta import Bernhart.Cmd

/-!
# The commands for the Kempe table of one ring

In a namespace with the check `gd` of traces that extend, and the turns `act` of the ring, `ring_table J` finds the table for the
job `J` and defines `n`, `N`, `T`, the blocks of rows and the list `ws`. `ring_check k of K` checks part `k` of `K` of the blocks in the kernel; several
files can share this work. `ring_join K` proves `rows`: every row passes. Nothing in this file is trusted.
-/

public meta section

namespace Bernhart.Cmd
open Lean Elab Command KempeSearch

def cst (s : String) : CommandElabM Expr := return mkConst (← here s)
def ansT : Expr := mkConst ``Ans
def rowT : Expr := pairT nnsT (listT ansT) where nnsT := listT nnT
def ansE : TAns → Expr
  | .ext w => mkApp (mkConst ``Ans.ext) (nat w)
  | .row j k g => mkApp3 (mkConst ``Ans.row) (nat j) (nat k) (renE g)

/-- matchings in one block of rows -/
def blockWords : Nat := 4000

def nnE : Expr := .forallE `i natT natT .default
/-- `ring_table g`: the table of the job `g` -/
elab "ring_table " g:ident : command => do
  let ⟨g, need⟩ ← value Job ``Job (← liftCoreM <| realizeGlobalConstNoOverload g)
  let rs ← ofExcept (table g need)
  define "n" natT (nat (g.tags.size + 1)) true
  define "N" natT (nat rs.size) true
  define "tT" (mkConst ``TR) (trOf (rs.map (·.t))) true
  define "T" nnE (mkApp (mkConst ``TR.get) (← cst "tT")) true
  define "ws" natsT (nats (wits g need)) true
  let mut st := #[0]; let mut a := 0; let mut w := 0
  for i in [0:rs.size] do
    w := w + rs[i]!.words
    if w ≥ blockWords || i + 1 == rs.size then
      define s!"b{st.size - 1}" (listT rowT) (list rowT ((rs.extract a (i + 1)).map fun r =>
        pair (listT nnT) (listT ansT) (nns r.cols) (list ansT (r.as.map ansE)))) true
      a := i + 1; w := 0; st := st.push a
  define "starts" natsT (nats st) true
  logInfo m!"{rs.size} rows, {rs.foldl (· + ·.words) 0} matchings, {st.size - 1} blocks"

/-- `Row gd act n N T` and its arguments, for the tables in the name space `ns` -/
def rowArgs (ns : Name) : Array Expr := #["gd", "act", "n", "N", "T"].map fun s => mkConst (ns ++ s.toName)
/-- every row from `a` to `b` passes -/
def rowsE (ns : Name) (a b : Nat) : Expr :=
  .forallE `j natT (.forallE `h1 (mkApp4 (mkConst ``LE.le [0]) natT (mkConst ``instLENat) (nat a) (.bvar 0))
    (.forallE `h2 (mkApp4 (mkConst ``LT.lt [0]) natT (mkConst ``instLTNat) (.bvar 1) (nat b)) (mkAppN (mkConst ``Row) ((rowArgs ns).push (.bvar 2))) .default) .default) .default

def getStarts (ns : Name) : CommandElabM (Array Nat) := do
  let some (.defnInfo d) := (← getEnv).find? (ns ++ `starts) | throwError "no table here"
  let mut l := d.value; let mut xs := #[]
  while l.isAppOfArity ``List.cons 3 do xs := xs.push (l.appFn!.appArg!.rawNatLit?.getD 0); l := l.appArg!
  return xs

/-- the rows from `ps[0].1` on, from the proofs for `ps[i]`, a run of rows each -/
def joinE (ns : Name) (ps : Array (Nat × Nat × Expr)) : Expr :=
  let (a, _, h) := ps[0]!
  let (_, _, h) := (ps.extract 1 ps.size).foldl (fun (a, b, h) (_, c, h') =>
    (a, c, mkAppN (mkConst ``rows_join) (rowArgs ns ++ #[nat a, nat b, nat c, h, h']))) (a, ps[0]!.2.1, h)
  h

/-- `ring_check k of K`: part `k` of `K` of the rows, theorem `part{k}` -/
elab "ring_check " k:num " of " K:num : command => do
  let ns ← getCurrNamespace; let st ← getStarts ns; let m := st.size - 1; let k := k.getNat; let K := K.getNat
  let mut ps := #[]
  for i in [m * k / K:m * (k + 1) / K] do
    let a := st[i]!; let b := st[i + 1]!; let ag := rowArgs ns; let l ← cst s!"b{i}"
    check s!"check{i}" (mkAppN (mkConst ``rowsOK) (ag ++ #[nat a, l]))
    ps := ps.push (a, b, mkAppN (mkConst ``rows_of) (ag ++ #[nat a, nat (b - a), l, ← cst s!"check{i}",
      mkApp2 (mkConst ``Eq.refl [1]) natT (nat (b - a))]))
  if ps.isEmpty then throwError "no rows in this part"
  prove s!"part{k}" (rowsE ns ps[0]!.1 ps.back!.2.1) (joinE ns ps)

/-- `ring_join K`: theorem `rows` from the `K` parts -/
elab "ring_join " K:num : command => do
  let ns ← getCurrNamespace; let st ← getStarts ns; let m := st.size - 1; let K := K.getNat
  let ps ← (Array.range K).mapM fun k => return (st[m * k / K]!, st[m * (k + 1) / K]!, ← cst s!"part{k}")
  prove "rows" (rowsE ns 0 st.back!) (joinE ns ps)

end Bernhart.Cmd
