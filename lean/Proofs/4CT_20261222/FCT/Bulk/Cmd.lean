module

public import FCT.Bulk.Trees
public meta import FCT.Bulk.Trees
public meta import Plan.Net
public meta import Lean.Elab.Command

public meta section

/-!
# The command for a ring size

`ring_kit k` computes the network and all masks for rings of size `k`, writes them down as the definition `K{k}.kit`, and proves
`K{k}.ok` by checking them in the kernel.
-/
namespace FCT.Bulk
open Lean Elab Command

/-! ### Terms -/

def eN (n : Nat) : Expr := mkRawNatLit n
def tN : Expr := mkConst ``Nat
def tNN : Expr := mkApp2 (mkConst ``Prod [0, 0]) tN tN
def ePair (t t' a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) t t' a b
def eList (t : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) t a r) (mkApp (mkConst ``List.nil [0]) t)
def eNet (l : List (Nat × Nat)) : Expr := eList tNN (l.map fun (d, M) => ePair tN tN (eN d) (eN M))
def eTrue : Expr := mkConst ``Bool.true
def rflT : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) eTrue
def isT (b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b eTrue

def addDef (n : Name) (ty v : Expr) : CoreM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .regular 0, safety := .safe }) (forceExpose := true)
def addThm (n : Name) (ty v : Expr) : CoreM Unit := addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := v })

/-- the theorem `b = true`, by evaluation in the kernel -/
def addCheck (n : Name) (b : Expr) : CoreM Expr := do addThm n (isT b) rflT; return mkConst n

/-- the theorem `a = v` for a number `v`, by evaluation in the kernel -/
def addVal (n : Name) (a v : Expr) : CoreM Expr := do
  addThm n (mkApp3 (mkConst ``Eq [1]) tN a v) (mkApp3 (mkConst ``Nat.eq_of_beq_eq_true) a v rflT); return mkConst n

/-! ### The kit -/

/-- tree with masks, every mask written once -/
partial def eTr (n j : Nat) (mask : Array Expr) (t : Pt) : Expr :=
  match t with
  | .nil => mkConst ``Tr.nil
  | .leaf => mkConst ``Tr.leaf
  | .node a b c s =>
    let sh (a : Nat) := eN (ch n j * 2 ^ (a - 1))
    if b ≤ j then mkAppN (mkConst ``Tr.two) #[sh a, mask[a]!, sh b, mask[b]!, eTr n j mask c, eTr n j mask s]
    else mkAppN (mkConst ``Tr.one) #[sh a, mask[a]!, eTr n j mask c, eTr n j mask s]

def eKit (n : Nat) (B : List (Nat × Nat)) : Expr :=
  let blk (j : Nat) : Expr :=
    let mask := (Array.range (j + 1)).map fun s => eN (if s = 0 then 0 else ymask n j s)
    mkAppN (mkConst ``Blk.mk) #[eN (off n j), eN (ones (bsize n j)), eTr n j mask (pts (mOf j))]
  mkAppN (mkConst ``Kit.mk) #[eNet B, eNet B.reverse, eNet (trNet n 1 2 n), eNet (trNet n 0 1 n), eNet (trNet n 0 2 n),
    eList (mkConst ``Blk) ((List.range n).reverse.map fun j => blk (j + 1))]

def kitName (k : Nat) : Name := (`FCT.Bulk).str s!"K{k}"

/-- joins checks of `p 0, …, p (n - 1)` -/
def eBelow (p : Expr) (hs : List Expr) : Expr :=
  (hs.foldl (fun (r, i) h => (mkApp4 (mkConst ``below_succ) p (eN i) r h, i + 1)) (mkApp (mkConst ``below_zero) p, 0)).1

syntax "ring_kit" num : command
elab_rules : command
  | `(ring_kit $k) => liftCoreM <| withOptions (Elab.async.set · false) do
    let k := k.getNat; let n := k - 1; let ns := kitName k
    let B := Plan.netK k
    addDef (ns ++ `kit) (mkConst ``Kit) (eKit n B)
    let tl := mkApp (mkConst ``List [0]) tN; let tnet := mkApp (mkConst ``List [0]) tNN
    addDef (ns ++ `B) tnet (eNet B)
    let eB := mkConst (ns ++ `B); let en := eN n
    addDef (ns ++ `Q) tl (eList tN ((List.range n).flatMap fun q => (List.range 3).map fun c => eN (net B (plane n q c))))
    addDef (ns ++ `all) tN (eN (net B (ones (3 ^ n))))
    let eQ := mkConst (ns ++ `Q); let eA := mkConst (ns ++ `all)
    let h1 ← addCheck (ns ++ `net_ok) (mkApp (mkConst ``netWFb) eB)
    let pp := mkApp3 (mkConst ``planesOK) eB eQ en
    let h2 := eBelow pp (← (List.range n).mapM fun q => addCheck (ns ++ .mkSimple s!"plane{q}") (mkApp pp (eN q)))
    let h3 ← addVal (ns ++ `all_ok) (mkApp2 (mkConst ``net) eB (mkApp (mkConst ``ones) (mkApp2 (mkConst ``Nat.pow) (eN 3) en))) eA
    let mut h4 := mkApp3 (mkConst ``blocks_zero) eQ eA en
    for j in [0:n] do
      let p := mkApp4 (mkConst ``edgeOK) eQ eA en (eN j)
      let hs ← (List.range (j + 2)).mapM fun s => addCheck (ns ++ .mkSimple s!"edge{j}_{s}") (mkApp p (eN s))
      h4 := mkAppN (mkConst ``blocks_succ) #[eQ, eA, en, eN j, h4, eBelow p hs]
    let cl (a b : Nat) := addCheck (ns ++ .mkSimple s!"clos{a}{b}") (mkApp3 (mkConst ``trOK) en (eN a) (eN b))
    let h5 := mkApp4 (mkConst ``closOK_of) en (← cl 1 2) (← cl 0 1) (← cl 0 2)
    let eK := mkConst (ns ++ `kit); let tK := mkConst ``Kit
    addThm (ns ++ `kit_ok) (mkApp3 (mkConst ``Eq [1]) tK eK (mkApp3 (mkConst ``mkKit) en eB (mkConst ``pts)))
      (mkApp2 (mkConst ``Eq.refl [1]) tK eK)
    let hn := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) en (eN 14) rflT
    let eq := mkApp (mkConst ``planeQ) eQ
    let args := #[en, eK, eB, eq, eA, mkConst ``pts]
    addThm (ns ++ `ok) (mkAppN (mkConst ``KitOK) args) (mkAppN (mkConst ``kit_checks) #[en, hn, eK, eB, eQ, eA, h1, h2, h3, h4, h5, mkConst (ns ++ `kit_ok)])
    addThm (ns ++ `round) (mkApp2 (mkConst ``Sound) en (mkApp (mkConst ``Kit.round) eK)) (mkAppN (mkConst ``KitOK.round) (args.push (mkConst (ns ++ `ok))))

end FCT.Bulk
