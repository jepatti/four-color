module

public import FCT.Conf

@[expose] public section

/-!
# A configuration laid out around one of its vertices

Darts of a configuration `C` are numbers below `C.m`; the tables of `C` are packed into numbers (one byte per dart)
so that the kernel reads them quickly. `dev` starts at a dart `h` of a kernel face (the hub) and visits the faces of
`C` one by one: the hub, the spokes around it, the hats and fans that belong to the kernel, and the ring faces that are
left. It returns the degrees it needs, as letters of the hub word (`FCT.Map.stdA`), or `none`. `FCT/Near/Sound.lean`:
a hub with these letters has `C` around it.
-/
namespace FCT.Near
open FCT.Dred

/-- one byte per entry -/
def pk : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.add a (Nat.mul 256 (pk l))

/-- entry `y` of a packed table -/
def rd (T y : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 8 y)) 255

/-- is `y` in the set `K` -/
def has (K y : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight K y) 1) 1

/-- the tables of a configuration -/
structure Fn where
  m : ℕ
  k : ℕ
  n : ℕ → ℕ
  i : ℕ → ℕ
  e : ℕ → ℕ
  F : ℕ → ℕ
  len : ℕ → ℕ

namespace Fn
variable (c : Fn)

def inner (y : ℕ) : Bool := !Nat.beq (c.e y) y
def f (y : ℕ) : ℕ := c.i (c.e y)

/-- the darts of a face from `y` on, up to a cut dart or back to `s` -/
def run (s : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | t + 1, y => y :: bif c.inner y && !Nat.beq (c.f y) s then run s t (c.f y) else []

/-- the first dart of a ring face -/
def back : ℕ → ℕ → ℕ
  | 0, y => y
  | t + 1, y => bif c.inner (c.n y) then back t (c.e (c.n y)) else y

/-- `t` steps along a face -/
def adv : ℕ → ℕ → Option ℕ
  | 0, y => bif c.inner y then some y else none
  | t + 1, y => bif c.inner y then adv t (c.f y) else none

/-- add new darts to a set; `none` if one is there already -/
def put : ℕ → List ℕ → Option ℕ
  | K, [] => some K
  | K, y :: l => bif has K y || Nat.ble c.m y then none else put (Nat.lor K (Nat.shiftLeft 1 y)) l

/-- the last dart fits: a cut dart on a ring face; one step before `s` on a kernel face -/
def closes (s : ℕ) (ring : Bool) : List ℕ → Bool
  | [] => false
  | [y] => bif ring then !c.inner y else c.inner y && Nat.beq (c.f y) s
  | _ :: l => closes s ring l

/-- faces visited so far: darts, edges known, letters used, doors of the spokes -/
structure St where
  K : ℕ
  E : ℕ
  P : List (ℕ × ℕ)
  S : List ℕ

/-- visit the face of `r` from the visited dart `q = e r`; `p` is its letter if it is a kernel face -/
def visit (st : St) (q r p : ℕ) : Option St :=
  let ring := Nat.blt (c.F r) c.k
  let s := bif ring then c.back c.m r else r
  let W := c.run s c.m s
  bif W.contains r && c.closes s ring W && (ring || Nat.beq W.length (c.len (c.F r))) then
    match c.put st.K W with
    | none => none
    | some K => some { K := K, E := Nat.lor st.E (Nat.lor (Nat.shiftLeft 1 q) (Nat.shiftLeft 1 r)),
                       P := bif ring then st.P else (p, W.length) :: st.P, S := st.S }
  else none

/-- the spokes: `y` runs around the hub, `p` is the letter -/
def spokes : ℕ → ℕ → ℕ → St → Option St
  | 0, _, _, st => some st
  | t + 1, y, p, st => match c.visit st y (c.e y) p with
    | none => none
    | some st' => bif c.inner y then spokes t (c.f y) (Nat.succ p) { st' with S := st'.S ++ [c.e y] } else none

/-- a hat or fan: `p` its letter, `j` the spoke, `o` the offset along the spoke; skipped unless a new kernel face.
At offset `d - 2` of a spoke of degree `d` sits hat `j`, letter `n + 1 + j`. `p = 0`: no letter of its own -/
def second (n : ℕ) (st : St) (p j o : ℕ) : Option St :=
  match st.S[j]? with
  | none => some st
  | some d => match c.adv o d with
    | none => some st
    | some q =>
      let p' := bif Nat.beq (o + 2) (c.len (c.F d)) && Nat.ble c.k (c.F d) then n + 1 + j else p
      bif has st.K (c.e q) || Nat.blt (c.F (c.e q)) c.k || Nat.beq p' 0 then some st else c.visit st q (c.e q) p'

def seconds (n : ℕ) : List (ℕ × ℕ × ℕ) → St → Option St
  | [], st => some st
  | (p, j, o) :: l, st => match c.second n st p j o with
    | none => none
    | some st' => seconds n l st'

/-- the ring faces left over -/
def rest : List ℕ → St → Option St
  | [], st => some st
  | r :: l, st =>
    bif Nat.blt (c.F r) c.k && !has st.K r && c.inner r && has st.K (c.e r) then
      match c.visit st (c.e r) r 0 with
      | none => none
      | some st' => rest l st'
    else rest l st

/-- one more edge is known when the two others at a node are -/
def closeE : List ℕ → ℕ → ℕ
  | [], E => E
  | z :: l, E => closeE l (bif c.inner z && has E (c.n z) && has E (c.n (c.n z)) then
      Nat.lor E (Nat.lor (Nat.shiftLeft 1 z) (Nat.shiftLeft 1 (c.e z))) else E)

/-- repeat until every inner dart is there -/
def closeAll (l : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | t + 1, E => l.all (fun z => !c.inner z || has E z) || closeAll l t (c.closeE l E)

/-- hats and fans of a hub of degree `n`: letter, spoke, offset -/
def secondL (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).map (fun i => (n + 1 + i, (i + 1) % n, 2)) ++
  (List.range n).flatMap (fun i => [(2 * n + 1 + 3 * i, i, 3), (2 * n + 2 + 3 * i, i, 4), (2 * n + 3 + 3 * i, i, 5),
    (0, i, 6), (0, i, 7), (0, i, 8)])

/-- the letters needed for `c` around the hub dart `h`, at a hub of degree `n`. The hub is a kernel face of `c`, or a
ring face (the configuration then lies beside the hub) and `h` its first dart -/
def dev (n h : ℕ) : Option (List (ℕ × ℕ)) :=
  let ring := Nat.blt (c.F h) c.k
  let W := c.run h c.m h
  let t := bif ring then Nat.pred W.length else n
  bif c.closes h ring W && Nat.ble t n && (ring || Nat.beq W.length n && Nat.beq (c.len (c.F h)) n) then
    match c.put 0 W with
    | none => none
    | some K => match c.spokes t h 1 { K := K, E := 0, P := [], S := [] } with
      | none => none
      | some st => match c.seconds n (secondL n) st with
        | none => none
        | some st => match c.rest (List.range c.m) st with
          | none => none
          | some st => bif Nat.beq (Nat.succ st.K) (Nat.shiftLeft 1 c.m) && c.closeAll (List.range c.m) c.m st.E
              then some st.P else none
  else none
end Fn

/-- the packed tables of `C` -/
def fnP (C : Conf) : Fn where
  m := C.m
  k := C.k
  n := rd (pk C.nL)
  i := rd (pk C.niL)
  e := rd (pk C.eL)
  F := rd (pk C.faceL)
  len := rd (pk ((List.range C.nF).map (fun P => ((List.range C.m).filter (fun y => rd (pk C.faceL) y == P)).length)))

end FCT.Near
