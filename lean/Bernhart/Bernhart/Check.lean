module

public import Bernhart.Bits
public import Fam.Sym.Sparse

@[expose] public section

namespace Bernhart
open Fam Fam.Color Fam.Sym
/-- a tagged letter -/
abbrev TL := Color × Bool
abbrev TEdges := List (ℕ × TL × ℕ)

/-- `RunT E p ls q`: the tagged automaton `E` reads `ls` from `p` to `q` -/
def RunT (E : TEdges) : ℕ → List TL → ℕ → Prop
  | p, [], q => p = q
  | p, c :: ls, q => ∃ m, (p, c, m) ∈ E ∧ RunT E m ls q

theorem runT_append {E : TEdges} : ∀ (a b : List TL) (p r : ℕ),
    RunT E p (a ++ b) r ↔ ∃ q, RunT E p a q ∧ RunT E q b r
  | [], b, p, r => by simp [RunT]
  | c :: a, b, p, r => by
    simp only [List.cons_append, RunT, runT_append a b]
    constructor
    · rintro ⟨m, hm, q, h1, h2⟩; exact ⟨q, ⟨m, hm, h1⟩, h2⟩
    · rintro ⟨q, ⟨m, hm, h1⟩, h2⟩; exact ⟨m, hm, q, h1, h2⟩

theorem runT_single {E : TEdges} {p r : ℕ} {c : TL} : RunT E p [c] r ↔ (p, c, r) ∈ E := by
  simp [RunT]

/-- the target automaton: one sparse relation per color and tag -/
abbrev GT := Color → Bool → ST

/-- `G` reads the tagged word `ls` from `p` to `q` -/
def RunGT (G : GT) : ℕ → List TL → ℕ → Prop
  | p, [], q => p = q
  | p, c :: ls, q => ∃ m, Mem (G c.1 c.2).br p m ∧ RunGT G m ls q

theorem runGT_append {G : GT} : ∀ (a b : List TL) (p r : ℕ),
    RunGT G p (a ++ b) r ↔ ∃ q, RunGT G p a q ∧ RunGT G q b r
  | [], b, p, r => by simp [RunGT]
  | c :: a, b, p, r => by
    simp only [List.cons_append, RunGT, runGT_append a b]
    constructor
    · rintro ⟨m, hm, q, h1, h2⟩; exact ⟨q, ⟨m, hm, h1⟩, h2⟩
    · rintro ⟨q, ⟨m, hm, h1⟩, h2⟩; exact ⟨m, hm, q, h1, h2⟩

theorem runGT_single {G : GT} {p r : ℕ} {c : TL} : RunGT G p [c] r ↔ Mem (G c.1 c.2).br p r := by
  simp [RunGT]

/-- `G` realises `w` with tag sequence `tg` from `i` to `j` -/
def SemT (G : GT) (w : Shape) (tg : List Bool) (i j : ℕ) : Prop :=
  ∃ ls : List TL, MS (ls.map Prod.fst) w ∧ ls.map Prod.snd = tg ∧ RunGT G i ls j

theorem SemT.append {G : GT} {w1 w2 : Shape} {t1 t2 : List Bool} {i k j : ℕ} (h1 : SemT G w1 t1 i k)
    (h2 : SemT G w2 t2 k j) : SemT G (w1 ++ w2) (t1 ++ t2) i j := by
  obtain ⟨e1, m1, g1, r1⟩ := h1; obtain ⟨e2, m2, g2, r2⟩ := h2
  refine ⟨e1 ++ e2, ?_, ?_, (runGT_append _ _ _ _).2 ⟨k, r1, r2⟩⟩
  · simpa using m1.append m2
  · simp [g1, g2]

theorem semT_wrap {G : GT} {x y : Color} {tx ty : Bool} {t : Bool} {w1 : Shape} {tg : List Bool}
    {i k l j : ℕ} (hx : Brk x) (hy : Brk y) (hp : PopOK t x y) (h1 : Mem (G x tx).br i k) (h2 : SemT G w1 tg k l)
    (h3 : Mem (G y ty).br l j) : SemT G (.pair .nil w1 t) (tx :: tg ++ [ty]) i j := by
  obtain ⟨e1, ms, g1, r⟩ := h2
  refine ⟨(x, tx) :: e1 ++ [(y, ty)], ?_, ?_, ?_⟩
  · simpa using MS.pair MS.nil ms hx hy hp
  · simp [g1]
  · exact ⟨k, h1, (runGT_append _ _ _ _).2 ⟨l, r, runGT_single.2 h3⟩⟩



/-- sizes and tables. `R`, `C`: relation and state pairs of a closed summary; `RA`, `A`: the same for an atom;
`XS q`: the closed summaries that end at `q`; `GM`: the letters of the target automaton;
`mb`: bits `i * m`; `WB`: the edges of the source automaton per bracket letter -/
structure Cfg where
  n : ℕ
  cm : ℕ
  rm : ℕ
  m : ℕ
  wm : ℕ
  nc : ℕ
  na : ℕ
  R : TR
  C : TR
  RA : TR
  A : TR
  XS : TR
  GM : Color → Bool → ℕ
  mb : ℕ
  WB : List (List (ℕ × ℕ))
  EB : List ℕ
  al : List ℕ

/-- atom `y`: its state pairs, their sources, the summaries it contains, and for each summary `x` ending where it starts the
summaries `t` below `x` then `y`, with middle states -/
structure AB where
  y : ℕ
  qs : List (ℕ × ℕ)
  sq : List ℕ
  d : List ℕ
  es : List (ℕ × List ℕ × List ℕ × List ℕ)

/-- summary `x` inside a bracket: middle states for the first letter, then for each letter pair the atoms below -/
structure RB where
  x : ℕ
  kx : List (List ℕ)
  jl : List (List (ℕ × List ℕ × List ℕ))
  hs : List ℕ

def lx (a : TL) : ℕ :=
  Color.casesOn (motive := fun _ => ℕ) a.1 4 4 (cond a.2 2 0) (cond a.2 3 1)

noncomputable def nthL {α : Type} (l : List (List α)) : ℕ → List α :=
  List.rec (motive := fun _ => ℕ → List α) (fun _ => []) (fun a _ ih k => cond (Nat.beq k 0) a (ih (Nat.sub k 1))) l

def BL : List TL := [(c2, false), (c3, false), (c2, true), (c3, true)]

theorem mem_BL {x : TL} (h : Brk x.1) : x ∈ BL := by
  obtain ⟨c, t⟩ := x
  rcases h with h | h <;> cases h <;> cases t <;> simp [BL]

def ox (x : TL) : TL := (oth x.1, x.2)

/-- `f x`, but the kernel first evaluates `x` to a literal -/
noncomputable def fc {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun p _ => f p) (Nat.succ x)

section
variable (K : Cfg)

noncomputable def pr (X Y : ℕ) (ks : List ℕ) : ℕ :=
  fc X fun X => fc Y fun Y => fc K.n fun n => fc K.cm fun cm => fc K.rm fun rm => prod n cm rm X Y ks
theorem pr_eq (X Y : ℕ) (ks : List ℕ) : pr K X Y ks = prod K.n K.cm K.rm X Y ks := rfl
def gm (x : TL) : ℕ := K.GM x.1 x.2

/-- the slices listed in `l` -/
noncomputable def slm (l : List ℕ) : ℕ := fc K.m fun m => fc K.wm fun wm => orL (fun q => Nat.shiftLeft wm (Nat.mul q m)) l
theorem slm_bit {l : List ℕ} {q p : ℕ} (hw : K.wm = 2 ^ K.m - 1) (hp : p < K.m) : (slm K l).testBit (q * K.m + p) = true ↔ q ∈ l := by
  constructor
  · intro h
    obtain ⟨q', hq, h⟩ := orL_sound h
    have h : (K.wm <<< (q' * K.m)).testBit (q * K.m + p) = true := h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, hw, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    have h1 := (Nat.div_mod_unique (by omega : 0 < K.m)).2 ⟨(by rw [Nat.mul_comm K.m q, Nat.add_comm p]), hp⟩
    have h2 := (Nat.div_mod_unique (a := q * K.m + p) (c := q * K.m + p - q' * K.m) (d := q') (by omega : 0 < K.m)).2
      ⟨by rw [Nat.mul_comm K.m q']; omega, h.2⟩
    rw [show q = q' from h1.1.symm.trans h2.1]; exact hq
  · intro h
    refine orL_of_mem h ?_
    show (K.wm <<< (q * K.m)).testBit (q * K.m + p) = true
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, hw, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
noncomputable def ckA (b : AB) : Bool :=
  Nat.blt b.y K.na && Nat.beq (K.A.get b.y) (orL (fun qr => Nat.pow 2 (Nat.add (Nat.mul qr.2 K.m) qr.1)) b.qs) &&
  allL (fun qr => Nat.blt qr.1 K.m) b.qs &&
  allL (fun t => Nat.blt t K.nc && sub (K.R.get t) (K.RA.get b.y)) b.d &&
  allL (fun qr => tb (orL K.C.get b.d) (Nat.add (Nat.mul qr.2 K.m) qr.1)) b.qs &&
  allL (fun qr => tb (orL (Nat.pow 2) b.sq) qr.1 && Nat.blt qr.2 K.m) b.qs &&
  sub (orL K.XS.get b.sq) (orL (fun e => Nat.pow 2 e.1) b.es) &&
  (fc (slm K b.sq) fun Q => fc (K.RA.get b.y) fun Y => fc (K.A.get b.y) fun A => allL (fun e =>
    (fc (pr K (K.R.get e.1) Y e.2.2.1) fun P => allL (fun t => Nat.blt t K.nc && sub (K.R.get t) P) e.2.1) &&
    (fc (K.C.get e.1) fun C => Nat.beq (Nat.land C Q) (Nat.land C (Nat.land Q (slm K e.2.2.2))) &&
      sub (fc K.m fun m => fc K.mb fun mb => fc K.wm fun wm => orL (term m mb wm A C) e.2.2.2) (orL K.C.get e.2.1)))
    b.es)

/-- the two flips of a bracket -/
noncomputable def brk2 (P : TL → ℕ) (x y : TL) (k1 k2 : List ℕ) : ℕ :=
  Nat.lor (pr K (P x) (gm K y) k1) (pr K (P (ox x)) (gm K (ox y)) k2)

noncomputable def ckJ (P : TL → ℕ) (jl : List (List (ℕ × List ℕ × List ℕ))) : Bool :=
  allL (fun x => fc (P x) fun P1 => fc (P (ox x)) fun P2 => allL (fun y => allL (fun a => Nat.blt a.1 K.na &&
    sub (K.RA.get a.1) (Nat.lor (pr K P1 (gm K y) a.2.1) (pr K P2 (gm K (ox y)) a.2.2)))
    (nthL jl (Nat.add (Nat.mul (lx x) 4) (lx y)))) BL) BL
theorem ckJ_eq (P : TL → ℕ) (jl) : ckJ K P jl = allL (fun x => allL (fun y => allL (fun a => Nat.blt a.1 K.na && sub (K.RA.get a.1)
    (brk2 K P x y a.2.1 a.2.2)) (nthL jl (Nat.add (Nat.mul (lx x) 4) (lx y)))) BL) BL := rfl

noncomputable def PL (b : RB) (x : TL) : ℕ := pr K (gm K x) (K.R.get b.x) (nthL b.kx (lx x))

/-- the pairs `(p0, q)` with an edge `p0 → p1` labelled `x` and `(p1, q)` in `C` -/
noncomputable def pre (C : ℕ) (x : TL) : ℕ :=
  fc C fun C => fc K.mb fun mb => orL (fun e => Nat.shiftLeft (Nat.land (Nat.shiftRight C e.2) mb) e.1) (nthL K.WB (lx x))
/-- the edges labelled `x` as one number -/
noncomputable def edg (x : TL) : ℕ := orL (fun e => Nat.pow 2 (Nat.add (Nat.mul e.2 K.m) e.1)) (nthL K.WB (lx x))

noncomputable def nthN (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun a _ ih k => cond (Nat.beq k 0) a (ih (Nat.sub k 1))) l
noncomputable def eb (y : TL) : ℕ := nthN K.EB (lx y)
/-- everything in `P` (only slices `hs`) followed by an edge is covered by a listed atom -/
noncomputable def ckB (P : TL → ℕ) (hs : List ℕ) (jl : List (List (ℕ × List ℕ × List ℕ))) : Bool :=
  fc K.m fun m => fc K.mb fun mb => fc K.wm fun wm => fc (slm K hs) fun Q => allL (fun x => fc (P x) fun P1 => Nat.beq P1 (Nat.land P1 Q) &&
    allL (fun y => sub (orL (term m mb wm (eb K y) P1) hs) (orL (fun a => K.A.get a.1) (nthL jl (Nat.add (Nat.mul (lx x) 4) (lx y))))) BL) BL
theorem ckB_eq (P : TL → ℕ) (hs) (jl) : ckB K P hs jl = allL (fun x => Nat.beq (P x) (Nat.land (P x) (slm K hs)) &&
    allL (fun y => sub (orL (term K.m K.mb K.wm (eb K y) (P x)) hs) (orL (fun a => K.A.get a.1) (nthL jl (Nat.add (Nat.mul (lx x) 4) (lx y))))) BL) BL := rfl

noncomputable def ckR (b : RB) : Bool := ckJ K (PL K b) b.jl && ckB K (pre K (K.C.get b.x)) b.hs b.jl

noncomputable def ckE (je : List (List (ℕ × List ℕ × List ℕ))) : Bool := ckJ K (gm K) je && ckB K (edg K) K.al je

noncomputable def ckW (W : TEdges) : Bool :=
  allL (fun y => Nat.beq (eb K y) (edg K y)) BL && (
  Nat.beq K.mb (colMask K.m K.m) && allL (fun l => allL (fun e => Nat.blt e.1 K.m) l) K.WB &&
  allL (fun e => isC1 e.2.1.1 || tb (edg K e.2.1) (Nat.add (Nat.mul e.2.2 K.m) e.1)) W)

noncomputable def ckS (W : TEdges) (js : Bool → List ℕ) : Bool :=
  allL (fun t => allL (fun a => Nat.blt a K.na && sub (K.RA.get a) (K.GM c1 t)) (js t)) [false, true] &&
  allL (fun e => !(isC1 e.2.1.1) || tb (orL K.A.get (js e.2.1.2)) (Nat.add (Nat.mul e.2.2 K.m) e.1)) W

/-- all `k < N` -/
noncomputable def allN (f : ℕ → Bool) (N : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => cond (f k) ih false) N

noncomputable def ckXS : Bool :=
  allN (fun x => Nat.blt (K.R.get x) (Nat.pow 2 (Nat.mul K.n K.n)) &&
    allN (fun q => Nat.beq (sl K.m K.wm (K.C.get x) q) 0 || tb (K.XS.get q) x) K.m) K.nc

noncomputable def ckF (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) : Bool :=
  Nat.blt Gf K.n && Nat.blt Wf K.m &&
  allN (fun x => Nat.beq (Nat.land (sl K.m K.wm (K.C.get x) Wf) (orL (Nat.pow 2) Ws)) 0 ||
    !(allL (fun i => !(tb (K.R.get x) (Nat.add (Nat.mul i K.n) Gf))) Gs)) K.nc

/-- a sparse relation as one number -/
noncomputable def matS (n : ℕ) (A : ST) : ℕ := orL (fun a => Nat.mul (Nat.pow 2 (Nat.mul a.1 n)) (mk a.2)) A.rows

noncomputable def ckG (G : GT) : Bool :=
  allL (fun x : TL => Nat.beq (gm K x) (matS K.n (G x.1 x.2)) && Nat.blt (gm K x) (Nat.pow 2 (Nat.mul K.n K.n)) &&
    allL (fun a => Nat.blt (mk a.2) (Nat.pow 2 K.n)) (G x.1 x.2).rows) ((c1, false) :: (c1, true) :: BL)

noncomputable def ckN (W : TEdges) (Ws : List ℕ) (Wf : ℕ) : Bool :=
  Nat.blt 0 K.n && Nat.beq K.cm (colMask K.n K.n) && Nat.beq K.rm (Nat.sub (Nat.pow 2 K.n) 1) &&
  Nat.beq K.wm (Nat.sub (Nat.pow 2 K.m) 1) &&
  allN (fun a => Nat.blt (K.RA.get a) (Nat.pow 2 (Nat.mul K.n K.n))) K.na &&
  allL (fun e => Nat.blt e.1 K.m && Nat.blt e.2.2 K.m) W && allL (fun p => Nat.blt p K.m && !(Nat.beq p Wf)) Ws

/-- **The whole check**; the two block lists may be checked in pieces -/
structure CheckD (W : TEdges) (G : GT) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (As : List AB) (Rs : List RB)
    (je : List (List (ℕ × List ℕ × List ℕ))) (js : Bool → List ℕ) : Prop where
  hN : ckN K W Ws Wf = true
  hG : ckG K G = true
  hX : ckXS K = true
  hS : ckS K W js = true
  hE : ckE K je = true
  hW : ckW K W = true
  hF : ckF K Ws Wf Gs Gf = true
  hA : ∀ b ∈ As, ckA K b = true
  hR : ∀ b ∈ Rs, ckR K b = true
  iA : ∀ a < K.na, ∃ b ∈ As, b.y = a
  iR : ∀ x < K.nc, ∃ b ∈ Rs, b.x = x

end

theorem allN_iff {f : ℕ → Bool} : ∀ {N : ℕ}, allN f N = true ↔ ∀ k < N, f k = true
  | 0 => by simp [allN]
  | N + 1 => by
    have e : allN f (N + 1) = cond (f N) (allN f N) false := rfl
    rw [e]
    constructor
    · intro h k hk
      cases h0 : f N with
      | false => rw [h0] at h; exact absurd h (by simp)
      | true =>
        rw [h0] at h
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | rfl
        · exact allN_iff.1 h k h1
        · exact h0
    · intro h
      rw [h N (Nat.lt_succ_self N)]
      exact allN_iff.2 fun k hk => h k (Nat.lt_succ_of_lt hk)

theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by
  constructor
  · intro h; exact Nat.le_of_ble_eq_true h
  · intro h; exact Nat.ble_eq_true_of_le h

theorem pair_inj {m a b c d : ℕ} (hb : b < m) (hd : d < m) (h : a * m + b = c * m + d) : a = c ∧ b = d := by
  have e1 : (a * m + b) / m = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  have e2 : (c * m + d) / m = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
  have : a = c := by rw [← e1, ← e2, h]
  subst this; exact ⟨rfl, by omega⟩

/-- a number below `2^(n*n)` has no row past `n` -/
theorem row_lt {n Y k j : ℕ} (hY : Y < 2 ^ (n * n)) (h : Y.testBit (k * n + j) = true) : k < n := by
  by_contra hk
  have h1 : n * n ≤ k * n + j := le_trans (Nat.mul_le_mul_right n (not_lt.1 hk)) (Nat.le_add_right _ _)
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hY (Nat.pow_le_pow_right (by decide) h1))] at h
  exact absurd h (by decide)

/-! ### Soundness -/
section
variable {K : Cfg} {W : TEdges} {G : GT} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ} {As : List AB} {Rs : List RB}
  {je : List (List (ℕ × List ℕ × List ℕ))} {js : Bool → List ℕ}

/-- `X` holds only pairs that realise `w` -/
def SR (K : Cfg) (G : GT) (X : ℕ) (w : Shape) (tg : List Bool) : Prop :=
  ∀ i j, j < K.n → X.testBit (i * K.n + j) = true → SemT G w tg i j

def CG (K : Cfg) (G : GT) (p q : ℕ) (w : Shape) (tg : List Bool) : Prop :=
  ∃ x < K.nc, p < K.m ∧ (K.C.get x).testBit (q * K.m + p) = true ∧ SR K G (K.R.get x) w tg

def AG (K : Cfg) (G : GT) (As : List AB) (p q : ℕ) (w : Shape) (tg : List Bool) : Prop :=
  ∃ b ∈ As, (p, q) ∈ b.qs ∧ SR K G (K.RA.get b.y) w tg

theorem hdim (h : CheckD K W G Ws Wf Gs Gf As Rs je js) : Dim K.n K.cm K.rm ∧ K.wm = 2 ^ K.m - 1 := by
  have k := h.hN
  simp only [ckN, Bool.and_eq_true] at k
  exact ⟨⟨blt_iff.1 k.1.1.1.1.1.1, Nat.eq_of_beq_eq_true k.1.1.1.1.1.2, Nat.eq_of_beq_eq_true k.1.1.1.1.2⟩,
    Nat.eq_of_beq_eq_true k.1.1.1.2⟩

theorem raLt (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {a : ℕ} (ha : a < K.na) : K.RA.get a < 2 ^ (K.n * K.n) := by
  have k := h.hN
  simp only [ckN, Bool.and_eq_true] at k
  exact blt_iff.1 (allN_iff.1 k.1.1.2 a ha)

theorem colMask_testBit {n : ℕ} (hn : 0 < n) : ∀ {r q : ℕ}, q < r → (colMask n r).testBit (q * n) = true
  | 0, q, h => absurd h (by omega)
  | r + 1, q, h => by
    have h1 : (1 : ℕ) < 2 ^ n := Nat.one_lt_two_pow (by omega)
    rw [colMask, Nat.testBit_two_pow_mul_add _ h1]
    cases q with
    | zero => simp [hn]
    | succ q =>
      have e : (q + 1) * n = q * n + n := Nat.succ_mul q n
      rw [e, ite_eq_right (by omega), Nat.add_sub_cancel]
      exact colMask_testBit hn (by omega)

theorem nthL_mem {α : Type} {a : α} : ∀ {l : List (List α)} {k : ℕ}, a ∈ nthL l k → ∃ r ∈ l, a ∈ r
  | [], _, h => by cases h
  | r :: l, 0, h => ⟨r, List.mem_cons_self, h⟩
  | r :: l, k + 1, h => by
    obtain ⟨r', h1, h2⟩ := nthL_mem (l := l) (k := k) h
    exact ⟨r', List.mem_cons_of_mem _ h1, h2⟩

theorem edgeLt (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {e : ℕ × TL × ℕ} (he : e ∈ W) : e.1 < K.m ∧ e.2.2 < K.m := by
  have k := h.hN
  simp only [ckN, Bool.and_eq_true] at k
  have k := allL_iff.1 k.1.2 e he
  simp only [Bool.and_eq_true] at k
  exact ⟨blt_iff.1 k.1, blt_iff.1 k.2⟩

theorem edgeB (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {p q : ℕ} {x : TL} (he : (p, x, q) ∈ W) (hx : isC1 x.1 = false) :
    (p, q) ∈ nthL K.WB (lx x) := by
  have k := h.hW
  simp only [ckW, Bool.and_eq_true] at k
  replace k := k.2
  have k1 := allL_iff.1 k.2 _ he
  simp only [hx, Bool.false_or] at k1
  obtain ⟨⟨a, b⟩, h1, h2⟩ := orL_sound (tb_iff.1 k1)
  obtain ⟨r, h3, h4⟩ := nthL_mem h1
  have h5 := blt_iff.1 (allL_iff.1 (allL_iff.1 k.1.2 r h3) _ h4)
  have h6 : (2 ^ (b * K.m + a)).testBit (q * K.m + p) = true := h2
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h6
  obtain ⟨h7, h8⟩ := pair_inj h5 (edgeLt h he).1 h6
  simp only at h7 h8
  subst h7; subst h8; exact h1

theorem edg_bit (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {p q : ℕ} {x : TL} (he : (p, x, q) ∈ W) (hx : isC1 x.1 = false) :
    (edg K x).testBit (q * K.m + p) = true := by
  refine orL_of_mem (edgeB h he hx) ?_
  show (2 ^ (q * K.m + p)).testBit (q * K.m + p) = true
  simp

theorem pre_bit (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {p p1 q C : ℕ} {x : TL} (he : (p, x, p1) ∈ W)
    (hx : isC1 x.1 = false) (hq : q < K.m) (hC : C.testBit (q * K.m + p1) = true) :
    (pre K C x).testBit (q * K.m + p) = true := by
  have k := h.hW
  simp only [ckW, Bool.and_eq_true] at k
  replace k := k.2
  refine orL_of_mem (edgeB h he hx) ?_
  show (((C >>> p1) &&& K.mb) <<< p).testBit (q * K.m + p) = true
  rw [Nat.testBit_shiftLeft, Nat.eq_of_beq_eq_true k.1.1]
  have e : q * K.m + p - p = q * K.m := by omega
  rw [e, Nat.testBit_and, colMask_testBit (by omega) hq, Nat.testBit_shiftRight, Nat.add_comm p1, hC]
  simp

theorem ckB_sound (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {P : TL → ℕ} {jl : List (List (ℕ × List ℕ × List ℕ))}
    {hs : List ℕ} (k : ckB K P hs jl = true) {x y : TL} (hx : x ∈ BL) (hy : y ∈ BL) (hy1 : isC1 y.1 = false) {p m q : ℕ} (hp : p < K.m)
    (hP : (P x).testBit (m * K.m + p) = true) (hf : (m, y, q) ∈ W) :
    ∃ a ∈ nthL jl (Nat.add (Nat.mul (lx x) 4) (lx y)), (K.A.get a.1).testBit (q * K.m + p) = true := by
  have hwm := (hdim h).2
  rw [ckB_eq] at k
  have k0 := allL_iff.1 k x hx
  rw [Bool.and_eq_true] at k0
  have hW := h.hW
  simp only [ckW, Bool.and_eq_true] at hW
  have DM : Dim K.m K.mb K.wm := ⟨by omega, Nat.eq_of_beq_eq_true hW.2.1.1, hwm⟩
  have hm : m ∈ hs := by
    have h1 := hP
    rw [show P x = P x &&& slm K hs from Nat.eq_of_beq_eq_true k0.1, Nat.testBit_and, Bool.and_eq_true] at h1
    exact (slm_bit K hwm hp).1 h1.2
  have hE : (eb K y).testBit (q * K.m + m) = true := by
    rw [Nat.eq_of_beq_eq_true (allL_iff.1 hW.1 y hy)]; exact edg_bit h hf hy1
  exact orL_sound (sub_sound (allL_iff.1 k0.2 y hy) (orL_of_mem hm (term_rev DM (edgeLt h hf).2 hp hE hP)))

theorem rLt (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {x : ℕ} (hx : x < K.nc) : K.R.get x < 2 ^ (K.n * K.n) := by
  have k := allN_iff.1 h.hX x hx
  simp only [Bool.and_eq_true] at k
  exact blt_iff.1 k.1

theorem gmOK (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {x : TL} (hx : x ∈ (c1, false) :: (c1, true) :: BL) :
    gm K x < 2 ^ (K.n * K.n) ∧ ∀ i j, j < K.n → (gm K x).testBit (i * K.n + j) = true → Mem (G x.1 x.2).br i j := by
  have k := allL_iff.1 h.hG x hx
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨k1, k2⟩, k3⟩ := k
  refine ⟨blt_iff.1 k2, fun i j hj hb => ?_⟩
  rw [Nat.eq_of_beq_eq_true k1] at hb
  obtain ⟨a, ha, hb⟩ := orL_sound hb
  have hlt : mk a.2 < 2 ^ K.n := blt_iff.1 (allL_iff.1 k3 a ha)
  have e : Nat.mul (Nat.pow 2 (Nat.mul a.1 K.n)) (mk a.2) = 2 ^ (a.1 * K.n) * mk a.2 := rfl
  rw [e, Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨h1, h2⟩ := hb
  have h3 : i * K.n + j - a.1 * K.n < K.n := by
    by_contra hc
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (not_lt.1 hc)))] at h2
    exact absurd h2 (by decide)
  obtain ⟨e1, e2⟩ := pair_inj (m := K.n) (a := i) (b := j) (c := a.1) (d := i * K.n + j - a.1 * K.n) hj h3 (by omega)
  rw [← e2] at h2
  subst e1
  exact ST.mem_of_mem_rows (cs := a.2) ha (testBit_mk.1 h2)

theorem ag_of (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {a p q : ℕ} {w : Shape} {tg : List Bool} (ha : a < K.na)
    (hp : p < K.m) (hb : (K.A.get a).testBit (q * K.m + p) = true) (hs : SR K G (K.RA.get a) w tg) :
    AG K G As p q w tg := by
  obtain ⟨b, hbm, rfl⟩ := h.iA a ha
  have k := h.hA b hbm
  simp only [ckA, Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨_, k1⟩, k2⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := k
  rw [Nat.eq_of_beq_eq_true k1] at hb
  obtain ⟨qr, hqr, hb⟩ := orL_sound hb
  have hq := blt_iff.1 (allL_iff.1 k2 qr hqr)
  have e : Nat.pow 2 (Nat.add (Nat.mul qr.2 K.m) qr.1) = 2 ^ (qr.2 * K.m + qr.1) := rfl
  rw [e, Nat.testBit_two_pow, decide_eq_true_eq] at hb
  obtain ⟨e1, e2⟩ := pair_inj hq hp hb
  exact ⟨b, hbm, by rw [← e1, ← e2]; exact hqr, hs⟩

theorem good_stepD (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {p m q : ℕ} {w wa : Shape} {t1 t2 : List Bool}
    (h1 : (p = m ∧ w = .nil ∧ t1 = []) ∨ CG K G p m w t1) (h2 : AG K G As m q wa t2) :
    CG K G p q (w ++ wa) (t1 ++ t2) := by
  obtain ⟨D, hwm⟩ := hdim h
  obtain ⟨b, hb, hqr, has⟩ := h2
  have k := h.hA b hb
  simp only [ckA, Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, kq⟩, k5⟩, k6⟩ := k
  have kq := allL_iff.1 kq _ hqr
  simp only [Bool.and_eq_true] at kq
  obtain ⟨m', hsq, hm'⟩ := orL_sound (tb_iff.1 kq.1)
  have e0 : Nat.pow 2 m' = 2 ^ m' := rfl
  rw [e0, Nat.testBit_two_pow, decide_eq_true_eq] at hm'
  rw [hm'] at hsq
  have hm : m < K.m := blt_iff.1 (allL_iff.1 k2 _ hqr)
  rcases h1 with ⟨hpm, hw, ht⟩ | ⟨x, hx, hp, hC, hRs⟩
  · subst hpm; subst hw; subst ht
    obtain ⟨t, htm, hbit⟩ := orL_sound (tb_iff.1 (allL_iff.1 k4 _ hqr))
    have k := allL_iff.1 k3 t htm
    simp only [Bool.and_eq_true] at k
    refine ⟨t, blt_iff.1 k.1, hm, hbit, fun i j hj hij => ?_⟩
    simpa using has i j hj (sub_sound k.2 hij)
  · have hX : (K.XS.get m).testBit x = true := by
      have k := allN_iff.1 h.hX x hx
      simp only [Bool.and_eq_true] at k
      have k := allN_iff.1 k.2 m hm
      simp only [Bool.or_eq_true] at k
      rcases k with k | k
      · exfalso
        have h0 := (sl_iff (q := m) (S := K.C.get x) hwm).2 ⟨hp, hC⟩
        rw [Nat.eq_of_beq_eq_true k] at h0
        simp at h0
      · exact tb_iff.1 k
    obtain ⟨e, he, hbit⟩ := orL_sound (sub_sound k5 (orL_of_mem (f := K.XS.get) hsq hX))
    have e0 : Nat.pow 2 e.1 = 2 ^ e.1 := rfl
    rw [e0, Nat.testBit_two_pow, decide_eq_true_eq] at hbit
    subst hbit
    have k := allL_iff.1 (show allL (fun e : ℕ × List ℕ × List ℕ × List ℕ =>
        (allL (fun t => Nat.blt t K.nc && sub (K.R.get t) (pr K (K.R.get e.1) (K.RA.get b.y) e.2.2.1)) e.2.1) &&
        (Nat.beq (Nat.land (K.C.get e.1) (slm K b.sq)) (Nat.land (K.C.get e.1) (Nat.land (slm K b.sq) (slm K e.2.2.2))) &&
          sub (orL (term K.m K.mb K.wm (K.A.get b.y) (K.C.get e.1)) e.2.2.2) (orL K.C.get e.2.1))) b.es = true from k6) e he
    simp only [Bool.and_eq_true] at k
    obtain ⟨ka, kq', kb⟩ := k
    have hsq' : m ∈ e.2.2.2 := by
      have h1 : (K.C.get e.1 &&& slm K b.sq).testBit (m * K.m + p) = true := by
        rw [Nat.testBit_and, hC, (slm_bit K hwm hp).2 hsq]; rfl
      rw [show K.C.get e.1 &&& slm K b.sq = K.C.get e.1 &&& (slm K b.sq &&& slm K e.2.2.2) from Nat.eq_of_beq_eq_true kq',
        Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at h1
      exact (slm_bit K hwm hp).1 h1.2.2
    have hW := h.hW
    simp only [ckW, Bool.and_eq_true] at hW
    have DM : Dim K.m K.mb K.wm := ⟨by omega, Nat.eq_of_beq_eq_true hW.2.1.1, hwm⟩
    have hA : (K.A.get b.y).testBit (q * K.m + m) = true := by
      rw [Nat.eq_of_beq_eq_true k1]
      refine orL_of_mem hqr ?_
      show (2 ^ (q * K.m + m)).testBit (q * K.m + m) = true
      simp
    have k := sub_sound kb (orL_of_mem hsq' (term_rev DM (blt_iff.1 kq.2) hp hA hC))
    obtain ⟨tk, htk, hbit⟩ := orL_sound k
    have k := allL_iff.1 (show allL (fun t => Nat.blt t K.nc && sub (K.R.get t) (pr K (K.R.get e.1) (K.RA.get b.y) e.2.2.1)) e.2.1 = true from ka) tk htk
    simp only [Bool.and_eq_true] at k
    refine ⟨tk, blt_iff.1 k.1, hp, hbit, fun i j hj hij => ?_⟩
    obtain ⟨l, m1, m2⟩ := prod_sound D hj (sub_sound k.2 hij)
    exact (hRs i l (row_lt (raLt h (blt_iff.1 k0)) m2) m1).append (has l j hj m2)

theorem semT_brk {x y : TL} {t : Bool} {w1 : Shape} {tg : List Bool} (hx : Brk x.1) (hy : Brk y.1)
    (hp : PopOK t x.1 y.1) {P : TL → ℕ} (D : Dim K.n K.cm K.rm)
    (hg : ∀ y : TL, Brk y.1 → gm K y < 2 ^ (K.n * K.n) ∧
      ∀ i j, j < K.n → (gm K y).testBit (i * K.n + j) = true → Mem (G y.1 y.2).br i j)
    (hP : ∀ x : TL, Brk x.1 → ∀ i j, j < K.n → (P x).testBit (i * K.n + j) = true →
      ∃ k, Mem (G x.1 x.2).br i k ∧ SemT G w1 tg k j)
    {i j : ℕ} {k1 k2 : List ℕ} (hj : j < K.n) (h : (brk2 K P x y k1 k2).testBit (i * K.n + j) = true) :
    SemT G (.pair .nil w1 t) (x.2 :: tg ++ [y.2]) i j := by
  have e : brk2 K P x y k1 k2 = pr K (P x) (gm K y) k1 ||| pr K (P (ox x)) (gm K (ox y)) k2 := rfl
  rw [e, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨l, m1, m2⟩ := prod_sound D hj h
    obtain ⟨k, g1, s⟩ := hP x hx i l (row_lt (hg y hy).1 m2) m1
    exact semT_wrap hx hy hp g1 s ((hg y hy).2 l j hj m2)
  · obtain ⟨l, m1, m2⟩ := prod_sound D hj h
    have hy' : Brk (ox y).1 := brk_oth hy
    have hx' : Brk (ox x).1 := brk_oth hx
    obtain ⟨k, g1, s⟩ := hP (ox x) hx' i l (row_lt (hg _ hy').1 m2) m1
    exact semT_wrap hx' hy' (popOK_oth hx hy hp) g1 s ((hg _ hy').2 l j hj m2)

theorem brk_gm (h : CheckD K W G Ws Wf Gs Gf As Rs je js) (y : TL) (hy : Brk y.1) : gm K y < 2 ^ (K.n * K.n) ∧
    ∀ i j, j < K.n → (gm K y).testBit (i * K.n + j) = true → Mem (G y.1 y.2).br i j :=
  gmOK h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_BL hy)))

theorem brk_ne {x : Color} (h : Brk x) : isC1 x = false := by rcases h with h | h <;> rw [h] <;> rfl

theorem soundD (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {et : List Color} {w : Shape} (hm : MS et w) :
    ∀ ls : List TL, ls.map Prod.fst = et → ∀ p q, ls ≠ [] → RunT W p ls q →
      CG K G p q w (ls.map Prod.snd) := by
  obtain ⟨D, hwm⟩ := hdim h
  induction hm with
  | nil => intro ls hls p q hne; exact absurd (List.map_eq_nil_iff.1 hls) hne
  | @skip et w hm ih =>
    intro ls hls p q _ hr
    obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hls
    obtain ⟨c, rfl, hc⟩ := List.map_eq_singleton_iff.1 h2
    obtain ⟨m, hr1, hr2⟩ := (runT_append _ _ _ _).1 hr
    have hr2 := runT_single.1 hr2
    have hat : AG K G As m q (.skip .nil) [c.2] := by
      have k := h.hS
      simp only [ckS, Bool.and_eq_true] at k
      have k2 := allL_iff.1 k.2 _ hr2
      simp only [hc, isC1, Bool.not_true, Bool.false_or] at k2
      obtain ⟨a, ha, hb⟩ := orL_sound (tb_iff.1 k2)
      have k1 := allL_iff.1 (allL_iff.1 k.1 c.2 (by cases c.2 <;> simp)) a ha
      simp only [Bool.and_eq_true] at k1
      refine ag_of h (blt_iff.1 k1.1) (edgeLt h hr2).1 hb (fun i j hj hij => ?_)
      have hg := (gmOK h (x := (c1, c.2)) (by cases c.2 <;> simp)).2 i j hj (sub_sound k1.2 hij)
      exact ⟨[(c1, c.2)], by simpa using MS.skip MS.nil, rfl, runGT_single.2 hg⟩
    have key : CG K G p q (w ++ (.skip .nil)) (l1.map Prod.snd ++ [c.2]) := by
      refine good_stepD h ?_ hat
      by_cases he : l1 = []
      · subst he; exact Or.inl ⟨hr1, hm.nil_of_nil h1.symm, rfl⟩
      · exact Or.inr (ih l1 h1 p m he hr1)
    simpa using key
  | @pair et w et1 w1 x y t hm hm1 hx hy hp ih ih1 =>
    intro ls hls p q _ hr
    have hls : ls.map Prod.fst = et ++ (x :: (et1 ++ [y])) := by simpa using hls
    obtain ⟨l0, lr, rfl, h0, hr0⟩ := List.map_eq_append_iff.1 hls
    obtain ⟨cx, lr', rfl, hcx, hr0'⟩ := List.map_eq_cons_iff.1 hr0
    obtain ⟨l1, ly, rfl, h1, hy'⟩ := List.map_eq_append_iff.1 hr0'
    obtain ⟨cy, rfl, hcy⟩ := List.map_eq_singleton_iff.1 hy'
    have hr : RunT W p (l0 ++ ([cx] ++ (l1 ++ [cy]))) q := by simpa using hr
    obtain ⟨m, hrA, hr⟩ := (runT_append _ _ _ _).1 hr
    obtain ⟨m1, hrx, hr⟩ := (runT_append _ _ _ _).1 hr
    obtain ⟨m2, hr2, hry⟩ := (runT_append _ _ _ _).1 hr
    have hrx := runT_single.1 hrx
    have hry := runT_single.1 hry
    have hx' : Brk cx.1 := hcx ▸ hx
    have hy'' : Brk cy.1 := hcy ▸ hy
    have hp' : PopOK t cx.1 cy.1 := hcx ▸ hcy ▸ hp
    have hx1 := brk_ne hx'
    have hy1 := brk_ne hy''
    have hat : AG K G As m q (.pair .nil w1 t) (cx.2 :: l1.map Prod.snd ++ [cy.2]) := by
      by_cases he : l1 = []
      · subst he
        have hw1 := hm1.nil_of_nil h1.symm
        have hmm : m1 = m2 := hr2
        subst hmm; subst hw1
        have k := h.hE
        simp only [ckE, Bool.and_eq_true] at k
        have hP : (edg K cx).testBit (m1 * K.m + m) = true := edg_bit h hrx hx1
        obtain ⟨a, ha, hb⟩ := ckB_sound h k.2 (mem_BL hx') (mem_BL hy'') hy1 (edgeLt h hrx).1 hP hry
        have k1 := allL_iff.1 (allL_iff.1 (allL_iff.1 ((ckJ_eq K _ _).symm.trans k.1) cx (mem_BL hx')) cy (mem_BL hy'')) a ha
        simp only [Bool.and_eq_true] at k1
        refine ag_of h (blt_iff.1 k1.1) (edgeLt h hrx).1 hb (fun i j hj hij => ?_)
        exact semT_brk (w1 := .nil) (tg := []) hx' hy'' hp' D (brk_gm h)
          (fun x hx i j hj hb => ⟨j, (brk_gm h x hx).2 i j hj hb, [], MS.nil, rfl, rfl⟩) hj (sub_sound k1.2 hij)
      · obtain ⟨z, hz, hm1, hC, hRs⟩ := ih1 l1 h1 m1 m2 he hr2
        obtain ⟨b, hbm, rfl⟩ := h.iR z hz
        have k := h.hR b hbm
        simp only [ckR, Bool.and_eq_true] at k
        have hP := pre_bit h hrx hx1 (edgeLt h hry).1 hC
        obtain ⟨a, ha, hb⟩ := ckB_sound h k.2 (mem_BL hx') (mem_BL hy'') hy1 (edgeLt h hrx).1 hP hry
        have k1 := allL_iff.1 (allL_iff.1 (allL_iff.1 ((ckJ_eq K _ _).symm.trans k.1) cx (mem_BL hx')) cy (mem_BL hy'')) a ha
        simp only [Bool.and_eq_true] at k1
        refine ag_of h (blt_iff.1 k1.1) (edgeLt h hrx).1 hb (fun i j hj hij => ?_)
        refine semT_brk hx' hy'' hp' D (brk_gm h) (fun x hx i j hj hb => ?_) hj (sub_sound k1.2 hij)
        obtain ⟨l, g1, g2⟩ := prod_sound D hj hb
        exact ⟨l, (brk_gm h x hx).2 i l (row_lt (rLt h hz) g2) g1, hRs l j hj g2⟩
    have key : CG K G p q (w ++ (.pair .nil w1 t)) (l0.map Prod.snd ++ (cx.2 :: l1.map Prod.snd ++ [cy.2])) := by
      refine good_stepD h ?_ hat
      by_cases he : l0 = []
      · subst he; exact Or.inl ⟨hrA, hm.nil_of_nil h0.symm, rfl⟩
      · exact Or.inr (ih l0 h0 p m he hrA)
    simpa using key

/-- **Deduplicated certificate soundness** (same conclusion as `cert_soundT`). -/
theorem cert_soundD (h : CheckD K W G Ws Wf Gs Gf As Rs je js) {ls : List TL} {p : ℕ} (hp : p ∈ Ws)
    (hr : RunT W p ls Wf) {w : Shape} (hm : MS (ls.map Prod.fst) w) :
    ∃ ls' : List TL, MS (ls'.map Prod.fst) w ∧ ls'.map Prod.snd = ls.map Prod.snd ∧
      ∃ i ∈ Gs, RunGT G i ls' Gf := by
  obtain ⟨D, hwm⟩ := hdim h
  have hne : ls ≠ [] := by
    rintro rfl
    have e : p = Wf := hr
    have k := h.hN
    simp only [ckN, Bool.and_eq_true] at k
    have k := allL_iff.1 k.2 p hp
    rw [e, Nat.beq_refl] at k; simp at k
  obtain ⟨x, hx, hpm, hC, hsem⟩ := soundD h (hm) ls rfl _ _ hne hr
  have k := h.hF
  simp only [ckF, Bool.and_eq_true] at k
  have hGf : Gf < K.n := blt_iff.1 k.1.1
  have k := allN_iff.1 k.2 x hx
  simp only [Bool.or_eq_true] at k
  rcases k with k | k
  · exfalso
    have h1 : (sl K.m K.wm (K.C.get x) Wf &&& orL (Nat.pow 2) Ws).testBit p = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      refine ⟨(sl_iff hwm).2 ⟨hpm, hC⟩, orL_of_mem hp ?_⟩
      show (2 ^ p).testBit p = true
      rw [Nat.testBit_two_pow_self]
    have e : sl K.m K.wm (K.C.get x) Wf &&& orL (Nat.pow 2) Ws = 0 := Nat.eq_of_beq_eq_true k
    rw [e] at h1; simp at h1
  · have : ∃ i ∈ Gs, tb (K.R.get x) (Nat.add (Nat.mul i K.n) Gf) = true := by
      by_contra hc
      have : allL (fun i => !(tb (K.R.get x) (Nat.add (Nat.mul i K.n) Gf))) Gs = true :=
        allL_iff.2 fun i hi => by
          cases h0 : tb (K.R.get x) (Nat.add (Nat.mul i K.n) Gf) with
          | false => rfl
          | true => exact absurd ⟨i, hi, h0⟩ hc
      rw [this] at k; exact absurd k (by decide)
    obtain ⟨i, hi, hb⟩ := this
    obtain ⟨ls', ms, hg, r⟩ := hsem i Gf hGf (tb_iff.1 hb)
    exact ⟨ls', ms, hg, i, hi, r⟩

end

/-- the keys of a list are `s, s+1, ..., N-1` -/
noncomputable def seqL {α : Type} (f : α → ℕ) (l : List α) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun s N => Nat.beq s N)
    (fun a _ ih s N => cond (Nat.beq (f a) s) (ih (Nat.add s 1) N) false) l

theorem seqL_sound {α : Type} {f : α → ℕ} : ∀ {l : List α} {s N : ℕ}, seqL f l s N = true →
    ∀ a, s ≤ a → a < N → ∃ b ∈ l, f b = a
  | [], s, N, h, a, h1, h2 => by
    have : s = N := Nat.eq_of_beq_eq_true h
    omega
  | b :: l, s, N, h, a, h1, h2 => by
    have e : seqL f (b :: l) s N = cond (Nat.beq (f b) s) (seqL f l (s + 1) N) false := rfl
    rw [e] at h
    cases h0 : Nat.beq (f b) s with
    | false => rw [h0] at h; exact absurd h (by simp)
    | true =>
      rw [h0] at h
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · exact ⟨b, List.mem_cons_self, by rw [Nat.eq_of_beq_eq_true h0, h3]⟩
      · obtain ⟨c, hc, h4⟩ := seqL_sound h a h3 h2
        exact ⟨c, List.mem_cons_of_mem _ hc, h4⟩

theorem idx_of {α : Type} {f : α → ℕ} {l : List α} {N : ℕ} (h : seqL f l 0 N = true) : ∀ a < N, ∃ b ∈ l, f b = a :=
  fun a ha => seqL_sound h a (Nat.zero_le a) ha

end Bernhart
