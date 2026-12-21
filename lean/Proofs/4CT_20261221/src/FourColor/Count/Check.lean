import FourColor.Count.Cert
import FourColor.Count.Embed
import FourColor.CfReducible

/-!
# The block-count reducibility check

`count_check_sound`: a configuration whose contract tree is `cct`, together with a tree `T`
whose missing traces are in the Kempe co-closure (for instance the port's `kempeTree`), and a
weight function `wt` passing two finite checks, is count-reducible:

* `orbCheck`: every balanced chromogram of the ring size whose match set lies in
  `U = {x : x.sum = 0, no zeros, evenize x.dropLast ∈ T}` has weight sum `≥ 0`;
* `clsCheck`: on `U` every class sum (over the six edge permutations) is `≤ 0`, and where it
  is `0` the trace is not a contract trace.

Then `cert_core` puts every outside trace of positive count on a zero class sum, which is
never a contract trace.  All of this runs in the once-rotated ring frame of the port's
`kempeTree`.
-/

namespace FourColor
namespace Count

open Color

/-! ### Rotation -/

theorem rotate_back (t : List Color) : (t.rotate 1).rotate ((t.rotate 1).length - 1) = t := by
  rw [List.length_rotate, List.rotate_rotate]
  rcases t with _ | ⟨a, l⟩
  · simp
  · have : 1 + ((a :: l).length - 1) = (a :: l).length := by simp; omega
    rw [this, List.rotate_length]

theorem rotate_fwd (x : List Color) : (x.rotate (x.length - 1)).rotate 1 = x := by
  rw [List.rotate_rotate]
  rcases x with _ | ⟨a, l⟩
  · simp
  · have : (a :: l).length - 1 + 1 = (a :: l).length := by simp
    rw [this, List.rotate_length]

theorem CountClosed.rotate {P : List Color → Prop} (h : CountClosed P) :
    CountClosed (fun x => P (x.rotate (x.length - 1))) := by
  obtain ⟨N, hP, hsym, ws, hws⟩ := h
  refine ⟨fun x => N (x.rotate (x.length - 1)), fun x => hP _, fun g x => ?_,
    ws.map gramRot, fun x => ?_⟩
  · simp only [List.length_map]
    rw [← List.map_rotate, hsym]
  · simp only
    rw [hws, List.map_map]
    congr 1
    refine List.map_congr_left fun w _ => ?_
    simp only [Function.comp_def]
    rw [← matchg_gramRot, rotate_fwd]

theorem ringTrace_of_rotate {D : Type*} {G : Hypermap D} {r : List D} {y : List Color}
    (h : G.RingTrace (r.rotate 1) y) : G.RingTrace r (y.rotate (y.length - 1)) := by
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨k, hk, ?_⟩
  rw [List.map_rotate, trace_rotate, rotate_back]

/-! ### Color facts -/

theorem completeTrace_dropLast {x : List Color} (hne : x ≠ []) (hs : x.sum = 0) :
    completeTrace x.dropLast = x := by
  have hx := List.dropLast_append_getLast hne
  have hs' : x.dropLast.sum + x.getLast hne = 0 := by
    have := congrArg List.sum hx
    rw [List.sum_append, List.sum_singleton] at this
    rw [this]; exact hs
  rw [Color.add_eq_zero_iff] at hs'
  rw [completeTrace, hs']
  exact hx

theorem dropLast_completeTrace (e : List Color) : (completeTrace e).dropLast = e := by
  simp [completeTrace]

theorem rotate_one_completeTrace {et : List Color} (hne : et ≠ []) (hsum : et.sum = 0) :
    et.rotate 1 = completeTrace et.tail := by
  cases et with
  | nil => exact absurd rfl hne
  | cons e t =>
    rw [List.sum_cons] at hsum
    rw [List.rotate_cons_succ, List.rotate_zero, List.tail_cons, completeTrace,
      Color.add_eq_zero_iff.mp hsum]

theorem bal_of_matchg {x : List Color} {w : Chromogram} (h : matchg [] x w = true)
    (hs : x.sum = 0) : balanced 0 false w = true := by
  have := (matchg_balanced h).2
  rw [hs] at this
  exact this

theorem edgePerm_zero (g : EdgePerm) : g (0 : Color) = 0 := by cases g <;> rfl

theorem sum_map_edgePerm_eq_zero (g : EdgePerm) (x : List Color) :
    (x.map g).sum = 0 ↔ x.sum = 0 := by
  rw [map_sum, ← edgePerm_zero g]
  exact (EdgePerm.apply_injective g).eq_iff

theorem sum_filter_ite {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = (l.map fun a => if p a = true then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases ha : p a = true
    · simp [ha, ih]
    · simp [ha, ih]

/-! ### The checks -/

/-- The candidate set `U` of the once-rotated frame. -/
def inU (n : ℕ) (T : Ctree) (x : List Color) : Bool :=
  decide (x.length = n) && decide ((0 : Color) ∉ x) && decide (x.sum = 0) &&
    Ctree.mem T (evenize x.dropLast)

/-- Every balanced chromogram whose match set lies in `U` has weight sum `≥ 0`. -/
def orbPred (n : ℕ) (T : Ctree) (wt : List Color → ℤ) (w : Chromogram) : Bool :=
  !(balanced 0 false w && (matchList w).all (inU n T)) || decide (0 ≤ ((matchList w).map wt).sum)

def orbCheck (n : ℕ) (T : Ctree) (wt : List Color → ℤ) : Bool :=
  (allGrams n).all (orbPred n T wt)

/-- Every class sum on `U` is `≤ 0`, and `0` only away from the contract tree. -/
def clsPred (T cct : Ctree) (wt : List Color → ℤ) (e : List Color) : Bool :=
  !(decide (e.sum ≠ 0) && Ctree.mem T (evenize e)) ||
    (decide (classSum wt (completeTrace e) < 0) ||
      (decide (classSum wt (completeTrace e) = 0) && !Ctree.mem cct (evenize e)))

def clsCheck (n : ℕ) (T cct : Ctree) (wt : List Color → ℤ) : Bool :=
  (allT (n - 1)).all (clsPred T cct wt)

theorem inU_spec {n : ℕ} {T : Ctree} {x : List Color} (h : inU n T x = true) :
    x.length = n ∧ (0 : Color) ∉ x ∧ x.sum = 0 ∧ Ctree.mem T (evenize x.dropLast) = true := by
  simp only [inU, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem cls_spec {n : ℕ} {T cct : Ctree} {wt : List Color → ℤ}
    (hchk : clsCheck n T cct wt = true) (hpos : 0 < n) {x : List Color} (hx : inU n T x = true) :
    classSum wt x < 0 ∨ (classSum wt x = 0 ∧ Ctree.mem cct (evenize x.dropLast) = false) := by
  obtain ⟨hl, h0, hs, hm⟩ := inU_spec hx
  have hne : x ≠ [] := by rintro rfl; simp at hl; omega
  have hct := completeTrace_dropLast hne hs
  set e := x.dropLast with he
  have he0 : e.sum ≠ 0 := by
    intro h; apply h0; rw [← hct]; exact mem_zero_completeTrace.mpr (Or.inl h)
  have heT : e ∈ allT (n - 1) := by
    refine mem_allT _ _ (by rw [he, List.length_dropLast, hl]) fun c hc => ?_
    rintro rfl
    exact h0 (List.mem_of_mem_dropLast hc)
  have := List.all_eq_true.mp hchk e heT
  unfold clsPred at this
  rw [hct] at this
  simp only [he0, hm, ne_eq, not_false_eq_true, decide_true, Bool.and_self, Bool.not_true,
    Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this

/-- **Soundness of the block-count check.** -/
theorem count_check_sound {cf : Config} {T cct : Ctree} (hc : contractCtree cf = some cct)
    (hco : ∀ e : List Color, e.length = cprsize cf.prog - 1 → Ctree.mem T (evenize e) = false →
      KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1)) (completeTrace e))
    (wt : List Color → ℤ)
    (horb : orbCheck (cprsize cf.prog) T wt = true)
    (hcls : clsCheck (cprsize cf.prog) T cct wt = true) :
    CountReducible (cfmap cf).map (cfring cf) (cfcontract cf) := by
  obtain ⟨hvalid, hcol⟩ := contract_ctreeP hc
  refine ⟨hvalid, fun et htr => ?_⟩
  have hmem := hcol et htr
  set n := cprsize cf.prog with hn
  have hsize : (cfmap cf).cpring.length = n := size_ring_cpmap cf.prog
  have hrr : (cfring cf).reverse = (cfmap cf).cpring := List.reverse_reverse _
  obtain ⟨k, hk, hDet⟩ := htr
  rw [hrr] at hDet ⊢
  have hlen : et.length = n := by rw [hDet]; simpa using hsize
  have hpos : 0 < n := by rw [← hsize]; exact Hypermap.length_cpring_pos
  have hne : et ≠ [] := by rintro rfl; simp at hlen; omega
  have hsum : et.sum = 0 := by rw [hDet]; exact sum_trace _
  intro P' hP' hPet
  by_contra hno
  set Q : List Color → Prop := fun x => P' (x.rotate (x.length - 1)) with hQdef
  have hQ : CountClosed Q := hP'.rotate
  have hQk := hQ.kempeClosed
  have hnoQ : ∀ y, (cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1) y → ¬ Q y :=
    fun y hy hq => hno ⟨_, ringTrace_of_rotate hy, hq⟩
  obtain ⟨N, hiff, hsym, ws, hws⟩ := hQ
  set N0 : List Color → ℕ := fun x => if x.sum = 0 then N x else 0 with hN0def
  set ws0 := ws.filter (fun w => balanced 0 false w) with hws0
  have hN0 : ∀ x, N0 x = (ws0.map fun w => ind (matchg [] x w)).sum := by
    intro x
    rw [hws0, sum_filter_ite]
    by_cases hs : x.sum = 0
    · simp only [hN0def, if_pos hs, hws x]
      congr 1
      refine List.map_congr_left fun w _ => ?_
      by_cases hb : balanced 0 false w = true
      · rw [if_pos hb]
      · rw [if_neg hb]
        cases hm : matchg [] x w
        · rfl
        · exact absurd (bal_of_matchg hm hs) hb
    · simp only [hN0def, if_neg hs]
      symm
      refine List.sum_eq_zero fun t ht => ?_
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp ht
      split_ifs with hb
      · cases hm : matchg [] x w
        · rfl
        · exact absurd (sum_eq_zero_of_matchg hb hm) hs
      · rfl
  have hsym0 : ∀ (g : EdgePerm) x, N0 (x.map g) = N0 x := by
    intro g x
    simp only [hN0def, sum_map_edgePerm_eq_zero, hsym]
  have hbal0 : ∀ w ∈ ws0, balanced 0 false w = true := by
    intro w hw
    rw [hws0, List.mem_filter] at hw
    exact hw.2
  have hA : ∀ x, x.length = n → 0 < N0 x → inU n T x = true := by
    intro x hl hp
    have hs : x.sum = 0 := by
      by_contra hs; simp [hN0def, hs] at hp
    have hNx : 0 < N x := by simpa [hN0def, hs] using hp
    have hQx : Q x := (hiff x).mpr hNx
    have h0 : (0 : Color) ∉ x := by
      rw [hws x] at hNx
      obtain ⟨w, -, hw⟩ := exists_of_sum_pos _ _ hNx
      have hm : matchg [] x w = true := by
        by_contra hm; simp [ind, hm] at hw
      exact matchg_notMem_zero x [] w hm
    have hxne : x ≠ [] := by rintro rfl; simp at hl; omega
    have hmT : Ctree.mem T (evenize x.dropLast) = true := by
      by_contra hm
      have hco' := hco x.dropLast (by rw [List.length_dropLast, hl]) (by simpa using hm)
      rw [completeTrace_dropLast hxne hs] at hco'
      obtain ⟨y, hy, hqy⟩ := hco' Q hQk hQx
      exact hnoQ y hy hqy
    simp only [inU, hl, h0, hs, hmT, decide_true, not_false_eq_true, Bool.and_self]
  have horb' : ∀ w ∈ allGrams n, balanced 0 false w = true → (matchList w).all (inU n T) = true →
      0 ≤ ((matchList w).map wt).sum := by
    intro w hw hb hall
    have := List.all_eq_true.mp horb w hw
    simpa [orbPred, hb, hall] using this
  have hcls' : ∀ x, x.length = n → inU n T x = true → classSum wt x ≤ 0 := by
    intro x _ hx
    rcases cls_spec hcls hpos hx with h | h
    · exact h.le
    · exact h.1.le
  have core := cert_core N0 ws0 hN0 hsym0 n (inU n T) wt hbal0 hA horb' hcls'
  -- the contract trace, rotated
  set x0 := et.rotate 1 with hx0
  have hx0c : x0 = completeTrace et.tail := rotate_one_completeTrace hne hsum
  have hl0 : x0.length = n := by rw [hx0, List.length_rotate, hlen]
  have hs0 : x0.sum = 0 := by rw [hx0c]; exact sum_completeTrace _
  have hQ0 : Q x0 := by
    show P' (x0.rotate (x0.length - 1))
    rw [hx0, rotate_back]; exact hPet
  have hp0 : 0 < N0 x0 := by simp only [hN0def, if_pos hs0]; exact (hiff x0).mp hQ0
  have hc0 := core x0 hl0 hp0
  rcases cls_spec hcls hpos (hA x0 hl0 hp0) with h | h
  · omega
  · have := h.2
    rw [hx0c, dropLast_completeTrace, hmem] at this
    exact absurd this (by decide)

/-- The check against the port's Kempe closure tree. -/
def countCheck (cf : Config) (wt : List Color → ℤ) : Bool :=
  match contractCtree cf with
  | none => false
  | some cct => orbCheck (cprsize cf.prog) (kempeTree cf.prog) wt &&
      clsCheck (cprsize cf.prog) (kempeTree cf.prog) cct wt

theorem countCheck_sound {cf : Config} {wt : List Color → ℤ} (h : countCheck cf wt = true) :
    CountReducible (cfmap cf).map (cfring cf) (cfcontract cf) := by
  unfold countCheck at h
  rcases hc : contractCtree cf with _ | cct
  · rw [hc] at h; exact absurd h (by simp)
  rw [hc] at h
  simp only [Bool.and_eq_true] at h
  exact count_check_sound hc (fun e hl hm => (not_mem_kempeTree_iff cf.prog hl).mp hm) wt h.1 h.2

end Count
end FourColor

namespace FourColor
namespace Count

/-! ### Weight tries -/

/-- A trie of integer weights over traces with colors `c1, c2, c3`. -/
inductive WTree where
  | nil : WTree
  | leaf (z : ℤ) : WTree
  | node (a b c : WTree) : WTree

def WTree.get : WTree → List Color → ℤ
  | .leaf z, [] => z
  | .node a _ _, .c1 :: x => a.get x
  | .node _ b _, .c2 :: x => b.get x
  | .node _ _ c, .c3 :: x => c.get x
  | _, _ => 0

def WTree.insert : WTree → List Color → ℤ → WTree
  | _, [], z => .leaf z
  | .node a b c, .c1 :: x, z => .node (a.insert x z) b c
  | .node a b c, .c2 :: x, z => .node a (b.insert x z) c
  | .node a b c, .c3 :: x, z => .node a b (c.insert x z)
  | .node a b c, .c0 :: _, _ => .node a b c
  | _, .c1 :: x, z => .node (WTree.nil.insert x z) .nil .nil
  | _, .c2 :: x, z => .node .nil (WTree.nil.insert x z) .nil
  | _, .c3 :: x, z => .node .nil .nil (WTree.nil.insert x z)
  | t, .c0 :: _, _ => t

def colOf : ℕ → Color
  | 1 => .c1 | 2 => .c2 | 3 => .c3 | _ => .c0

/-- Base-4 decoding of a trace code of length `n`, first color least significant. -/
def decodeT : ℕ → ℕ → List Color
  | 0, _ => []
  | k + 1, c => colOf (c % 4) :: decodeT k (c / 4)

/-- Unpack `k` entries of `eb = cb + 1 + ab` bits: code, sign, absolute value. -/
def unpackW (cb eb : ℕ) : ℕ → ℕ → List (ℕ × ℤ)
  | 0, _ => []
  | k + 1, N =>
    let e := N % 2 ^ eb
    let c := e % 2 ^ cb
    let a : ℤ := ((e / 2 ^ (cb + 1) : ℕ) : ℤ)
    (c, if (e / 2 ^ cb) % 2 = 1 then -a else a) :: unpackW cb eb k (N / 2 ^ eb)

def WTree.ofData (n : ℕ) (l : List (ℕ × ℤ)) : WTree :=
  l.foldl (fun t p => t.insert (decodeT n p.1) p.2) .nil

end Count
end FourColor

namespace FourColor
namespace Count

/-- A list check split into chunks of size `c`. -/
theorem all_of_chunks {α : Type*} (l : List α) (p : α → Bool) (c n : ℕ) (hlen : l.length ≤ n * c)
    (h : ∀ k < n, ((l.drop (k * c)).take c).all p = true) : l.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.mul_zero] at hlen; omega
    · exact h0
  have hk : i / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]; omega
  have := List.all_eq_true.mp (h (i / c) hk)
  have hm : i % c < ((l.drop (i / c * c)).take c).length := by
    simp only [List.length_take, List.length_drop]
    have := Nat.mod_lt i hc
    have := Nat.div_add_mod' i c
    omega
  have hx' := this _ (List.getElem_mem hm)
  simp only [List.getElem_take, List.getElem_drop] at hx'
  have : i / c * c + i % c = i := Nat.div_add_mod' i c
  simp only [this] at hx'
  exact hx'

/-- Soundness with the Kempe tree and the contract tree given as literals. -/
theorem count_check_sound_lit {cf : Config} {T cct : Ctree} (hc : contractCtree cf = some cct)
    (hT : kempeTree cf.prog = T) (wt : List Color → ℤ)
    (horb : orbCheck (cprsize cf.prog) T wt = true)
    (hcls : clsCheck (cprsize cf.prog) T cct wt = true) :
    CountReducible (cfmap cf).map (cfring cf) (cfcontract cf) :=
  count_check_sound hc (fun _ hl hm => (not_mem_kempeTree_iff cf.prog hl).mp (hT ▸ hm)) wt horb hcls

end Count
end FourColor
