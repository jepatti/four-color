module

public import Bernhart.Check

@[expose] public section

namespace Bernhart
open Fam Fam.Color Fam.Sym
variable (K : Cfg)
/-- `pr K (K.R.get x) Y ks` with the number of the summary written in the low `s` bits (`T = 2 ^ s`): the kernel's cache tells
numbers apart by their low 64 bits only, and without the tag all sparse tables share one bucket -/
noncomputable def prx (T s x Y : ℕ) (ks : List ℕ) : ℕ :=
  fc (Nat.add (Nat.mul (K.R.get x) T) (Nat.mod x T)) fun X => fc Y fun Y => fc K.n fun n => fc K.cm fun cm => fc K.rm fun rm =>
    orL (fun k => Nat.mul (Nat.land (Nat.shiftRight X (Nat.add s k)) cm) (Nat.land (Nat.shiftRight Y (Nat.mul k n)) rm)) ks
theorem tag_shift (R x k T s : ℕ) (h : T = 2 ^ s) :
    Nat.shiftRight (Nat.add (Nat.mul R T) (Nat.mod x T)) (Nat.add s k) = Nat.shiftRight R k := by
  have hT : 0 < T := by rw [h]; exact Nat.two_pow_pos s
  have e : (R * T + x % T) / T = R := by
    rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt (Nat.mod_lt _ hT), Nat.add_zero]
  show (R * T + x % T) >>> (s + k) = R >>> k
  rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ s, ← h, e]
theorem prx_eq {T s : ℕ} (h : T = 2 ^ s) (x Y : ℕ) (ks : List ℕ) : prx K T s x Y ks = pr K (K.R.get x) Y ks :=
  congrArg (fun f => orL f ks) (funext fun k => congrArg (fun z => Nat.mul (Nat.land z K.cm) (Nat.land (Nat.shiftRight Y (Nat.mul k K.n)) K.rm))
    (tag_shift (K.R.get x) x k T s h))
def T64 : ℕ := 18446744073709551616
def S64 : ℕ := 64
theorem two64 : T64 = 2 ^ S64 := by unfold T64 S64; norm_num
/-- `ckA` with tagged numbers: what the kernel evaluates -/
noncomputable def ckAt (b : AB) : Bool :=
  Nat.blt b.y K.na && Nat.beq (K.A.get b.y) (orL (fun qr => Nat.pow 2 (Nat.add (Nat.mul qr.2 K.m) qr.1)) b.qs) &&
  allL (fun qr => Nat.blt qr.1 K.m) b.qs &&
  allL (fun t => Nat.blt t K.nc && sub (K.R.get t) (K.RA.get b.y)) b.d &&
  allL (fun qr => tb (orL K.C.get b.d) (Nat.add (Nat.mul qr.2 K.m) qr.1)) b.qs &&
  allL (fun qr => tb (orL (Nat.pow 2) b.sq) qr.1 && Nat.blt qr.2 K.m) b.qs &&
  sub (orL K.XS.get b.sq) (orL (fun e => Nat.pow 2 e.1) b.es) &&
  (fc (slm K b.sq) fun Q => fc (K.RA.get b.y) fun Y => fc (K.A.get b.y) fun A => allL (fun e =>
    (fc (prx K T64 S64 e.1 Y e.2.2.1) fun P => allL (fun t => Nat.blt t K.nc && sub (K.R.get t) P) e.2.1) &&
    (fc (K.C.get e.1) fun C => Nat.beq (Nat.land C Q) (Nat.land C (Nat.land Q (slm K e.2.2.2))) &&
      sub (fc K.m fun m => fc K.mb fun mb => fc K.wm fun wm => orL (term m mb wm A C) e.2.2.2) (orL K.C.get e.2.1)))
    b.es)

theorem ckAt_eq (b : AB) : ckAt K b = ckA K b := by
  unfold ckAt ckA
  simp only [prx_eq K two64]

theorem sub_of {a b : ℕ} (h : ∀ i, a.testBit i = true → b.testBit i = true) : sub a b = true := by
  have : a &&& b = a := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    cases e : a.testBit i with
    | false => rfl
    | true => rw [h i e]; rfl
  show Nat.beq (a &&& b) a = true
  rw [this]; exact Nat.beq_refl a

/-- the numbers `f a` below each other, `w` bits each, the head lowest -/
noncomputable def stk {α : Type} (w : ℕ) (f : α → ℕ) (l : List α) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.lor (Nat.shiftLeft ih w) (f a)) l
theorem stk_cons {α : Type} (w : ℕ) (f : α → ℕ) (a : α) (l : List α) : stk w f (a :: l) = (stk w f l <<< w) ||| f a := rfl
/-- upwards: a bit of a member is a bit of the stack -/
theorem stk_of {α : Type} {w : ℕ} {f : α → ℕ} {a : α} : ∀ {l : List α}, a ∈ l → ∃ i, (∃ b, l[i]? = some b ∧ b = a) ∧
    ∀ p, (f a).testBit p = true → (stk w f l).testBit (i * w + p) = true
  | b :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · refine ⟨0, ⟨a, rfl, rfl⟩, fun p hp => ?_⟩
      rw [stk_cons, Nat.testBit_or, Nat.zero_mul, Nat.zero_add, hp, Bool.or_true]
    · obtain ⟨i, ⟨c, h1, h2⟩, h3⟩ := stk_of h
      refine ⟨i + 1, ⟨c, h1, h2⟩, fun p hp => ?_⟩
      rw [stk_cons, Nat.testBit_or, Nat.testBit_shiftLeft, show (i + 1) * w + p - w = i * w + p by rw [Nat.succ_mul]; omega, h3 p hp,
        decide_eq_true (show (i + 1) * w + p ≥ w by rw [Nat.succ_mul]; omega)]
      rfl
/-- downwards: a bit of the stack in the slice of a member is a bit of the member -/
theorem stk_at {α : Type} {w : ℕ} {f : α → ℕ} {a : α} : ∀ {l : List α} {i p : ℕ}, (∀ b ∈ l, f b < 2 ^ w) → l[i]? = some a → p < w →
    (stk w f l).testBit (i * w + p) = true → (f a).testBit p = true
  | [], i, p, _, h, _, _ => by simp at h
  | b :: l, 0, p, _, h, hp, ht => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    rw [stk_cons, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_mul, Nat.zero_add, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ht | ht
    · omega
    · exact ht
  | b :: l, i + 1, p, hb, h, hp, ht => by
    have hf : (f b).testBit ((i + 1) * w + p) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (hb b List.mem_cons_self) (Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul]; omega)))
    rw [stk_cons, Nat.testBit_or, hf, Bool.or_false, Nat.testBit_shiftLeft, Bool.and_eq_true] at ht
    have ht := ht.2
    rw [show (i + 1) * w + p - w = i * w + p by rw [Nat.succ_mul]; omega] at ht
    exact stk_at (fun c hc => hb c (List.mem_cons_of_mem _ hc)) (by simpa using h) hp ht

theorem term_sound' {n r cm rm X Y k i j : ℕ} (hn : 0 < n) (hc : cm = colMask n r) (hr : rm = 2 ^ n - 1) (hj : j < n)
    (h : (term n cm rm X Y k).testBit (i * n + j) = true) :
    X.testBit (i * n + k) = true ∧ Y.testBit (k * n + j) = true := by
  have e : term n cm rm X Y k = ((X >>> k) &&& cm) * ((Y >>> (k * n)) &&& rm) := rfl
  rw [e, hc, hr, Nat.and_two_pow_sub_one_eq_mod] at h
  obtain ⟨h1, h2⟩ := spread_mul hn (Nat.mod_lt _ (Nat.two_pow_pos n)) hj _ _ _ h
  rw [Nat.testBit_shiftRight] at h1
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true] at h2
  exact ⟨by rw [Nat.add_comm]; exact h1, h2.2⟩

section
variable (K : Cfg)

/-- a group: middle states, then members `(x, targets, sources)` -/
abbrev Gr := List ℕ × List (ℕ × List ℕ × List ℕ)
/-- atom `y` with its sources in groups -/
structure AGr where
  y : ℕ
  qs : List (ℕ × ℕ)
  sq : List ℕ
  d : List ℕ
  gs : List Gr

noncomputable def ung (gs : List Gr) : List (ℕ × List ℕ × List ℕ × List ℕ) :=
  List.rec (motive := fun _ => List (ℕ × List ℕ × List ℕ × List ℕ)) []
    (fun g _ ih => List.rec (motive := fun _ => List (ℕ × List ℕ × List ℕ × List ℕ)) ih (fun e _ r => (e.1, e.2.1, g.1, e.2.2) :: r) g.2) gs
noncomputable def toAB (b : AGr) : AB := ⟨b.y, b.qs, b.sq, b.d, ung b.gs⟩
theorem ung_cons (g : Gr) (gs : List Gr) : ung (g :: gs) = g.2.map (fun e => (e.1, e.2.1, g.1, e.2.2)) ++ ung gs := by
  have : ∀ l : List (ℕ × List ℕ × List ℕ), List.rec (motive := fun _ => List (ℕ × List ℕ × List ℕ × List ℕ)) (ung gs)
      (fun e _ r => (e.1, e.2.1, g.1, e.2.2) :: r) l = l.map (fun e => (e.1, e.2.1, g.1, e.2.2)) ++ ung gs := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => exact congrArg _ ih
  exact this g.2
theorem mem_ung {e : ℕ × List ℕ × List ℕ × List ℕ} : ∀ {gs : List Gr}, e ∈ ung gs → ∃ g ∈ gs, e.2.2.1 = g.1 ∧ (e.1, e.2.1, e.2.2.2) ∈ g.2
  | [], h => by cases h
  | g :: gs, h => by
    rw [ung_cons, List.mem_append, List.mem_map] at h
    rcases h with ⟨a, ha, rfl⟩ | h
    · exact ⟨g, List.mem_cons_self, rfl, ha⟩
    · obtain ⟨g', h1, h2⟩ := mem_ung h
      exact ⟨g', List.mem_cons_of_mem _ h1, h2⟩

/-- the part of `ckA` without products -/
noncomputable def ckA0 (b : AB) : Bool :=
  Nat.blt b.y K.na && Nat.beq (K.A.get b.y) (orL (fun qr => Nat.pow 2 (Nat.add (Nat.mul qr.2 K.m) qr.1)) b.qs) &&
  allL (fun qr => Nat.blt qr.1 K.m) b.qs &&
  allL (fun t => Nat.blt t K.nc && sub (K.R.get t) (K.RA.get b.y)) b.d &&
  allL (fun qr => tb (orL K.C.get b.d) (Nat.add (Nat.mul qr.2 K.m) qr.1)) b.qs &&
  allL (fun qr => tb (orL (Nat.pow 2) b.sq) qr.1 && Nat.blt qr.2 K.m) b.qs &&
  sub (orL K.XS.get b.sq) (orL (fun e => Nat.pow 2 e.1) b.es) &&
  (fc (slm K b.sq) fun Q => fc (K.A.get b.y) fun A => allL (fun e =>
    (allL (fun t => Nat.blt t K.nc) e.2.1 && Nat.blt e.1 K.nc) &&
    (fc (K.C.get e.1) fun C => Nat.beq (Nat.land C Q) (Nat.land C (Nat.land Q (slm K e.2.2.2))) &&
      sub (fc K.m fun m => fc K.mb fun mb => fc K.wm fun wm => orL (term m mb wm A C) e.2.2.2) (orL K.C.get e.2.1)))
    b.es)

/-- one group: `nn = n * n`, `cb` the column mask of the stack, `T = 2 ^ s` the tag -/
noncomputable def ckG1 (T s nn cb Y : ℕ) (g : Gr) : Bool :=
  fc (stk nn (fun e => K.R.get e.1) g.2) fun X0 => fc (Nat.add (Nat.mul X0 T) (Nat.mod (orL (fun e => e.1) g.2) T)) fun X => fc K.n fun n => fc K.rm fun rm =>
    sub (stk nn (fun e => orL K.R.get e.2.1) g.2)
      (orL (fun k => Nat.mul (Nat.land (Nat.shiftRight X (Nat.add s k)) cb) (Nat.land (Nat.shiftRight Y (Nat.mul k n)) rm)) g.1)
noncomputable def ckAg (nn cb : ℕ) (b : AGr) : Bool :=
  ckA0 K (toAB b) && fc (K.RA.get b.y) fun Y => allL (ckG1 K T64 S64 nn cb Y) b.gs

variable {K}
/-- all closed summary tables fit into `n * n` bits -/
theorem ckG1_sound {r T s nn cb Y : ℕ} (D : Dim K.n K.cm K.rm) (hR : ∀ x < K.nc, K.R.get x < 2 ^ (K.n * K.n)) (hT : T = 2 ^ s)
    (hnn : nn = K.n * K.n) (hcb : cb = colMask K.n r) (hY : Y < 2 ^ (K.n * K.n)) {g : Gr} (h : ckG1 K T s nn cb Y g = true)
    (hx : ∀ e ∈ g.2, e.1 < K.nc) {e : ℕ × List ℕ × List ℕ} (he : e ∈ g.2) {t : ℕ} (ht : t ∈ e.2.1) (htn : t < K.nc) :
    sub (K.R.get t) (pr K (K.R.get e.1) Y g.1) = true := by
  have hn := D.pos
  have h : sub (stk nn (fun e => orL K.R.get e.2.1) g.2)
      (orL (fun k => Nat.mul (Nat.land (Nat.shiftRight (Nat.add (Nat.mul (stk nn (fun e => K.R.get e.1) g.2) T)
        (Nat.mod (orL (fun e => e.1) g.2) T)) (Nat.add s k)) cb) (Nat.land (Nat.shiftRight Y (Nat.mul k K.n)) K.rm)) g.1) = true := h
  simp only [tag_shift _ _ _ T s hT] at h
  refine sub_of fun p hp => ?_
  have hpn : p < K.n * K.n := by
    by_contra hc
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hR t htn) (Nat.pow_le_pow_right (by decide) (by omega)))] at hp
    cases hp
  obtain ⟨i, ⟨e', hi, rfl⟩, hu⟩ := stk_of (w := nn) (f := fun e : ℕ × List ℕ × List ℕ => orL K.R.get e.2.1) he
  have h1 := sub_sound h (hu p (orL_of_mem ht hp))
  obtain ⟨k, hk, h1⟩ := orL_sound h1
  have hi' : p / K.n < K.n := Nat.div_lt_of_lt_mul hpn
  have hj : p % K.n < K.n := Nat.mod_lt _ hn
  have e1 : i * nn + p = (i * K.n + p / K.n) * K.n + p % K.n := by
    rw [hnn, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm (p / K.n), Nat.div_add_mod]
  have e2 : p = p / K.n * K.n + p % K.n := by rw [Nat.mul_comm, Nat.div_add_mod]
  rw [e1] at h1
  obtain ⟨m1, m2⟩ := term_sound' hn hcb D.hr hj h1
  have hk' : k < K.n := row_lt hY m2
  have m1 : (K.R.get e'.1).testBit (p / K.n * K.n + k) = true := by
    refine stk_at (w := nn) (f := fun e : ℕ × List ℕ × List ℕ => K.R.get e.1) (i := i) (fun b hb => by rw [hnn]; exact hR _ (hx b hb)) hi ?_ ?_
    · rw [hnn]
      calc p / K.n * K.n + k < p / K.n * K.n + K.n := by omega
        _ = (p / K.n + 1) * K.n := by rw [Nat.succ_mul]
        _ ≤ K.n * K.n := Nat.mul_le_mul_right _ hi'
    · rw [hnn, show i * (K.n * K.n) + (p / K.n * K.n + k) = (i * K.n + p / K.n) * K.n + k by rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]]
      rw [← hnn]; exact m1
  rw [pr_eq, e2]
  exact orL_of_mem hk (term_rev D hi' hj m1 m2)

theorem ckAg_eq {r nn cb : ℕ} (D : Dim K.n K.cm K.rm) (hR : ∀ x < K.nc, K.R.get x < 2 ^ (K.n * K.n)) (hA : ∀ a < K.na, K.RA.get a < 2 ^ (K.n * K.n))
    (hnn : nn = K.n * K.n) (hcb : cb = colMask K.n r) {b : AGr} (h : ckAg K nn cb b = true) : ckA K (toAB b) = true := by
  have h : ckA0 K (toAB b) = true ∧ allL (ckG1 K T64 S64 nn cb (K.RA.get b.y)) b.gs = true := by
    rw [← Bool.and_eq_true]; exact h
  obtain ⟨h0, hg⟩ := h
  unfold ckA0 at h0
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := h0
  unfold ckA
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, ?_⟩
  have k7 := allL_iff.1 (show allL (fun e : ℕ × List ℕ × List ℕ × List ℕ => (allL (fun t => Nat.blt t K.nc) e.2.1 && Nat.blt e.1 K.nc) &&
    (Nat.beq (Nat.land (K.C.get e.1) (slm K (toAB b).sq)) (Nat.land (K.C.get e.1) (Nat.land (slm K (toAB b).sq) (slm K e.2.2.2))) &&
      sub (orL (term K.m K.mb K.wm (K.A.get (toAB b).y) (K.C.get e.1)) e.2.2.2) (orL K.C.get e.2.1))) (toAB b).es = true from k7)
  show allL (fun e : ℕ × List ℕ × List ℕ × List ℕ => (allL (fun t => Nat.blt t K.nc && sub (K.R.get t) (pr K (K.R.get e.1) (K.RA.get b.y) e.2.2.1)) e.2.1) &&
    (Nat.beq (Nat.land (K.C.get e.1) (slm K (toAB b).sq)) (Nat.land (K.C.get e.1) (Nat.land (slm K (toAB b).sq) (slm K e.2.2.2))) &&
      sub (orL (term K.m K.mb K.wm (K.A.get (toAB b).y) (K.C.get e.1)) e.2.2.2) (orL K.C.get e.2.1))) (ung b.gs) = true
  refine allL_iff.2 fun e he => ?_
  have k := k7 e he
  simp only [Bool.and_eq_true] at k ⊢
  refine ⟨allL_iff.2 fun t ht => ?_, k.2⟩
  have htn := allL_iff.1 k.1.1 t ht
  obtain ⟨g, hgm, e1, e2⟩ := mem_ung he
  rw [Bool.and_eq_true]
  refine ⟨htn, ?_⟩
  rw [e1]
  refine ckG1_sound D hR two64 hnn hcb (hA _ (blt_iff.1 k0)) (allL_iff.1 hg g hgm) (fun a ha => ?_) e2 ht (blt_iff.1 htn)
  have : (a.1, a.2.1, g.1, a.2.2) ∈ ung b.gs := by
    clear hg he e1 e2 k k7
    generalize b.gs = l at hgm
    induction l with
    | nil => cases hgm
    | cons c l ih =>
      rw [ung_cons, List.mem_append, List.mem_map]
      rcases List.mem_cons.1 hgm with rfl | hgm
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr (ih hgm)
  have k := k7 _ this
  simp only [Bool.and_eq_true] at k
  exact blt_iff.1 k.1.2

/-- the bounds from the size check `ckN` -/
theorem bnd {W : TEdges} {Ws : List ℕ} {Wf : ℕ} (hN : ckN K W Ws Wf = true) (hX : ckXS K = true) : Dim K.n K.cm K.rm ∧
    (∀ x < K.nc, K.R.get x < 2 ^ (K.n * K.n)) ∧ (∀ a < K.na, K.RA.get a < 2 ^ (K.n * K.n)) := by
  have k := hN
  simp only [ckN, Bool.and_eq_true] at k
  refine ⟨⟨blt_iff.1 k.1.1.1.1.1.1, Nat.eq_of_beq_eq_true k.1.1.1.1.1.2, Nat.eq_of_beq_eq_true k.1.1.1.1.2⟩, fun x hx => ?_,
    fun a ha => blt_iff.1 (allN_iff.1 k.1.1.2 a ha)⟩
  have k := allN_iff.1 hX x hx
  simp only [Bool.and_eq_true] at k
  exact blt_iff.1 k.1
end
/-- from the grouped checks of a block to the block of the soundness proof -/
theorem all_map {f : AGr → Bool} {g : AB → Bool} (h : ∀ b, f b = true → g (toAB b) = true) {l : List AGr} (hl : allL f l = true) :
    ∀ b ∈ l.map toAB, g b = true := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact h a (allL_iff.1 hl a ha)

structure Ent (K : Cfg) where
  x : ℕ
  r : ℕ
  c : ℕ
  hr : Nat.beq (K.R.get x) r = true
  hc : Nat.beq (K.C.get x) c = true
theorem Ent.r_eq {K : Cfg} (e : Ent K) : e.r = K.R.get e.x := (Nat.eq_of_beq_eq_true e.hr).symm
theorem Ent.c_eq {K : Cfg} (e : Ent K) : e.c = K.C.get e.x := (Nat.eq_of_beq_eq_true e.hc).symm

/-- atom `y` with its sources in groups of entries -/
structure AEn (K : Cfg) where
  y : ℕ
  qs : List (ℕ × ℕ)
  sq : List ℕ
  d : List (Ent K)
  gs : List (List ℕ × List (Ent K × List (Ent K) × List ℕ))

section
variable {K : Cfg}
def toMem (e : Ent K × List (Ent K) × List ℕ) : ℕ × List ℕ × List ℕ := (e.1.x, e.2.1.map Ent.x, e.2.2)
def toGr (g : List ℕ × List (Ent K × List (Ent K) × List ℕ)) : Gr := (g.1, g.2.map toMem)
def toAGr (b : AEn K) : AGr := ⟨b.y, b.qs, b.sq, b.d.map Ent.x, b.gs.map toGr⟩

variable (K)
noncomputable def ckMe (Q A : ℕ) (e : Ent K × List (Ent K) × List ℕ) : Bool :=
  (allL (fun t : Ent K => Nat.blt t.x K.nc) e.2.1 && Nat.blt e.1.x K.nc) &&
    (fc e.1.c fun C => Nat.beq (Nat.land C Q) (Nat.land C (Nat.land Q (slm K e.2.2))) &&
      sub (fc K.m fun m => fc K.mb fun mb => fc K.wm fun wm => orL (term m mb wm A C) e.2.2) (orL Ent.c e.2.1))
noncomputable def ckGe (T s nn cb Y : ℕ) (g : List ℕ × List (Ent K × List (Ent K) × List ℕ)) : Bool :=
  fc (stk nn (fun e => e.1.r) g.2) fun X0 => fc (Nat.add (Nat.mul X0 T) (Nat.mod (orL (fun e => e.1.x) g.2) T)) fun X => fc K.n fun n => fc K.rm fun rm =>
    sub (stk nn (fun e => orL Ent.r e.2.1) g.2)
      (orL (fun k => Nat.mul (Nat.land (Nat.shiftRight X (Nat.add s k)) cb) (Nat.land (Nat.shiftRight Y (Nat.mul k n)) rm)) g.1)
/-- `ckAg` on entries: what the kernel evaluates -/
noncomputable def ckAe (nn cb : ℕ) (b : AEn K) : Bool :=
  (Nat.blt b.y K.na && Nat.beq (K.A.get b.y) (orL (fun qr => Nat.pow 2 (Nat.add (Nat.mul qr.2 K.m) qr.1)) b.qs) &&
  allL (fun qr => Nat.blt qr.1 K.m) b.qs &&
  fc (K.RA.get b.y) (fun Y => allL (fun t : Ent K => Nat.blt t.x K.nc && sub t.r Y) b.d) &&
  fc (orL Ent.c b.d) (fun D => allL (fun qr => tb D (Nat.add (Nat.mul qr.2 K.m) qr.1)) b.qs) &&
  fc (orL (Nat.pow 2) b.sq) (fun S => allL (fun qr => tb S qr.1 && Nat.blt qr.2 K.m) b.qs) &&
  sub (orL K.XS.get b.sq) (orL (fun g => orL (fun e => Nat.pow 2 e.1.x) g.2) b.gs) &&
  (fc (slm K b.sq) fun Q => fc (K.A.get b.y) fun A => allL (fun g => allL (ckMe K Q A) g.2) b.gs)) &&
  fc (K.RA.get b.y) fun Y => allL (ckGe K T64 S64 nn cb Y) b.gs

variable {K}
theorem orL_map {α β : Type} (f : β → ℕ) (h : α → β) : ∀ l : List α, orL f (l.map h) = orL (fun a => f (h a)) l
  | [] => rfl
  | a :: l => congrArg (Nat.lor (f (h a))) (orL_map f h l)
theorem allL_map {α β : Type} (f : β → Bool) (h : α → β) : ∀ l : List α, allL f (l.map h) = allL (fun a => f (h a)) l
  | [] => rfl
  | a :: l => congrArg (fun z => cond (f (h a)) z false) (allL_map f h l)
theorem stk_map {α β : Type} (w : ℕ) (f : β → ℕ) (h : α → β) : ∀ l : List α, stk w f (l.map h) = stk w (fun a => f (h a)) l
  | [] => rfl
  | a :: l => congrArg (fun z => Nat.lor (Nat.shiftLeft z w) (f (h a))) (stk_map w f h l)
theorem orL_app {α : Type} (f : α → ℕ) (a b : List α) : orL f (a ++ b) = orL f a ||| orL f b := by
  induction a with
  | nil => exact (Nat.zero_or _).symm
  | cons c a ih =>
    show f c ||| orL f (a ++ b) = (f c ||| orL f a) ||| orL f b
    rw [ih, Nat.or_assoc]
theorem orL_ung (f : ℕ × List ℕ × List ℕ × List ℕ → ℕ) : ∀ gs : List Gr,
    orL f (ung gs) = orL (fun g => orL (fun e => f (e.1, e.2.1, g.1, e.2.2)) g.2) gs
  | [] => rfl
  | g :: gs => by
    rw [ung_cons, orL_app, orL_map, orL_ung f gs]; rfl

theorem ckGe_eq (T s nn cb Y : ℕ) (g : List ℕ × List (Ent K × List (Ent K) × List ℕ)) : ckGe K T s nn cb Y g = ckG1 K T s nn cb Y (toGr g) := by
  unfold ckGe ckG1 toGr
  have e1 : stk nn (fun e : ℕ × List ℕ × List ℕ => K.R.get e.1) (g.2.map toMem) = stk nn (fun e => e.1.r) g.2 := by
    rw [stk_map]; exact congrArg (fun f => stk nn f g.2) (funext fun e => e.1.r_eq.symm)
  have e2 : stk nn (fun e : ℕ × List ℕ × List ℕ => orL K.R.get e.2.1) (g.2.map toMem) = stk nn (fun e => orL Ent.r e.2.1) g.2 := by
    rw [stk_map]
    refine congrArg (fun f => stk nn f g.2) (funext fun e => ?_)
    show orL K.R.get (e.2.1.map Ent.x) = _
    rw [orL_map]; exact congrArg (fun f => orL f e.2.1) (funext fun t => t.r_eq.symm)
  have e3 : orL (fun e : ℕ × List ℕ × List ℕ => e.1) (g.2.map toMem) = orL (fun e => e.1.x) g.2 := by rw [orL_map]; rfl
  simp only [e1, e2, e3]

theorem ckAe_eq {r nn cb : ℕ} (D : Dim K.n K.cm K.rm) (hR : ∀ x < K.nc, K.R.get x < 2 ^ (K.n * K.n)) (hA : ∀ a < K.na, K.RA.get a < 2 ^ (K.n * K.n))
    (hnn : nn = K.n * K.n) (hcb : cb = colMask K.n r) {b : AEn K} (h : ckAe K nn cb b = true) : ckA K (toAB (toAGr b)) = true := by
  refine ckAg_eq D hR hA hnn hcb ?_
  unfold ckAe at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h, h8⟩ := h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := h
  have hd : orL K.C.get (b.d.map Ent.x) = orL Ent.c b.d := by
    rw [orL_map]; exact congrArg (fun f => orL f b.d) (funext fun t => t.c_eq.symm)
  have k8 : allL (ckG1 K T64 S64 nn cb (K.RA.get b.y)) (b.gs.map toGr) = true := by
    rw [allL_map]
    have h8 : allL (ckGe K T64 S64 nn cb (K.RA.get b.y)) b.gs = true := h8
    refine allL_iff.2 fun g hg => ?_
    rw [← ckGe_eq]; exact allL_iff.1 h8 g hg
  have k3 : allL (fun t => Nat.blt t K.nc && sub (K.R.get t) (K.RA.get b.y)) (b.d.map Ent.x) = true := by
    rw [allL_map]
    have k3 : allL (fun t : Ent K => Nat.blt t.x K.nc && sub t.r (K.RA.get b.y)) b.d = true := k3
    refine allL_iff.2 fun t ht => ?_
    rw [← t.r_eq]; exact allL_iff.1 k3 t ht
  have k4 : allL (fun qr : ℕ × ℕ => tb (orL K.C.get (b.d.map Ent.x)) (Nat.add (Nat.mul qr.2 K.m) qr.1)) b.qs = true := by rw [hd]; exact k4
  have k5 : allL (fun qr : ℕ × ℕ => tb (orL (Nat.pow 2) b.sq) qr.1 && Nat.blt qr.2 K.m) b.qs = true := k5
  have k6 : sub (orL K.XS.get b.sq) (orL (fun e : ℕ × List ℕ × List ℕ × List ℕ => Nat.pow 2 e.1) (ung (b.gs.map toGr))) = true := by
    rw [orL_ung, orL_map]
    have e : (fun g : List ℕ × List (Ent K × List (Ent K) × List ℕ) => orL (fun e : ℕ × List ℕ × List ℕ => Nat.pow 2 e.1) (toGr g).2) =
        fun g => orL (fun e => Nat.pow 2 e.1.x) g.2 := funext fun g => orL_map _ toMem g.2
    show sub _ (orL (fun g : List ℕ × List (Ent K × List (Ent K) × List ℕ) => orL (fun e : ℕ × List ℕ × List ℕ => Nat.pow 2 e.1) (toGr g).2) b.gs) = true
    rw [e]; exact k6
  have k7 : allL (fun e : ℕ × List ℕ × List ℕ × List ℕ => (allL (fun t => Nat.blt t K.nc) e.2.1 && Nat.blt e.1 K.nc) &&
      (Nat.beq (Nat.land (K.C.get e.1) (slm K b.sq)) (Nat.land (K.C.get e.1) (Nat.land (slm K b.sq) (slm K e.2.2.2))) &&
        sub (orL (term K.m K.mb K.wm (K.A.get b.y) (K.C.get e.1)) e.2.2.2) (orL K.C.get e.2.1))) (ung (b.gs.map toGr)) = true := by
    have k7 : allL (fun g => allL (ckMe K (slm K b.sq) (K.A.get b.y)) g.2) b.gs = true := k7
    refine allL_iff.2 fun e he => ?_
    obtain ⟨g', hg', e1, e2⟩ := mem_ung he
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨a, ha, hae⟩ := List.mem_map.1 (show (e.1, e.2.1, e.2.2.2) ∈ g.2.map toMem from e2)
    have k := allL_iff.1 (allL_iff.1 k7 g hg) a ha
    have a1 : a.1.x = e.1 := congrArg (·.1) hae
    have a2 : a.2.1.map Ent.x = e.2.1 := congrArg (·.2.1) hae
    have a3 : a.2.2 = e.2.2.2 := congrArg (·.2.2) hae
    have k : ((allL (fun t : Ent K => Nat.blt t.x K.nc) a.2.1 && Nat.blt a.1.x K.nc) &&
      (Nat.beq (Nat.land a.1.c (slm K b.sq)) (Nat.land a.1.c (Nat.land (slm K b.sq) (slm K a.2.2))) &&
      sub (orL (term K.m K.mb K.wm (K.A.get b.y) a.1.c) a.2.2) (orL Ent.c a.2.1))) = true := k
    have a4 : orL K.C.get e.2.1 = orL Ent.c a.2.1 := by
      rw [← a2, orL_map]; exact congrArg (fun f => orL f a.2.1) (funext fun t => t.c_eq.symm)
    have a5 : allL (fun t => Nat.blt t K.nc) e.2.1 = allL (fun t : Ent K => Nat.blt t.x K.nc) a.2.1 := by rw [← a2, allL_map]
    rw [a4, a5, ← a1, ← a3, ← a.1.c_eq]; exact k
  unfold ckAg ckA0
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩
end
theorem all_mapE {K : Cfg} {f : AEn K → Bool} {g : AB → Bool} (h : ∀ b, f b = true → g (toAB (toAGr b)) = true) {l : List (AEn K)} (hl : allL f l = true) :
    ∀ b ∈ l.map (fun b => toAB (toAGr b)), g b = true := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact h a (allL_iff.1 hl a ha)
abbrev GrE (K : Cfg) := List ℕ × List (Ent K × List (Ent K) × List ℕ)
def flat {α : Type} (l : List (List α)) : List α :=
  List.rec (motive := fun _ => List α) [] (fun a _ ih => List.rec (motive := fun _ => List α) ih (fun x _ r => x :: r) a) l
theorem flat_cons {α : Type} (a : List α) (l : List (List α)) : flat (a :: l) = a ++ flat l := by
  have : ∀ a : List α, List.rec (motive := fun _ => List α) (flat l) (fun x _ r => x :: r) a = a ++ flat l := by
    intro a; induction a with
    | nil => rfl
    | cons c a ih => exact congrArg _ ih
  exact this a
noncomputable def ckGs (K : Cfg) (nn cb y : ℕ) (gs : List (GrE K)) : Bool := fc (K.RA.get y) fun Y => allL (ckGe K T64 S64 nn cb Y) gs
noncomputable def ckBs (K : Cfg) (b : AEn K) : Bool :=
  Nat.blt b.y K.na && Nat.beq (K.A.get b.y) (orL (fun qr => Nat.pow 2 (Nat.add (Nat.mul qr.2 K.m) qr.1)) b.qs) &&
  allL (fun qr => Nat.blt qr.1 K.m) b.qs &&
  fc (K.RA.get b.y) (fun Y => allL (fun t : Ent K => Nat.blt t.x K.nc && sub t.r Y) b.d) &&
  fc (orL Ent.c b.d) (fun D => allL (fun qr => tb D (Nat.add (Nat.mul qr.2 K.m) qr.1)) b.qs) &&
  fc (orL (Nat.pow 2) b.sq) (fun S => allL (fun qr => tb S qr.1 && Nat.blt qr.2 K.m) b.qs) &&
  sub (orL K.XS.get b.sq) (orL (fun g => orL (fun e => Nat.pow 2 e.1.x) g.2) b.gs) &&
  (fc (slm K b.sq) fun Q => fc (K.A.get b.y) fun A => allL (fun g => allL (ckMe K Q A) g.2) b.gs)
theorem ckAe_mk {K : Cfg} {nn cb : ℕ} {b : AEn K} (h : ckBs K b = true) (h' : ckGs K nn cb b.y b.gs = true) : ckAe K nn cb b = true := by
  unfold ckAe; rw [Bool.and_eq_true]; exact ⟨h, h'⟩
theorem gs_nil {K : Cfg} {nn cb y : ℕ} : ckGs K nn cb y (flat []) = true := rfl
theorem gs_cons {K : Cfg} {nn cb y : ℕ} {a : List (GrE K)} {l : List (List (GrE K))} (h : ckGs K nn cb y a = true)
    (h' : ckGs K nn cb y (flat l) = true) : ckGs K nn cb y (flat (a :: l)) = true := by
  rw [flat_cons]
  have h : allL (ckGe K T64 S64 nn cb (K.RA.get y)) a = true := h
  have h' : allL (ckGe K T64 S64 nn cb (K.RA.get y)) (flat l) = true := h'
  show allL (ckGe K T64 S64 nn cb (K.RA.get y)) (a ++ flat l) = true
  refine allL_iff.2 fun b hb => ?_
  rcases List.mem_append.1 hb with hb | hb
  · exact allL_iff.1 h b hb
  · exact allL_iff.1 h' b hb
/-- all atoms of the list pass the check of the soundness proof -/
def AllA (K : Cfg) (l : List (AEn K)) : Prop := ∀ b ∈ l.map (fun b => toAB (toAGr b)), ckA K b = true
theorem allA_nil {K : Cfg} : AllA K [] := by simp [AllA]
theorem allA_cons {K : Cfg} {a : AEn K} {l : List (AEn K)} (h : ckA K (toAB (toAGr a)) = true) (h' : AllA K l) : AllA K (a :: l) := by
  intro b hb
  rw [List.map_cons] at hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact h
  · exact h' b hb
/-- the same for the brackets -/
def AllR (K : Cfg) (l : List RB) : Prop := ∀ b ∈ l, ckR K b = true
theorem allR_nil {K : Cfg} : AllR K [] := by simp [AllR]
theorem allR_cons {K : Cfg} {a : RB} {l : List RB} (h : ckR K a = true) (h' : AllR K l) : AllR K (a :: l) := by
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact h
  · exact h' b hb

end Bernhart
