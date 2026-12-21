import FourColor.FastHub
set_option autoImplicit false
namespace FourColor.FastHub

/-- All digits are below 32. -/
def Dig (ds : List ℕ) : Prop := ∀ d ∈ ds, d < 32

theorem code_cons (d : ℕ) (ds : List ℕ) : code (d :: ds) = 2 ^ 5 * code ds + d := by
  simp [code]; omega

theorem testBit_code : ∀ (ds : List ℕ), Dig ds → ∀ j, (code ds).testBit j = (ds.getD (j / 5) 0).testBit (j % 5)
  | [], _, j => by simp [code]
  | d :: ds, h, j => by
    have hd : d < 2 ^ 5 := h d (by simp)
    have hds : Dig ds := fun x hx => h x (by simp [hx])
    rw [code_cons, Nat.testBit_two_pow_mul_add _ hd]
    by_cases hj : j < 5
    · simp [hj, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    · simp only [hj, ite_false]
      rw [testBit_code ds hds]
      have h1 : j / 5 = (j - 5) / 5 + 1 := by omega
      have h2 : j % 5 = (j - 5) % 5 := by omega
      rw [h1, h2]; simp

theorem code_lt : ∀ (ds : List ℕ), Dig ds → code ds < 2 ^ (5 * ds.length)
  | [], _ => by simp [code]
  | d :: ds, h => by
    have hd : d < 32 := h d (by simp)
    have := code_lt ds (fun x hx => h x (by simp [hx]))
    simp only [code, List.length_cons]
    rw [show 5 * (ds.length + 1) = 5 * ds.length + 5 by ring, pow_add]
    have : 32 * code ds + 32 ≤ 32 * 2 ^ (5 * ds.length) := by omega
    norm_num; omega

/-- Equal codes of equal-length digit lists have equal digits. -/
theorem code_inj : ∀ (xs ys : List ℕ), Dig xs → Dig ys → xs.length = ys.length →
    code xs = code ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hx, hy, hl, h => by
    have hx0 : x < 32 := hx x (by simp)
    have hy0 : y < 32 := hy y (by simp)
    simp only [code] at h
    have e1 : x = y := by omega
    have e2 : code xs = code ys := by omega
    rw [e1, code_inj xs ys (fun a ha => hx a (by simp [ha])) (fun a ha => hy a (by simp [ha]))
      (by simpa using hl) e2]
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl

theorem getD_zipWith (f : ℕ → ℕ → ℕ) (hf : f 0 0 = 0) : ∀ (xs ys : List ℕ), xs.length = ys.length →
    ∀ k, (List.zipWith f xs ys).getD k 0 = f (xs.getD k 0) (ys.getD k 0)
  | [], [], _, k => by simp [hf]
  | x :: xs, y :: ys, hl, k => by
    cases k with
    | zero => simp
    | succ k => simpa using getD_zipWith f hf xs ys (by simpa using hl) k
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem dig_zipWith (f : ℕ → ℕ → ℕ) (hf : ∀ a b, a < 32 → b < 32 → f a b < 32) :
    ∀ (xs ys : List ℕ), Dig xs → Dig ys → Dig (List.zipWith f xs ys)
  | [], _, _, _ => by simp [Dig]
  | _ :: _, [], _, _ => by simp [Dig]
  | x :: xs, y :: ys, hx, hy => by
    intro d hd
    simp only [List.zipWith_cons_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact hf _ _ (hx x (by simp)) (hy y (by simp))
    · exact dig_zipWith f hf xs ys (fun a ha => hx a (by simp [ha])) (fun a ha => hy a (by simp [ha])) d hd

theorem land_lt32 (a b : ℕ) (ha : a < 32) (_ : b < 32) : a &&& b < 32 :=
  lt_of_le_of_lt Nat.and_le_left ha
theorem lor_lt32 (a b : ℕ) (ha : a < 32) (hb : b < 32) : a ||| b < 32 :=
  Nat.or_lt_two_pow (n := 5) ha hb

theorem code_land (xs ys : List ℕ) (hx : Dig xs) (hy : Dig ys) (hl : xs.length = ys.length) :
    code xs &&& code ys = code (List.zipWith (· &&& ·) xs ys) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, testBit_code xs hx, testBit_code ys hy,
    testBit_code _ (dig_zipWith _ land_lt32 xs ys hx hy),
    getD_zipWith _ (by simp) xs ys hl, Nat.testBit_and]

theorem code_lor (xs ys : List ℕ) (hx : Dig xs) (hy : Dig ys) (hl : xs.length = ys.length) :
    code xs ||| code ys = code (List.zipWith (· ||| ·) xs ys) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or, testBit_code xs hx, testBit_code ys hy,
    testBit_code _ (dig_zipWith _ lor_lt32 xs ys hx hy),
    getD_zipWith _ (by simp) xs ys hl, Nat.testBit_or]

/-- The bits of `m` and its four right shifts, or-ed together. -/
def zOf (m : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor m (Nat.shiftRight m 1)) (Nat.shiftRight m 2))
    (Nat.shiftRight m 3)) (Nat.shiftRight m 4)

theorem testBit_zOf (m j : ℕ) : (zOf m).testBit j =
    (m.testBit j || m.testBit (j + 1) || m.testBit (j + 2) || m.testBit (j + 3) || m.testBit (j + 4)) := by
  simp only [zOf, Nat.shiftRight_eq]
  simp [Nat.add_comm]

theorem ne_zero_iff_bits : ∀ x < 32, (x ≠ 0 ↔ (x.testBit 0 || x.testBit 1 || x.testBit 2 || x.testBit 3 || x.testBit 4) = true) := by
  decide

/-- Digits are bits. -/
def Bin (ws : List ℕ) : Prop := ∀ w ∈ ws, w = 0 ∨ w = 1

/-- The nonzero test, digit by digit. -/
def nzD (x w : ℕ) : ℕ := if w = 1 ∧ x ≠ 0 then 1 else 0

theorem code_zOf_land (xs ws : List ℕ) (hx : Dig xs) (hw : Bin ws) (hl : xs.length = ws.length) :
    zOf (code xs) &&& code ws = code (List.zipWith nzD xs ws) := by
  have hwd : Dig ws := fun w h => by rcases hw w h with rfl | rfl <;> norm_num
  have hnd : Dig (List.zipWith nzD xs ws) :=
    dig_zipWith nzD (fun a b _ _ => by unfold nzD; split <;> norm_num) xs ws hx hwd
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, testBit_zOf, testBit_code _ hnd, getD_zipWith nzD (by simp [nzD]) xs ws hl,
    testBit_code ws hwd]
  have hwk : ws.getD (j / 5) 0 = 0 ∨ ws.getD (j / 5) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : ws[j / 5]? with
    | none => simp
    | some w => exact hw w (List.mem_of_getElem? h)
  have hxk : xs.getD (j / 5) 0 < 32 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : xs[j / 5]? with
    | none => simp
    | some x => exact hx x (List.mem_of_getElem? h)
  by_cases hj : j % 5 = 0
  · have e : ∀ i < 5, (code xs).testBit (j + i) = (xs.getD (j / 5) 0).testBit i := by
      intro i hi
      rw [testBit_code xs hx]
      congr 2 <;> omega
    rw [show (code xs).testBit j = (xs.getD (j / 5) 0).testBit 0 from by simpa using e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num), hj]
    generalize xs.getD (j / 5) 0 = x at hxk ⊢
    rcases hwk with h | h <;> rw [h] <;> unfold nzD
    · simp
    · by_cases hx0 : x = 0
      · subst hx0; simp
      · have := (ne_zero_iff_bits x hxk).1 hx0
        rw [Nat.testBit_one_zero, this, if_pos ⟨rfl, hx0⟩]; rfl
  · have : ∀ w, w = 0 ∨ w = 1 → w.testBit (j % 5) = false := by
      intro w hw; rcases hw with rfl | rfl
      · simp
      · have : j % 5 ≠ 0 := hj
        rcases (show j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 by omega) with h | h | h | h <;>
          rw [h] <;> decide
    rw [this _ hwk, this _ (by unfold nzD; split <;> simp)]
    simp

/-- Comparison of one digit; `w = 1` marks a range digit. -/
def digRel (x y w : ℕ) : PartRel :=
  if w = 1 ∧ x &&& y = 0 then .disjoint else if x &&& y = x then .subset else .straddle

/-- Comparison of digit lists, digit by digit. -/
def relD : List ℕ → List ℕ → List ℕ → PartRel
  | x :: xs, y :: ys, w :: ws => (digRel x y w).meet (relD xs ys ws)
  | _, _, _ => .subset

theorem relD_eq : ∀ (xs ys ws : List ℕ), xs.length = ys.length → ys.length = ws.length → Bin ws →
    relD xs ys ws =
      if List.zipWith nzD (List.zipWith (· &&& ·) xs ys) ws = ws then
        (if List.zipWith (· &&& ·) xs ys = xs then .subset else .straddle) else .disjoint
  | [], [], [], _, _, _ => by simp [relD]
  | x :: xs, y :: ys, w :: ws, h1, h2, hb => by
    have ih := relD_eq xs ys ws (by simpa using h1) (by simpa using h2)
      (fun a ha => hb a (by simp [ha]))
    have hw : w = 0 ∨ w = 1 := hb w (by simp)
    simp only [relD, List.zipWith_cons_cons, List.cons.injEq, ih, digRel]
    rcases hw with rfl | rfl
    · simp only [nzD]
      by_cases hxy : x &&& y = x <;> simp [hxy] <;> split_ifs <;> simp_all [PartRel.meet, PartRel.notSubset]
    · simp only [nzD]
      by_cases h0 : x &&& y = 0
      · simp [h0, PartRel.meet]
      · by_cases hxy : x &&& y = x <;> simp [h0, hxy] <;> split_ifs <;> simp_all [PartRel.meet, PartRel.notSubset]
  | [], _ :: _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | [], [], _ :: _, _, h2, _ => by simp at h2
  | _ :: _, _ :: _, [], _, h2, _ => by simp at h2

theorem dig_nzD (xs ws : List ℕ) : Dig (List.zipWith nzD xs ws) := by
  induction xs generalizing ws with
  | nil => simp [Dig]
  | cons x xs ih =>
    cases ws with
    | nil => simp [Dig]
    | cons w ws =>
      intro d hd
      simp only [List.zipWith_cons_cons, List.mem_cons] at hd
      rcases hd with rfl | hd
      · unfold nzD; split <;> norm_num
      · exact ih ws d hd

theorem cmpB_code (xs ys ws : List ℕ) (hx : Dig xs) (hy : Dig ys) (hb : Bin ws)
    (h1 : xs.length = ys.length) (h2 : ys.length = ws.length) :
    cmpB (code ws) (code xs) (code ys) = relD xs ys ws := by
  have hwd : Dig ws := fun w h => by rcases hb w h with rfl | rfl <;> norm_num
  have hm := dig_zipWith _ land_lt32 xs ys hx hy
  have hml : (List.zipWith (· &&& ·) xs ys).length = ws.length := by simp [h1, h2]
  rw [relD_eq xs ys ws h1 h2 hb]
  have e1 : Nat.land (code xs) (code ys) = code (List.zipWith (· &&& ·) xs ys) := code_land xs ys hx hy h1
  have hz : Nat.land (zOf (code (List.zipWith (· &&& ·) xs ys))) (code ws) =
      code (List.zipWith nzD (List.zipWith (· &&& ·) xs ys) ws) :=
    code_zOf_land _ ws hm hb hml
  have beqd : ∀ a b : ℕ, Nat.beq a b = decide (a = b) := by
    intro a b; by_cases h : a = b
    · simp [h, Nat.beq_refl]
    · simp only [h, decide_false]; cases hb : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
  show (cond (Nat.beq (Nat.land (zOf (Nat.land (code xs) (code ys))) (code ws)) (code ws))
    (cond (Nat.beq (Nat.land (code xs) (code ys)) (code xs)) PartRel.subset PartRel.straddle)
    PartRel.disjoint) = _
  rw [e1, hz, beqd, beqd, Bool.cond_decide, Bool.cond_decide]
  have i1 : code (List.zipWith nzD (List.zipWith (· &&& ·) xs ys) ws) = code ws ↔
      List.zipWith nzD (List.zipWith (· &&& ·) xs ys) ws = ws :=
    ⟨code_inj _ _ (dig_nzD _ _) hwd (by simp [h1, h2]), fun h => by rw [h]⟩
  have i2 : code (List.zipWith (· &&& ·) xs ys) = code xs ↔ List.zipWith (· &&& ·) xs ys = xs :=
    ⟨code_inj _ _ hm hx (by simp [h1]), fun h => by rw [h]⟩
  simp only [i1, i2]

theorem meet_assoc (a b c : PartRel) : (a.meet b).meet c = a.meet (b.meet c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem relD_append : ∀ (a c e b d f : List ℕ), a.length = c.length → c.length = e.length →
    relD (a ++ b) (c ++ d) (e ++ f) = (relD a c e).meet (relD b d f)
  | [], [], [], b, d, f, _, _ => by simp [relD, PartRel.meet]
  | x :: a, y :: c, w :: e, b, d, f, h1, h2 => by
    simp only [List.cons_append, relD]
    rw [relD_append a c e b d f (by simpa using h1) (by simpa using h2), meet_assoc]
  | [], _ :: _, _, _, _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, _, _, h1, _ => by simp at h1
  | [], [], _ :: _, _, _, _, _, h2 => by simp at h2
  | _ :: _, _ :: _, [], _, _, _, _, h2 => by simp at h2

theorem digRel_msk (a b : PRange) : digRel a.msk b.msk 1 = a.cmp b := by
  cases a <;> cases b <;> decide

theorem msk_lt (a : PRange) : a.msk < 32 := by cases a <;> decide

/-- The comparison weights of `n` subparts. -/
def wts (n : ℕ) : List ℕ := (List.replicate n [1, 1, 1, 1, 1, 0]).flatten

theorem wts_succ (n : ℕ) : wts (n + 1) = [1, 1, 1, 1, 1, 0] ++ wts n := by
  simp [wts, List.replicate_succ]

theorem length_digS (kc : ℕ) (p : Part) (hp : p ≠ .nil) : (digS kc p).length = 6 := by
  cases p <;> simp_all [digS]

theorem length_digP (kc kp : ℕ) : ∀ (n : ℕ) (p : Part), (digP kc kp n p).length = 6 * n
  | 0, _ => by simp [digP]
  | n + 1, .nil => by simp [digP, length_digP kc kp n]; ring
  | n + 1, .cons _ _ q => by simp [digP, digS, length_digP kc kp n q]; ring
  | n + 1, .cons6 _ _ q => by simp [digP, digS, length_digP kc kp n q]; ring
  | n + 1, .cons7 _ _ _ q => by simp [digP, digS, length_digP kc kp n q]; ring
  | n + 1, .cons8 _ _ _ _ q => by simp [digP, digS, length_digP kc kp n q]; ring

theorem length_wts (n : ℕ) : (wts n).length = 6 * n := by
  induction n with
  | zero => simp [wts]
  | succ n ih => rw [wts_succ]; simp [ih]; ring

@[simp] theorem digRel_k23 : digRel 2 3 0 = .subset := by decide
@[simp] theorem digRel_k21 : digRel 2 1 0 = .straddle := by decide
@[simp] theorem digRel_k13 : digRel 1 3 0 = .subset := by decide
@[simp] theorem digRel_k11 : digRel 1 1 0 = .subset := by decide

theorem relD_pad : ∀ (n : ℕ) (p : Part), p.size = n → relD (digP 2 2 n p) (digP 3 3 n .nil) (wts n) = .subset
  | 0, _, _ => by simp [digP, relD, wts]
  | n + 1, .nil, h => by simp [Part.size] at h
  | n + 1, p@(.cons s hh q), h => by
    have hq : q.size = n := by simpa [Part.size] using h
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp), relD_pad n q hq]
    simp only [digS, relD, digRel_msk]
    cases s <;> cases hh <;> decide
  | n + 1, p@(.cons6 hh f q), h => by
    have hq : q.size = n := by simpa [Part.size] using h
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp), relD_pad n q hq]
    simp only [digS, relD, digRel_msk]
    cases hh <;> cases f <;> decide
  | n + 1, p@(.cons7 hh f g q), h => by
    have hq : q.size = n := by simpa [Part.size] using h
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp), relD_pad n q hq]
    simp only [digS, relD, digRel_msk]
    have e : ∀ a : PRange, a.cmp .pr59 = .subset := by intro a; cases a <;> rfl
    simp only [e]; rfl
  | n + 1, p@(.cons8 hh f g k q), h => by
    have hq : q.size = n := by simpa [Part.size] using h
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp), relD_pad n q hq]
    simp only [digS, relD, digRel_msk]
    have e : ∀ a : PRange, a.cmp .pr59 = .subset := by intro a; cases a <;> rfl
    simp only [e]; rfl

/-- Is the outcome `disjoint`? -/
def isD : PartRel → Bool
  | .disjoint => true
  | _ => false
/-- Is the outcome `subset`? -/
def isS : PartRel → Bool
  | .subset => true
  | _ => false

theorem rel_ext {a b : PartRel} (hd : isD a = isD b) (hs : isS a = isS b) : a = b := by
  cases a <;> cases b <;> simp_all [isD, isS]

@[simp] theorem isD_meet (a b : PartRel) : isD (a.meet b) = (isD a || isD b) := by
  cases a <;> cases b <;> rfl
@[simp] theorem isS_meet (a b : PartRel) : isS (a.meet b) = (isS a && isS b) := by
  cases a <;> cases b <;> rfl
@[simp] theorem isD_notSubset (a : PartRel) : isD a.notSubset = isD a := by cases a <;> rfl
@[simp] theorem isS_notSubset (a : PartRel) : isS a.notSubset = false := by cases a <;> rfl
@[simp] theorem isD_pr59 (a : PRange) : isD (PRange.pr59.cmp a) = false := by cases a <;> rfl
@[simp] theorem isD_sub : isD .subset = false := rfl
@[simp] theorem isS_sub : isS .subset = true := rfl
@[simp] theorem isD_str : isD .straddle = false := rfl
@[simp] theorem isS_str : isS .straddle = false := rfl
@[simp] theorem isD_dis : isD .disjoint = true := rfl
@[simp] theorem isS_dis : isS .disjoint = false := rfl

@[simp] theorem isD_cmp59 (a : PRange) : isD (a.cmp .pr59) = false := by cases a <;> rfl
@[simp] theorem isS_cmp59 (a : PRange) : isS (a.cmp .pr59) = true := by cases a <;> rfl
@[simp] theorem cmp_self (a : PRange) : a.cmp a = .subset := by cases a <;> rfl

theorem relD_cmp : ∀ (n : ℕ) (p r : Part), p.size = n → r.size ≤ n →
    relD (digP 2 2 n p) (digP 3 3 n r) (wts n) = p.cmp r
  | 0, .nil, .nil, _, _ => by simp [digP, relD, wts, Part.cmp]
  | 0, .nil, .cons .., _, h => by simp [Part.size] at h
  | 0, .nil, .cons6 .., _, h => by simp [Part.size] at h
  | 0, .nil, .cons7 .., _, h => by simp [Part.size] at h
  | 0, .nil, .cons8 .., _, h => by simp [Part.size] at h
  | 0, .cons .., _, h, _ => by simp [Part.size] at h
  | 0, .cons6 .., _, h, _ => by simp [Part.size] at h
  | 0, .cons7 .., _, h, _ => by simp [Part.size] at h
  | 0, .cons8 .., _, h, _ => by simp [Part.size] at h
  | n + 1, .nil, _, h, _ => by simp [Part.size] at h
  | n + 1, p, .nil, h, _ => by
    rw [relD_pad (n + 1) p h]; cases p <;> rfl
  | n + 1, .cons a1 a2 p, .cons b1 b2 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons a1 a2 p, .cons6 b1 b2 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons a1 a2 p, .cons7 b1 b2 b3 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons a1 a2 p, .cons8 b1 b2 b3 b4 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons6 a1 a2 p, .cons b1 b2 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons6 a1 a2 p, .cons6 b1 b2 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons6 a1 a2 p, .cons7 b1 b2 b3 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons6 a1 a2 p, .cons8 b1 b2 b3 b4 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons7 a1 a2 a3 p, .cons b1 b2 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons7 a1 a2 a3 p, .cons6 b1 b2 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons7 a1 a2 a3 p, .cons7 b1 b2 b3 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons7 a1 a2 a3 p, .cons8 b1 b2 b3 b4 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons8 a1 a2 a3 a4 p, .cons b1 b2 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons8 a1 a2 a3 a4 p, .cons6 b1 b2 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons8 a1 a2 a3 a4 p, .cons7 b1 b2 b3 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]
  | n + 1, .cons8 a1 a2 a3 a4 p, .cons8 b1 b2 b3 b4 q, h1, h2 => by
    rw [digP, digP, wts_succ, relD_append _ _ _ _ _ _ (by simp [digS]) (by simp [digS]),
      relD_cmp n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega)]
    apply rel_ext <;> simp (config := {decide := true}) [digS, relD, digRel_msk, Part.cmp, Bool.or_assoc, Bool.and_assoc] <;>
      try simp [Bool.or_comm, Bool.or_left_comm, Bool.and_comm, Bool.and_left_comm]

theorem dig_digS (kc : ℕ) (hk : kc < 32) (p : Part) : Dig (digS kc p) := by
  cases p <;> simp [Dig, digS, msk_lt, hk] <;> decide

theorem dig_digP (kc kp : ℕ) (hc : kc < 32) (hp : kp < 32) : ∀ (n : ℕ) (p : Part), Dig (digP kc kp n p)
  | 0, _ => by simp [Dig, digP]
  | n + 1, .nil => by
    intro d hd; simp only [digP, List.mem_append] at hd
    rcases hd with hd | hd
    · simp [msk_lt] at hd; rcases hd with rfl | rfl <;> first | exact msk_lt _ | exact hp
    · exact dig_digP kc kp hc hp n .nil d hd
  | n + 1, p@(.cons _ _ q) | n + 1, p@(.cons6 _ _ q) | n + 1, p@(.cons7 _ _ _ q)
  | n + 1, p@(.cons8 _ _ _ _ q) => by
    intro d hd; simp only [digP, List.mem_append] at hd
    rcases hd with hd | hd
    · exact dig_digS kc hc _ d hd
    · exact dig_digP kc kp hc hp n q d hd

theorem bin_wts (n : ℕ) : Bin (wts n) := by
  intro w hw; simp [wts] at hw; omega

theorem cmpB_part (n : ℕ) (p r : Part) (hp : p.size = n) (hr : r.size ≤ n) :
    cmpB (lowW n) (codeQ n p) (codeC n r) = p.cmp r := by
  rw [← relD_cmp n p r hp hr]
  exact (cmpB_code _ _ _ (dig_digP 2 2 (by norm_num) (by norm_num) n p)
    (dig_digP 3 3 (by norm_num) (by norm_num) n r) (bin_wts n)
    (by rw [length_digP, length_digP]) (by rw [length_digP, length_wts]) :)

/-- One digit of the packed meet. -/
def mdig (x y r k : ℕ) : ℕ := ((x &&& y) &&& r) ||| ((x ||| y) &&& k)

/-- The packed meet, digit by digit. -/
def meetL : List ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys, r :: rs, k :: ks => mdig x y r k :: meetL xs ys rs ks
  | _, _, _, _ => []

theorem getD_meetL : ∀ (xs ys rs ks : List ℕ), xs.length = ys.length → ys.length = rs.length →
    rs.length = ks.length → ∀ j, (meetL xs ys rs ks).getD j 0 =
      mdig (xs.getD j 0) (ys.getD j 0) (rs.getD j 0) (ks.getD j 0)
  | [], [], [], [], _, _, _, j => by simp [meetL, mdig]
  | x :: xs, y :: ys, r :: rs, k :: ks, h1, h2, h3, j => by
    cases j with
    | zero => simp [meetL]
    | succ j =>
      have := getD_meetL xs ys rs ks (by simpa using h1) (by simpa using h2) (by simpa using h3) j
      simpa [meetL] using this
  | [], _ :: _, _, _, h, _, _, _ | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | [], [], _ :: _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, h, _, _ => by simp at h
  | [], [], [], _ :: _, _, _, h, _ | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => by simp at h

theorem mdig_lt (x y r k : ℕ) (hx : x < 32) (hy : y < 32) : mdig x y r k < 32 := by
  unfold mdig
  exact lor_lt32 _ _ (lt_of_le_of_lt Nat.and_le_left (land_lt32 _ _ hx hy))
    (lt_of_le_of_lt Nat.and_le_left (lor_lt32 _ _ hx hy))

theorem dig_meetL : ∀ (xs ys rs ks : List ℕ), Dig xs → Dig ys → Dig (meetL xs ys rs ks)
  | x :: xs, y :: ys, r :: rs, k :: ks, hx, hy => by
    intro d hd
    simp only [meetL, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact mdig_lt _ _ _ _ (hx x (by simp)) (hy y (by simp))
    · exact dig_meetL xs ys rs ks (fun a ha => hx a (by simp [ha])) (fun a ha => hy a (by simp [ha])) d hd
  | [], _, _, _, _, _ | _ :: _, [], _, _, _, _ | _ :: _, _ :: _, [], _, _, _
  | _ :: _, _ :: _, _ :: _, [], _, _ => by simp [meetL, Dig]

theorem meetB_code (xs ys rs ks : List ℕ) (hx : Dig xs) (hy : Dig ys) (hr : Dig rs) (hk : Dig ks)
    (h1 : xs.length = ys.length) (h2 : ys.length = rs.length) (h3 : rs.length = ks.length) :
    meetB (code ks) (code rs) (code xs) (code ys) = code (meetL xs ys rs ks) := by
  apply Nat.eq_of_testBit_eq; intro j
  show (Nat.lor (Nat.land (Nat.land (code xs) (code ys)) (code rs))
    (Nat.land (Nat.lor (code xs) (code ys)) (code ks))).testBit j = _
  rw [testBit_code _ (dig_meetL xs ys rs ks hx hy), getD_meetL xs ys rs ks h1 h2 h3]
  change ((code xs &&& code ys &&& code rs) ||| ((code xs ||| code ys) &&& code ks)).testBit j = _
  simp only [Nat.testBit_or, Nat.testBit_and, testBit_code _ hx, testBit_code _ hy,
    testBit_code _ hr, testBit_code _ hk, mdig]

/-- The rest-bits weights of `n` subparts. -/
def rws (n : ℕ) : List ℕ := (List.replicate n [31, 31, 31, 31, 31, 30]).flatten
/-- The kind-bit weights of `n` subparts. -/
def kws (n : ℕ) : List ℕ := (List.replicate n [0, 0, 0, 0, 0, 1]).flatten
theorem rws_succ (n : ℕ) : rws (n + 1) = [31, 31, 31, 31, 31, 30] ++ rws n := by
  simp [rws, List.replicate_succ]
theorem kws_succ (n : ℕ) : kws (n + 1) = [0, 0, 0, 0, 0, 1] ++ kws n := by
  simp [kws, List.replicate_succ]

theorem meetL_append : ∀ (a c e g b d f h : List ℕ), a.length = c.length → c.length = e.length →
    e.length = g.length → meetL (a ++ b) (c ++ d) (e ++ f) (g ++ h) = meetL a c e g ++ meetL b d f h
  | [], [], [], [], _, _, _, _, _, _, _ => by simp [meetL]
  | x :: a, y :: c, r :: e, k :: g, b, d, f, h, h1, h2, h3 => by
    simp only [List.cons_append, meetL]
    rw [meetL_append a c e g b d f h (by simpa using h1) (by simpa using h2) (by simpa using h3)]
  | [], _ :: _, _, _, _, _, _, _, h1, _, _ | _ :: _, [], _, _, _, _, _, _, h1, _, _ => by simp at h1
  | [], [], _ :: _, _, _, _, _, _, _, h2, _ | _ :: _, _ :: _, [], _, _, _, _, _, _, h2, _ => by simp at h2
  | [], [], [], _ :: _, _, _, _, _, _, _, h3 | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, h3 => by
    simp at h3

theorem mdig_msk (a b : PRange) (h : isD (a.cmp b) = false) : mdig a.msk b.msk 31 0 = (a.meet b).msk := by
  revert h; cases a <;> cases b <;> decide
@[simp] theorem mdig_k22 : mdig 2 2 30 1 = 2 := by decide
@[simp] theorem mdig_k21 : mdig 2 1 30 1 = 1 := by decide
@[simp] theorem mdig_k12 : mdig 1 2 30 1 = 1 := by decide
@[simp] theorem mdig_k11 : mdig 1 1 30 1 = 1 := by decide
@[simp] theorem meet_pr59 (a : PRange) : a.meet .pr59 = a := by cases a <;> rfl
@[simp] theorem pr59_meet (a : PRange) : PRange.pr59.meet a = a := by cases a <;> rfl
@[simp] theorem meet_self' (a : PRange) : a.meet a = a := by cases a <;> rfl
theorem meet66 (a : PRange) (h : isD (a.cmp .pr66) = false) : a.meet .pr66 = .pr66 := by
  revert h; cases a <;> decide
theorem meet77 (a : PRange) (h : isD (a.cmp .pr77) = false) : a.meet .pr77 = .pr77 := by
  revert h; cases a <;> decide
theorem meet88 (a : PRange) (h : isD (a.cmp .pr88) = false) : a.meet .pr88 = .pr88 := by
  revert h; cases a <;> decide
theorem meet66' (a : PRange) (h : isD (PRange.pr66.cmp a) = false) : PRange.pr66.meet a = .pr66 := by
  revert h; cases a <;> decide
theorem meet77' (a : PRange) (h : isD (PRange.pr77.cmp a) = false) : PRange.pr77.meet a = .pr77 := by
  revert h; cases a <;> decide
theorem meet88' (a : PRange) (h : isD (PRange.pr88.cmp a) = false) : PRange.pr88.meet a = .pr88 := by
  revert h; cases a <;> decide

theorem digP_meet_pad : ∀ (n : ℕ) (p : Part), p.size = n →
    meetL (digP 2 2 n p) (digP 2 2 n .nil) (rws n) (kws n) = digP 2 2 n p
  | 0, _, _ => by simp [digP, meetL]
  | n + 1, .nil, h => by simp [Part.size] at h
  | n + 1, p@(.cons _ _ q), h | n + 1, p@(.cons6 _ _ q), h | n + 1, p@(.cons7 _ _ _ q), h
  | n + 1, p@(.cons8 _ _ _ _ q), h => by
    rw [digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
      digP_meet_pad n q (by simpa [Part.size] using h)]
    congr 1
    simp [digS, meetL, mdig_msk]

theorem digP_meet : ∀ (n : ℕ) (p r : Part), p.size = n → r.size ≤ n → isD (p.cmp r) = false →
    digP 2 2 n (p.meet r) = meetL (digP 2 2 n p) (digP 2 2 n r) (rws n) (kws n)
  | 0, .nil, .nil, _, _, _ => by simp [digP, meetL]
  | 0, .nil, .cons .., _, h, _ | 0, .nil, .cons6 .., _, h, _ | 0, .nil, .cons7 .., _, h, _
  | 0, .nil, .cons8 .., _, h, _ => by simp [Part.size] at h
  | 0, .cons .., _, h, _, _ | 0, .cons6 .., _, h, _, _ | 0, .cons7 .., _, h, _, _
  | 0, .cons8 .., _, h, _, _ => by simp [Part.size] at h
  | n + 1, .nil, _, h, _, _ => by simp [Part.size] at h
  | n + 1, p, .nil, h, _, _ => by
    rw [digP_meet_pad (n + 1) p h]; cases p <;> rfl
  | n + 1, .cons a1 a2 p, .cons b1 b2 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons a1 a2 p, .cons6 b1 b2 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons a1 a2 p, .cons7 b1 b2 b3 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons a1 a2 p, .cons8 b1 b2 b3 b4 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons6 a1 a2 p, .cons b1 b2 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons6 a1 a2 p, .cons6 b1 b2 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons6 a1 a2 p, .cons7 b1 b2 b3 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons6 a1 a2 p, .cons8 b1 b2 b3 b4 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons7 a1 a2 a3 p, .cons b1 b2 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons7 a1 a2 a3 p, .cons6 b1 b2 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons7 a1 a2 a3 p, .cons7 b1 b2 b3 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons7 a1 a2 a3 p, .cons8 b1 b2 b3 b4 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons8 a1 a2 a3 a4 p, .cons b1 b2 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons8 a1 a2 a3 a4 p, .cons6 b1 b2 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons8 a1 a2 a3 a4 p, .cons7 b1 b2 b3 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])
  | n + 1, .cons8 a1 a2 a3 a4 p, .cons8 b1 b2 b3 b4 q, h1, h2, hd => by
    simp only [Part.cmp, isD_meet, isD_notSubset, Bool.or_eq_false_iff] at hd
    first
    | (simp (config := {decide := true}) at hd; done)
    | (simp only [Part.meet]
       rw [digP, digP, digP, rws_succ, kws_succ, meetL_append _ _ _ _ _ _ _ _ (by simp [digS]) (by simp [digS]) (by simp [digS]),
         digP_meet n p q (by simpa [Part.size] using h1) (by simp [Part.size] at h2; omega) (by simp_all)]
       congr 1
       simp_all [digS, meetL, mdig_msk, meet66, meet77, meet88, meet66', meet77', meet88'])

/-- The digits of a part, unpadded. -/
def digQ : Part → List ℕ
  | .nil => []
  | p@(.cons _ _ q) | p@(.cons6 _ _ q) | p@(.cons7 _ _ _ q) | p@(.cons8 _ _ _ _ q) => digS 2 p ++ digQ q

theorem digP_eq_digQ : ∀ (p : Part), digP 2 2 p.size p = digQ p
  | .nil => by simp [digP, digQ, Part.size]
  | .cons _ _ q | .cons6 _ _ q | .cons7 _ _ _ q | .cons8 _ _ _ _ q => by
    simp only [Part.size, digP, digQ, digP_eq_digQ q]

theorem length_digQ : ∀ (p : Part), (digQ p).length = 6 * p.size
  | .nil => by simp [digQ, Part.size]
  | .cons _ _ q | .cons6 _ _ q | .cons7 _ _ _ q | .cons8 _ _ _ _ q => by
    simp [digQ, digS, Part.size, length_digQ q]; ring

theorem digQ_cat : ∀ (p q : Part), digQ (p.cat q) = digQ p ++ digQ q
  | .nil, q => by simp [digQ, Part.cat]
  | .cons _ _ p, q | .cons6 _ _ p, q | .cons7 _ _ _ p, q | .cons8 _ _ _ _ p, q => by
    simp [digQ, Part.cat, digS, digQ_cat p q]

theorem digQ_drop : ∀ (i : ℕ) (p : Part), digQ (p.drop i) = (digQ p).drop (6 * i)
  | 0, p => by simp [Part.drop]
  | i + 1, .nil => by simp [digQ, Part.drop]
  | i + 1, .cons _ _ p | i + 1, .cons6 _ _ p | i + 1, .cons7 _ _ _ p | i + 1, .cons8 _ _ _ _ p => by
    rw [Part.drop, digQ_drop i p, digQ, show 6 * (i + 1) = 6 + 6 * i by ring, ← List.drop_drop]
    simp [digS]

theorem digQ_take : ∀ (i : ℕ) (p : Part), digQ (p.take i) = (digQ p).take (6 * i)
  | 0, p => by simp [Part.take, digQ]
  | i + 1, .nil => by simp [digQ, Part.take]
  | i + 1, .cons _ _ p | i + 1, .cons6 _ _ p | i + 1, .cons7 _ _ _ p | i + 1, .cons8 _ _ _ _ p => by
    rw [Part.take, digQ, digQ, digQ_take i p, show 6 * (i + 1) = 6 + 6 * i by ring]
    simp [digS, List.take_add]

theorem code_drop : ∀ (ds : List ℕ), Dig ds → ∀ k, code ds >>> (5 * k) = code (ds.drop k) := by
  intro ds hd k
  apply Nat.eq_of_testBit_eq; intro j
  have hd' : Dig (ds.drop k) := fun x hx => hd x (List.mem_of_mem_drop hx)
  rw [Nat.testBit_shiftRight, testBit_code ds hd, testBit_code _ hd']
  rw [show (5 * k + j) / 5 = k + j / 5 by omega, show (5 * k + j) % 5 = j % 5 by omega]
  simp [List.getD_eq_getElem?_getD, Nat.add_comm]

theorem code_take : ∀ (ds : List ℕ), Dig ds → ∀ k, code ds % 2 ^ (5 * k) = code (ds.take k) := by
  intro ds hd k
  apply Nat.eq_of_testBit_eq; intro j
  have hd' : Dig (ds.take k) := fun x hx => hd x (List.mem_of_mem_take hx)
  rw [Nat.testBit_mod_two_pow, testBit_code ds hd, testBit_code _ hd']
  by_cases hj : j < 5 * k
  · simp only [hj, decide_true, Bool.true_and]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [show j / 5 < k by omega]
  · simp only [hj, decide_false, Bool.false_and]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [show ¬ j / 5 < k by omega]

theorem code_append (a b : List ℕ) (ha : Dig a) (hb : Dig b) :
    code (a ++ b) = code a ||| (code b <<< (5 * a.length)) := by
  have hab : Dig (a ++ b) := fun x hx => by
    rcases List.mem_append.1 hx with h | h
    · exact ha x h
    · exact hb x h
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_code _ hab, testBit_code _ ha, testBit_code _ hb]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append]
  by_cases hj : j / 5 < a.length
  · have : ¬ 5 * a.length ≤ j := by omega
    simp [hj, this]
  · have h2 : 5 * a.length ≤ j := by omega
    have h3 : (a[j / 5]?) = none := by simp; omega
    simp only [hj, ↓reduceDIte, h3, Option.getD_none, Nat.zero_testBit, Bool.false_or, h2,
      decide_true, Bool.true_and]
    have e1 : (j - 5 * a.length) / 5 = j / 5 - a.length := by omega
    have e2 : (j - 5 * a.length) % 5 = j % 5 := by omega
    rw [e1, e2, if_neg (by simp)]

theorem dig_digQ (p : Part) : Dig (digQ p) := by
  rw [← digP_eq_digQ]; exact dig_digP 2 2 (by norm_num) (by norm_num) _ p

theorem dig_drop {l : List ℕ} (h : Dig l) (k : ℕ) : Dig (l.drop k) :=
  fun x hx => h x (List.mem_of_mem_drop hx)

theorem dig_take {l : List ℕ} (h : Dig l) (k : ℕ) : Dig (l.take k) :=
  fun x hx => h x (List.mem_of_mem_take hx)

/-- Rotation of a packed part. -/
theorem codeQ_rot (n i : ℕ) (p : Part) (hp : p.size = n) (hi : i ≤ n) :
    codeQ n (p.rot i) = rotB n i (codeQ n p) := by
  subst hp
  have hD := dig_digQ p
  unfold codeQ rotB
  rw [show p.size = (p.rot i).size by simp, digP_eq_digQ, Part.size_rot, digP_eq_digQ,
    Part.rot, digQ_cat, digQ_drop, digQ_take,
    code_append _ _ (dig_drop hD _) (dig_take hD _)]
  rw [List.length_drop, length_digQ, show 30 * i = 5 * (6 * i) by ring]
  show _ = (code (digQ p) >>> (5 * (6 * i))) ||| ((code (digQ p) % (1 <<< (5 * (6 * i)))) <<< (30 * (p.size - i)))
  rw [code_drop _ hD, Nat.one_shiftLeft, code_take _ hD,
    show 5 * (6 * p.size - 6 * i) = 30 * (p.size - i) by omega]

theorem dig_rws (n : ℕ) : Dig (rws n) := by
  intro d hd; simp [rws] at hd; omega
theorem dig_kws (n : ℕ) : Dig (kws n) := by
  intro d hd; simp [kws] at hd; omega
theorem length_rws (n : ℕ) : (rws n).length = 6 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rws_succ, List.length_append, ih]; simp; ring
theorem length_kws (n : ℕ) : (kws n).length = 6 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [kws_succ, List.length_append, ih]; simp; ring

/-- Meet of a packed part with a packed rule (when they are not disjoint). -/
theorem codeQ_meet (n : ℕ) (p r : Part) (hp : p.size = n) (hr : r.size ≤ n)
    (hd : isD (p.cmp r) = false) :
    codeQ n (p.meet r) = meetB (kindW n) (restW n) (codeQ n p) (codeM n r) := by
  unfold codeQ codeM kindW restW
  rw [digP_meet n p r hp hr hd]
  rw [show (List.replicate n [0, 0, 0, 0, 0, 1]).flatten = kws n from rfl,
    show (List.replicate n [31, 31, 31, 31, 31, 30]).flatten = rws n from rfl]
  rw [meetB_code _ _ _ _ (dig_digP 2 2 (by norm_num) (by norm_num) n p)
    (dig_digP 2 2 (by norm_num) (by norm_num) n r) (dig_rws n) (dig_kws n)]
  all_goals simp [length_digP, length_rws, length_kws]

end FourColor.FastHub
