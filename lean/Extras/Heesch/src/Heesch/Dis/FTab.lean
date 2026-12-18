import Heesch.Dis.Patch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Fast patches: tries and certificate-driven building (stage 5 of the no-6s replay)

The list patches of `Patch.lean` search for their next deduction by rescanning every dart, which is
far too slow for the kernel on the large patches of the case tree.  Here a patch keeps its links,
arity facts and forwarding pointers in binary tries keyed by dart names, and the builder does not
search: a certificate names each deduction (a relator scan at a dart, a congruence, an arity copy,
a fresh dart) and the checker only performs it.  Every primitive keeps soundness whatever the
certificate says, so a wrong certificate can only make the check fail.
-/

namespace FourColor.WinnMayer.Heesch.Dis

open FourColor FourColor.Hypermap

/-! ## Tries keyed by naturals -/

inductive NT where
  | nil
  | node (v : Option ℕ) (z o : NT)
  deriving DecidableEq, Repr

namespace NT

def val : NT → Option ℕ | nil => none | node v _ _ => v
def zer : NT → NT | nil => nil | node _ z _ => z
def one : NT → NT | nil => nil | node _ _ o => o

/-- Lookup with fuel (the key itself is enough fuel, since it halves at each level). -/
def getF : ℕ → NT → ℕ → Option ℕ
  | 0, t, _ => t.val
  | f + 1, t, x => if x = 0 then t.val else if x % 2 = 0 then getF f t.zer (x / 2)
      else getF f t.one (x / 2)

/-- Specification of lookup (fuel form). -/
def getS (t : NT) (x : ℕ) : Option ℕ := getF x t x

/-- Lookup, by structural recursion on the trie (stops at once on an empty subtrie).  Written with
`Nat.beq`, `Nat.mod`, `Nat.div` and `cond` so that the kernel evaluates it with few steps. -/
def get : NT → ℕ → Option ℕ
  | nil, _ => none
  | node v z o, x => cond (Nat.beq x 0) v
      (cond (Nat.beq (Nat.mod x 2) 0) (get z (Nat.div x 2)) (get o (Nat.div x 2)))

def setF : ℕ → NT → ℕ → ℕ → NT
  | 0, t, _, v => node (some v) t.zer t.one
  | f + 1, t, x, v => if x = 0 then node (some v) t.zer t.one
      else if x % 2 = 0 then node t.val (setF f t.zer (x / 2) v) t.one
      else node t.val t.zer (setF f t.one (x / 2) v)

/-- Insertion as evaluated (same function as `setF`, kernel-friendly form). -/
def setB : ℕ → NT → ℕ → ℕ → NT
  | 0, t, _, v => node (some v) t.zer t.one
  | f + 1, t, x, v => cond (Nat.beq x 0) (node (some v) t.zer t.one)
      (cond (Nat.beq (Nat.mod x 2) 0) (node t.val (setB f t.zer (Nat.div x 2) v) t.one)
        (node t.val t.zer (setB f t.one (Nat.div x 2) v)))

def set (t : NT) (x v : ℕ) : NT := setB x t x v

theorem cnd {α : Type} (b c : ℕ) (p q : α) : cond (Nat.beq b c) p q = if b = c then p else q := by
  by_cases h : b = c
  · subst h; simp [Nat.beq_refl]
  · rw [if_neg h]
    have : Nat.beq b c = false := by
      cases hb : Nat.beq b c
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    rw [this]; rfl

theorem setB_eq : ∀ (f : ℕ) (t : NT) (x v : ℕ), setB f t x v = setF f t x v
  | 0, _, _, _ => rfl
  | f + 1, t, x, v => by
    rw [setB, setF, cnd, cnd, setB_eq f, setB_eq f]; rfl

theorem half_le {x f : ℕ} (h : x ≤ f + 1) : x / 2 ≤ f := by omega

theorem getF_nil : ∀ f x, getF f nil x = none
  | 0, _ => rfl
  | f + 1, x => by simp only [getF, val, zer, one, getF_nil f]; split_ifs <;> rfl

theorem getF_fuel : ∀ (f g : ℕ) (t : NT) (x : ℕ), x ≤ f → x ≤ g → getF f t x = getF g t x
  | 0, 0, _, _, _, _ => rfl
  | 0, g + 1, t, x, hf, _ => by
    have : x = 0 := by omega
    subst this; simp [getF]
  | f + 1, 0, t, x, _, hg => by
    have : x = 0 := by omega
    subst this; simp [getF]
  | f + 1, g + 1, t, x, hf, hg => by
    simp only [getF]
    split_ifs with h0 h2
    · rfl
    · exact getF_fuel f g _ _ (half_le hf) (half_le hg)
    · exact getF_fuel f g _ _ (half_le hf) (half_le hg)

@[simp] theorem val_node (v : Option ℕ) (z o : NT) : (node v z o).val = v := rfl
@[simp] theorem zer_node (v : Option ℕ) (z o : NT) : (node v z o).zer = z := rfl
@[simp] theorem one_node (v : Option ℕ) (z o : NT) : (node v z o).one = o := rfl

theorem getF_eta : ∀ (g : ℕ) (t : NT) (x : ℕ), getF g (node t.val t.zer t.one) x = getF g t x
  | 0, t, x => by cases t <;> rfl
  | g + 1, t, x => by cases t <;> rfl

theorem getF_set : ∀ (f g : ℕ) (t : NT) (k v x : ℕ), k ≤ f → x ≤ g →
    getF g (setF f t k v) x = if x = k then some v else getF g t x
  | 0, g, t, k, v, x, hk, hx => by
    have hk0 : k = 0 := by omega
    subst hk0
    cases g with
    | zero =>
      have : x = 0 := by omega
      subst this; simp [setF, getF]
    | succ g =>
      simp only [setF, getF, val_node, zer_node, one_node]
      by_cases h0 : x = 0
      · simp [h0]
      · simp only [h0, ite_false]
        try (split_ifs <;> cases t <;> rfl)
  | f + 1, g, t, k, v, x, hk, hx => by
    cases g with
    | zero =>
      have : x = 0 := by omega
      subst this
      simp only [setF, getF]
      by_cases hk0 : k = 0
      · simp [hk0]
      · have : (0 : ℕ) ≠ k := fun h => hk0 h.symm
        simp only [hk0, this, ite_false]
        split_ifs <;> simp
    | succ g =>
      have IH := fun t' => getF_set f g t' (k / 2) v (x / 2) (half_le hk) (half_le hx)
      by_cases hk0 : k = 0
      · subst hk0
        simp only [setF, getF, ite_true, val_node, zer_node, one_node]
        by_cases hx0 : x = 0
        · simp [hx0]
        · simp only [hx0, ite_false]
      · by_cases hx0 : x = 0
        · subst hx0
          have : (0 : ℕ) ≠ k := fun h => hk0 h.symm
          simp only [setF, getF, hk0, this, ite_true, ite_false]
          split_ifs <;> simp
        · have hxk : x = k ↔ (x % 2 = k % 2 ∧ x / 2 = k / 2) := by omega
          simp only [setF, getF, hk0, hx0, ite_false]
          by_cases hk2 : k % 2 = 0 <;> by_cases hx2 : x % 2 = 0 <;>
            simp only [hk2, hx2, ite_true, ite_false, val_node, zer_node, one_node, IH] <;>
            (by_cases h' : x = k <;> simp only [h', ite_true, ite_false] <;>
              first | (subst h'; simp_all) | (rw [if_neg (by omega)]) | omega)

theorem get_eq : ∀ (t : NT) (x : ℕ), t.get x = t.getS x
  | nil, x => (getF_nil x x).symm
  | node v z o, x => by
    unfold get getS
    rw [cnd, cnd]
    change (if x = 0 then v else if x % 2 = 0 then get z (x / 2) else get o (x / 2)) = _
    by_cases hx : x = 0
    · subst hx; simp [getF]
    · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      simp only [hx, ite_false, getF, zer_node, one_node]
      split_ifs
      · rw [get_eq z, getS, getF_fuel x' ((x' + 1) / 2) _ _ (by omega) le_rfl]
      · rw [get_eq o, getS, getF_fuel x' ((x' + 1) / 2) _ _ (by omega) le_rfl]

theorem get_set (t : NT) (k v x : ℕ) : (t.set k v).get x = if x = k then some v else t.get x := by
  rw [get_eq, get_eq, set, setB_eq]; exact getF_set k x t k v x le_rfl le_rfl

theorem get_set_some {m : NT} {k v x w : ℕ} (h : (m.set k v).get x = some w) :
    (x = k ∧ w = v) ∨ m.get x = some w := by
  rw [get_set] at h
  split_ifs at h with hx
  · cases h; exact Or.inl ⟨hx, rfl⟩
  · exact Or.inr h

theorem get_nil (x : ℕ) : nil.get x = none := rfl

end NT

/-! ## Fast tables -/

structure FT where
  n : ℕ
  E : NT
  F : NT
  Fi : NT
  A : NT
  P : NT
  deriving DecidableEq, Repr

namespace FT

def T (t : FT) : L3 → NT | .e => t.E | .f => t.F | .fi => t.Fi

def setT (t : FT) : L3 → ℕ → ℕ → FT
  | .e, x, y => { t with E := t.E.set x y }
  | .f, x, y => { t with F := t.F.set x y }
  | .fi, x, y => { t with Fi := t.Fi.set x y }

def setA (t : FT) (x a : ℕ) : FT := { t with A := t.A.set x a }
def setP (t : FT) (x y : ℕ) : FT := { t with P := t.P.set x y }

theorem T_setT (t : FT) (l m : L3) (x y : ℕ) :
    (t.setT l x y).T m = if l = m then (t.T m).set x y else t.T m := by
  cases l <;> cases m <;> rfl

@[simp] theorem setT_n (t : FT) (l : L3) (x y : ℕ) : (t.setT l x y).n = t.n := by cases l <;> rfl
@[simp] theorem setT_A (t : FT) (l : L3) (x y : ℕ) : (t.setT l x y).A = t.A := by cases l <;> rfl
@[simp] theorem setT_P (t : FT) (l : L3) (x y : ℕ) : (t.setT l x y).P = t.P := by cases l <;> rfl

end FT

open FT

def findF (t : FT) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => match t.P.get x with
    | some y => findF t k y
    | none => x

def ffind (t : FT) (x : ℕ) : ℕ := findF t (x + 1) x

def fstep (t : FT) (l : L3) (x : ℕ) : Option ℕ :=
  match (t.T l).get (ffind t x) with
  | some y => some (ffind t y)
  | none => none

def fwalk (t : FT) : List L3 → ℕ → Option ℕ
  | [], x => some x
  | l :: w, x => (fstep t l x).bind (fwalk t w)

def farOf (t : FT) (x : ℕ) : Option ℕ := t.A.get (ffind t x)

theorem fwalk_append (t : FT) (u v : List L3) (x : ℕ) :
    fwalk t (u ++ v) x = (fwalk t u x).bind (fwalk t v) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, fwalk]
    cases fstep t a x <;> simp [ih]

section Inv
variable {D : Type} [Finite D] (G : Hypermap D) (x0 : D)

structure FInv (t : FT) (φ : ℕ → D) : Prop where
  link : ∀ l x y, (t.T l).get x = some y → perm3 G l (φ x) = φ y ∧ x < t.n ∧ y < t.n
  ar : ∀ x a, t.A.get x = some a → G.arity (φ x) = a ∧ x < t.n
  fw : ∀ x y, t.P.get x = some y → φ x = φ y ∧ x < t.n ∧ y < t.n
  root : φ 0 = x0
  pos : 0 < t.n

end Inv

section Sound
variable {D : Type} [Finite D] {G : Hypermap D} {x0 : D} {t : FT} {φ : ℕ → D}

theorem findF_sound (h : FInv G x0 t φ) : ∀ k {x : ℕ}, x < t.n → φ (findF t k x) = φ x ∧ findF t k x < t.n
  | 0, x, hx => ⟨rfl, hx⟩
  | k + 1, x, hx => by
    simp only [findF]
    split
    · rename_i y hy
      obtain ⟨h1, -, h3⟩ := h.fw x y hy
      obtain ⟨h4, h5⟩ := findF_sound h k h3
      exact ⟨h4.trans h1.symm, h5⟩
    · exact ⟨rfl, hx⟩

theorem ffind_sound (h : FInv G x0 t φ) {x : ℕ} (hx : x < t.n) :
    φ (ffind t x) = φ x ∧ ffind t x < t.n := findF_sound h _ hx

theorem fstep_sound (h : FInv G x0 t φ) {l : L3} {x y : ℕ} (hx : x < t.n)
    (hs : fstep t l x = some y) : perm3 G l (φ x) = φ y ∧ y < t.n := by
  unfold fstep at hs
  split at hs
  · rename_i z hz
    cases hs
    obtain ⟨h1, h2⟩ := ffind_sound h hx
    obtain ⟨h3, -, h5⟩ := h.link l _ z hz
    obtain ⟨h6, h7⟩ := ffind_sound h h5
    exact ⟨by rw [← h1, h3, h6], h7⟩
  · cases hs

theorem fwalk_sound (h : FInv G x0 t φ) {w : List L3} {x y : ℕ} (hx : x < t.n)
    (hs : fwalk t w x = some y) : permW G w (φ x) = φ y ∧ y < t.n := by
  induction w generalizing x with
  | nil => cases hs; exact ⟨rfl, hx⟩
  | cons a w ih =>
    simp only [fwalk] at hs
    obtain ⟨z, hz, hw⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨h1, h2⟩ := fstep_sound h hx hz
    obtain ⟨h3, h4⟩ := ih h2 hw
    exact ⟨by simp only [permW, h1, h3], h4⟩

theorem fwalk_invRev (hp : G.Plain) (h : FInv G x0 t φ) {w : List L3} {x y : ℕ} (hx : x < t.n)
    (hs : fwalk t (invRev w) x = some y) : permW G w (φ y) = φ x ∧ y < t.n := by
  induction w generalizing x y with
  | nil => cases hs; exact ⟨rfl, hx⟩
  | cons a w ih =>
    have : invRev (a :: w) = invRev w ++ [a.inv] := by simp [invRev]
    rw [this, fwalk_append] at hs
    obtain ⟨z, hz, hw⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨h1, h2⟩ := ih hx hz
    simp only [fwalk, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hu'⟩ := hw
    cases hu'
    obtain ⟨h3, h4⟩ := fstep_sound h h2 hu
    refine ⟨?_, h4⟩
    simp only [permW]
    rw [perm3_of_inv G hp h3, h1]

theorem farOf_sound (h : FInv G x0 t φ) {x a : ℕ} (hx : x < t.n) (hs : farOf t x = some a) :
    G.arity (φ x) = a := by
  obtain ⟨h1, -⟩ := h.ar _ a hs
  rw [(ffind_sound h hx).1] at h1
  exact h1

/-! ### Primitive updates -/

theorem finv_setT (h : FInv G x0 t φ) {l : L3} {x y : ℕ} (hx : x < t.n) (hy : y < t.n)
    (hl : perm3 G l (φ x) = φ y) : FInv G x0 (t.setT l x y) φ := by
  refine ⟨fun m a b hab => ?_, fun a b => by simpa using h.ar a b, fun a b => by simpa using h.fw a b,
    h.root, by simpa using h.pos⟩
  rw [T_setT, setT_n] at *
  split_ifs at hab with hlm
  · rcases NT.get_set_some hab with ⟨hax, rfl⟩ | hab
    · subst hlm hax; exact ⟨hl, hx, hy⟩
    · exact h.link m a b hab
  · exact h.link m a b hab

theorem finv_setA (h : FInv G x0 t φ) {x a : ℕ} (hx : x < t.n) (ha : G.arity (φ x) = a) :
    FInv G x0 (t.setA x a) φ := by
  refine ⟨h.link, fun y b hy => ?_, h.fw, h.root, h.pos⟩
  simp only [FT.setA] at hy
  rcases NT.get_set_some hy with ⟨hyx, rfl⟩ | hy
  · subst hyx; exact ⟨ha, hx⟩
  · exact h.ar y b hy

theorem finv_setP (h : FInv G x0 t φ) {x y : ℕ} (hx : x < t.n) (hy : y < t.n) (he : φ x = φ y) :
    FInv G x0 (t.setP x y) φ := by
  refine ⟨h.link, h.ar, fun a b hab => ?_, h.root, h.pos⟩
  simp only [FT.setP] at hab
  rcases NT.get_set_some hab with ⟨hax, rfl⟩ | hab
  · subst hax; exact ⟨he, hx, hy⟩
  · exact h.fw a b hab

theorem finv_fresh (h : FInv G x0 t φ) (v : D) :
    FInv G x0 { t with n := t.n + 1 } (Function.update φ t.n v) := by
  have hne : ∀ {z}, z < t.n → z ≠ t.n := fun hz => Nat.ne_of_lt hz
  refine ⟨fun l x y hxy => ?_, fun x a hx => ?_, fun x y hxy => ?_, ?_, by simp⟩
  · have := h.link l x y (by cases l <;> exact hxy)
    obtain ⟨h1, h2, h3⟩ := this
    simp only [Function.update_of_ne (hne h2), Function.update_of_ne (hne h3)]
    exact ⟨h1, by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := h.ar x a hx
    simp only [Function.update_of_ne (hne h2)]
    exact ⟨h1, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := h.fw x y hxy
    simp only [Function.update_of_ne (hne h2), Function.update_of_ne (hne h3)]
    exact ⟨h1, by omega, by omega⟩
  · simp only [Function.update_of_ne (hne h.pos)]
    exact h.root

end Sound

/-! ## Certificate-driven operations -/

/-- Merge the classes of `a` and `b` (the larger root forwards to the smaller one); entries of the
larger root fill empty slots of the smaller.  Entries are never deleted. -/
def fmerge (t : FT) (a b : ℕ) : FT :=
  let a := ffind t a
  let b := ffind t b
  if a = b then t else
  let hi := max a b
  let lo := min a b
  let cp : NT → NT := fun m => match m.get lo, m.get hi with
    | none, some v => m.set lo v
    | _, _ => m
  { t with P := t.P.set hi lo, E := cp t.E, F := cp t.F, Fi := cp t.Fi, A := cp t.A }

/-- Set a slot only if it is empty. -/
def setIf (m : NT) (x y : ℕ) : NT := match m.get x with
  | none => m.set x y
  | some _ => m

def faddLink (t : FT) (l : L3) (p q : ℕ) : FT :=
  match l with
  | .e => { t with E := setIf (setIf t.E p q) q p }
  | .f => { t with F := setIf t.F p q, Fi := setIf t.Fi q p }
  | .fi => { t with Fi := setIf t.Fi p q, F := setIf t.F q p }

/-- The relator at a dart: the node relator, or the face relator when the arity is known. -/
def relW (t : FT) (face : Bool) (x : ℕ) : Option (List L3) :=
  if face then (farOf t x).map fun a => List.replicate a .f else some nodeRel

inductive FAct where
  /-- fresh dart `y` with `x --l--> y` -/
  | nw (l : L3) (x : ℕ)
  /-- relator at `x`: the letter at position `i` links the two partial walks -/
  | lk (face : Bool) (x i : ℕ)
  /-- relator at `x`: the two walks to position `i` end at the same dart -/
  | mg (face : Bool) (x i : ℕ)
  /-- congruence: `a`, `b` in one class, their `l`-images merge -/
  | cg (l : L3) (a b : ℕ)
  /-- arity copied along a face step -/
  | ap (l : L3) (x : ℕ)
  deriving DecidableEq, Repr

def fapply (t : FT) : FAct → FT
  | .nw l x => if x < t.n then
    let x := ffind t x
    match (t.T l).get x with
    | some _ => t
    | none =>
      let t1 : FT := { (faddLink t l x t.n) with n := t.n + 1 }
      if l = .e then t1 else match t.A.get x with
      | some a => t1.setA t.n a
      | none => t1
    else t
  | .lk face x i => if x < t.n then match relW t face x with
    | none => t
    | some r => match r[i]?, fwalk t (r.take i) (ffind t x),
        fwalk t (invRev (r.drop (i + 1))) (ffind t x) with
      | some l, some p, some q => faddLink t l p q
      | _, _, _ => t
    else t
  | .mg face x i => if x < t.n then match relW t face x with
    | none => t
    | some r => match fwalk t (r.take i) (ffind t x), fwalk t (invRev (r.drop i)) (ffind t x) with
      | some p, some q => fmerge t p q
      | _, _ => t
    else t
  | .cg l a b =>
    if ffind t a = ffind t b then
      match (t.T l).get a, (t.T l).get b with
      | some u, some v => fmerge t u v
      | _, _ => t
    else t
  | .ap l x => if l = .e then t else if x < t.n then
    match farOf t x, fstep t l x with
    | some a, some y => match farOf t y with
      | none => t.setA (ffind t y) a
      | some _ => t
    | _, _ => t
    else t

/-- Contradiction witnesses. -/
inductive Wit where
  /-- two arity facts of one class differ -/
  | ar (x y : ℕ)
  /-- the arity changes along a face step -/
  | al (l : L3) (x : ℕ)
  /-- an edge fixes a dart -/
  | ed (x : ℕ)
  /-- a face closes before its arity -/
  | sf (x k : ℕ)
  deriving DecidableEq, Repr

def wit (t : FT) : Wit → Bool
  | .ar x y => decide (x < t.n) && decide (y < t.n) && ffind t x == ffind t y && match t.A.get x, t.A.get y with
    | some a, some b => a != b
    | _, _ => false
  | .al l x => l != .e && decide (x < t.n) && match farOf t x, fstep t l x with
    | some a, some y => match farOf t y with
      | some b => a != b
      | none => false
    | _, _ => false
  | .ed x => decide (x < t.n) && match fstep t .e x with
    | some y => y == ffind t x
    | none => false
  | .sf x k => decide (x < t.n) && match farOf t x with
    | some a => decide (0 < k) && decide (k < a) &&
        fwalk t (List.replicate k .f) (ffind t x) == some (ffind t x)
    | none => false

/-- Close the face of `x` with arity `d`, then run the certificate's deductions.
`none`: the patch already gives that face another arity. -/
def fclose (t : FT) (x d : ℕ) (acts : List FAct) : Option FT :=
  if x < t.n then
  let x' := ffind t x
  match t.A.get x' with
  | some a => if a = d then some (acts.foldl fapply t) else none
  | none => some (acts.foldl fapply (t.setA x' d))
  else some t

def finit : FT := ⟨1, .nil, .nil, .nil, .nil, .nil⟩

/-! ## Soundness of the certificate-driven operations -/

section Ops
variable {D : Type} [Finite D] {G : Hypermap D} {x0 : D} {t : FT} {φ : ℕ → D}

theorem setIf_get {m : NT} {x y z w : ℕ} (h : (setIf m x y).get z = some w) :
    (z = x ∧ w = y) ∨ m.get z = some w := by
  unfold setIf at h
  split at h
  · exact NT.get_set_some h
  · exact Or.inr h

theorem cp_get {m : NT} {lo hi z w : ℕ}
    (h : (match m.get lo, m.get hi with
      | none, some v => m.set lo v
      | _, _ => m).get z = some w) :
    m.get z = some w ∨ (z = lo ∧ m.get hi = some w) := by
  split at h
  · rename_i v _ hv
    rcases NT.get_set_some h with ⟨hz, rfl⟩ | h
    · exact Or.inr ⟨hz, hv⟩
    · exact Or.inl h
  · exact Or.inl h

theorem finv_merge (h : FInv G x0 t φ) {a b : ℕ} (ha : a < t.n) (hb : b < t.n) (he : φ a = φ b) :
    FInv G x0 (fmerge t a b) φ := by
  obtain ⟨h1, h2⟩ := ffind_sound h ha
  obtain ⟨h3, h4⟩ := ffind_sound h hb
  unfold fmerge
  simp only
  split_ifs with hab
  · exact h
  set a' := ffind t a
  set b' := ffind t b
  have hlo : min a' b' < t.n := by omega
  have hhi : max a' b' < t.n := by omega
  have hφ : φ (max a' b') = φ (min a' b') := by
    rcases le_total a' b' with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, h3, h1, he]
    · rw [max_eq_left hle, min_eq_right hle, h3, h1, he]
  refine ⟨fun l x y hxy => ?_, fun x c hx => ?_, fun x y hxy => ?_, h.root, h.pos⟩
  · have hT : ∀ m : NT, (m = t.T l) → (match m.get (min a' b'), m.get (max a' b') with
        | none, some v => m.set (min a' b') v
        | _, _ => m).get x = some y → perm3 G l (φ x) = φ y ∧ x < t.n ∧ y < t.n := by
      intro m hm hg
      subst hm
      rcases cp_get hg with hg1 | ⟨hz, hg2⟩
      · exact h.link l x y hg1
      · obtain ⟨k1, -, k3⟩ := h.link l _ y hg2
        subst hz
        exact ⟨by rw [← hφ]; exact k1, hlo, k3⟩
    cases l
    · exact hT _ rfl hxy
    · exact hT _ rfl hxy
    · exact hT _ rfl hxy
  · rcases cp_get hx with hg1 | ⟨hz, hg2⟩
    · exact h.ar x c hg1
    · obtain ⟨k1, -⟩ := h.ar _ c hg2
      subst hz
      exact ⟨by rw [← hφ]; exact k1, hlo⟩
  · rcases NT.get_set_some hxy with ⟨hx, rfl⟩ | hxy
    · subst hx; exact ⟨hφ, hhi, hlo⟩
    · exact h.fw x y hxy

theorem finv_addLink (hp : G.Plain) (h : FInv G x0 t φ) {l : L3} {p q : ℕ} (hpn : p < t.n)
    (hqn : q < t.n) (hl : perm3 G l (φ p) = φ q) : FInv G x0 (faddLink t l p q) φ := by
  have hinv : perm3 G l.inv (φ q) = φ p := by rw [← hl]; exact perm3_inv G hp l _
  have key : ∀ (m : L3) (M : NT), (∀ x y, M.get x = some y → perm3 G m (φ x) = φ y ∧ x < t.n ∧ y < t.n) →
      ∀ x y a b, perm3 G m (φ a) = φ b → a < t.n → b < t.n → (setIf M a b).get x = some y →
      perm3 G m (φ x) = φ y ∧ x < t.n ∧ y < t.n := by
    intro m M hM x y a b hab ha hb hg
    rcases setIf_get hg with ⟨rfl, rfl⟩ | hg
    · exact ⟨hab, ha, hb⟩
    · exact hM x y hg
  have hE : ∀ x y, t.E.get x = some y → perm3 G .e (φ x) = φ y ∧ x < t.n ∧ y < t.n := h.link .e
  refine ⟨fun m x y hxy => ?_, by cases l <;> exact h.ar, by cases l <;> exact h.fw, h.root,
    by cases l <;> exact h.pos⟩
  cases l <;> cases m <;> simp only [faddLink, FT.T] at hxy ⊢
  · exact key .e _ (fun x y hg => key .e t.E hE x y p q hl hpn hqn hg) x y q p
      (by simpa [L3.inv] using hinv) hqn hpn hxy
  all_goals first
    | exact h.link _ x y hxy
    | exact key _ _ (h.link _) x y p q hl hpn hqn hxy
    | exact key _ _ (h.link _) x y q p hinv hqn hpn hxy

theorem arity_perm3 {l : L3} (hl : l ≠ .e) (z : D) : G.arity (perm3 G l z) = G.arity z := by
  cases l
  · exact absurd rfl hl
  · exact G.arity_face z
  · simp only [perm3]
    rw [← G.arity_face (G.face.symm z), Equiv.apply_symm_apply]

theorem relW_sound (hp : G.Plain) (hc : G.Cubic) (h : FInv G x0 t φ) {face : Bool} {x : ℕ}
    (hx : x < t.n) {r : List L3} (hr : relW t face x = some r) : permW G r (φ x) = φ x := by
  unfold relW at hr
  split_ifs at hr
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    have h1 := farOf_sound h hx ha
    rw [permW_face, ← h1]
    exact Function.iterate_minimalPeriod
  · cases hr; exact permW_nodeRel G hp hc _

theorem finv_fapply (hp : G.Plain) (hc : G.Cubic) (h : FInv G x0 t φ) (a : FAct) :
    ∃ φ', FInv G x0 (fapply t a) φ' := by
  cases a with
  | nw l x =>
    simp only [fapply]
    by_cases hx : x < t.n
    swap; · rw [if_neg hx]; exact ⟨φ, h⟩
    rw [if_pos hx]
    obtain ⟨h1, h2⟩ := ffind_sound h hx
    set x' := ffind t x
    rcases hT : (t.T l).get x' with _ | z
    swap; · exact ⟨φ, h⟩
    simp only
    set φ' := Function.update φ t.n (perm3 G l (φ x'))
    have hf := finv_fresh h (perm3 G l (φ x'))
    have hne : x' ≠ t.n := Nat.ne_of_lt h2
    have hl : perm3 G l (φ' x') = φ' t.n := by
      simp [φ', Function.update_of_ne hne]
    have h3 := finv_addLink hp hf (p := x') (q := t.n) (by simp; omega) (by simp) hl
    have heq : faddLink { t with n := t.n + 1 } l x' t.n = { faddLink t l x' t.n with n := t.n + 1 } := by
      cases l <;> rfl
    rw [heq] at h3
    have hn : ({ faddLink t l x' t.n with n := t.n + 1 } : FT).n = t.n + 1 := rfl
    refine ⟨φ', ?_⟩
    by_cases hle : l = .e
    · rw [if_pos hle]; exact h3
    · rw [if_neg hle]
      rcases hA : t.A.get x' with _ | a
      · exact h3
      · refine finv_setA h3 (by rw [hn]; omega) ?_
        simp only [φ', Function.update_self]
        rw [arity_perm3 hle]
        exact (h.ar x' a hA).1
  | lk face x i =>
    simp only [fapply]
    split_ifs with hx
    swap; · exact ⟨φ, h⟩
    obtain ⟨h1, h2⟩ := ffind_sound h hx
    split
    · exact ⟨φ, h⟩
    · rename_i r hr
      have hrr := relW_sound hp hc h hx hr
      split
      · rename_i l p q hl hwp hwq
        obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
        obtain ⟨k1, k2⟩ := fwalk_sound h h2 hwp
        obtain ⟨k3, k4⟩ := fwalk_invRev hp h h2 hwq
        rw [h1] at k1 k3
        exact ⟨φ, finv_addLink hp h k2 k4 (rel_split hrr hi k1 k3)⟩
      · exact ⟨φ, h⟩
  | mg face x i =>
    simp only [fapply]
    split_ifs with hx
    swap; · exact ⟨φ, h⟩
    obtain ⟨h1, h2⟩ := ffind_sound h hx
    split
    · exact ⟨φ, h⟩
    · rename_i r hr
      have hrr := relW_sound hp hc h hx hr
      split
      · rename_i p q hwp hwq
        obtain ⟨k1, k2⟩ := fwalk_sound h h2 hwp
        obtain ⟨k3, k4⟩ := fwalk_invRev hp h h2 hwq
        rw [h1] at k1 k3
        refine ⟨φ, finv_merge h k2 k4 ?_⟩
        apply permW_injective G (r.drop i)
        rw [k3, ← k1, ← permW_append, List.take_append_drop, hrr]
      · exact ⟨φ, h⟩
  | cg l a b =>
    simp only [fapply]
    split_ifs with hab
    · split
      · rename_i u v hu hv
        obtain ⟨k1, k2, k3⟩ := h.link l a u hu
        obtain ⟨k4, k5, k6⟩ := h.link l b v hv
        obtain ⟨m1, -⟩ := ffind_sound h k2
        obtain ⟨m2, -⟩ := ffind_sound h k5
        have : φ a = φ b := by rw [← m1, ← m2, hab]
        exact ⟨φ, finv_merge h k3 k6 (by rw [← k1, ← k4, this])⟩
      · exact ⟨φ, h⟩
    · exact ⟨φ, h⟩
  | ap l x =>
    simp only [fapply]
    split_ifs with he hx
    · exact ⟨φ, h⟩
    · split
      · rename_i c y hc' hy
        obtain ⟨k1, k2⟩ := fstep_sound h hx hy
        split
        · obtain ⟨m1, m2⟩ := ffind_sound h k2
          refine ⟨φ, finv_setA h m2 ?_⟩
          rw [m1, ← k1, arity_perm3 he]
          exact farOf_sound h hx hc'
        · exact ⟨φ, h⟩
      · exact ⟨φ, h⟩
    · exact ⟨φ, h⟩

theorem finv_foldl (hp : G.Plain) (hc : G.Cubic) (acts : List FAct) :
    ∀ (t : FT) (φ : ℕ → D), FInv G x0 t φ → ∃ φ', FInv G x0 (acts.foldl fapply t) φ' := by
  induction acts with
  | nil => intro t φ h; exact ⟨φ, h⟩
  | cons a acts ih =>
    intro t φ h
    obtain ⟨φ', h'⟩ := finv_fapply hp hc h a
    exact ih _ φ' h'

theorem wit_sound (hp : G.Plain) (h : FInv G x0 t φ) (w : Wit) (hw : wit t w = true) : False := by
  cases w with
  | ar x y =>
    simp only [wit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    obtain ⟨⟨⟨hx, hy⟩, he⟩, hm⟩ := hw
    split at hm
    · rename_i a b ha hb
      have k1 := (h.ar x a ha).1
      have k2 := (h.ar y b hb).1
      have : φ x = φ y := by rw [← (ffind_sound h hx).1, ← (ffind_sound h hy).1, he]
      rw [this, k2] at k1
      simp only [bne_iff_ne, ne_eq] at hm
      exact hm k1.symm
    · cases hm
  | al l x =>
    simp only [wit, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hw
    obtain ⟨⟨hl, hx⟩, hm⟩ := hw
    split at hm
    · rename_i a y ha hy
      split at hm
      · rename_i b hb
        obtain ⟨k1, k2⟩ := fstep_sound h hx hy
        have m1 := farOf_sound h hx ha
        have m2 := farOf_sound h k2 hb
        rw [← k1, arity_perm3 hl, m1] at m2
        simp only [bne_iff_ne, ne_eq] at hm
        exact hm m2
      · cases hm
    · cases hm
  | ed x =>
    simp only [wit, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨hx, hm⟩ := hw
    split at hm
    · rename_i y hy
      simp only [beq_iff_eq] at hm
      obtain ⟨k1, -⟩ := fstep_sound h hx hy
      rw [hm, (ffind_sound h hx).1] at k1
      exact hp.edge_ne _ k1
    · cases hm
  | sf x k =>
    simp only [wit, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨hx, hm⟩ := hw
    split at hm
    · rename_i a ha
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      obtain ⟨⟨hk0, hka⟩, hwk⟩ := hm
      obtain ⟨m1, m2⟩ := ffind_sound h hx
      obtain ⟨k1, -⟩ := fwalk_sound h m2 hwk
      rw [permW_face] at k1
      have := Function.IsPeriodicPt.minimalPeriod_le hk0 k1
      have ha' := farOf_sound h hx ha
      rw [← m1] at ha'
      unfold Hypermap.arity at ha'
      omega
    · cases hm

theorem fclose_sound (hp : G.Plain) (hc : G.Cubic) (h : FInv G x0 t φ) {x d : ℕ}
    (hd : G.arity (φ x) = d) (acts : List FAct) :
    match fclose t x d acts with
    | none => False
    | some t' => ∃ φ', FInv G x0 t' φ' := by
  unfold fclose
  by_cases hx : x < t.n
  · obtain ⟨h1, h2⟩ := ffind_sound h hx
    rw [if_pos hx]
    rcases hA : t.A.get (ffind t x) with _ | a
    · simp only [hA]
      exact finv_foldl hp hc acts _ φ (finv_setA h h2 (by rw [h1]; exact hd))
    · have k := (h.ar _ a hA).1
      rw [h1, hd] at k
      subst k
      simp only [hA, if_true]
      exact finv_foldl hp hc acts t φ h
  · rw [if_neg hx]; exact ⟨φ, h⟩

theorem finit_inv : FInv G x0 finit (fun _ => x0) :=
  ⟨fun l x y hxy => by cases l <;> simp [finit, FT.T, NT.get_nil] at hxy,
   fun x a hx => by simp [finit, NT.get_nil] at hx,
   fun x y hxy => by simp [finit, NT.get_nil] at hxy, rfl, by simp [finit]⟩

end Ops

end FourColor.WinnMayer.Heesch.Dis
