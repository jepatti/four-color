import Heesch.Dis.Words

/-!
# Coset-table patches (stage 2 of the no-6s discharging replay)

A patch is a list of links `(l, x, y)` between dart *names* `x y : ℕ` (letters `e`, `f`) and a list
of arity facts `(x, a)`.  It is *sound* for a hypermap `G` at a dart `x0` when some naming
`φ : ℕ → D` with `φ 0 = x0` makes every link and every arity fact true.  `φ` need not be injective:
the patch is a quotient of the universal cover of the view of `x0`, nothing is claimed distinct.

Every operation of the builder (fresh dart, link deduced by a relator scan, merge of two names with
equal image, arity propagation) keeps soundness; the contradictions it reports are real.
-/

namespace FourColor.WinnMayer.Heesch.Dis

open FourColor FourColor.Hypermap

inductive L3 | e | f | fi
  deriving DecidableEq, Repr

def L3.inv : L3 → L3 | .e => .e | .f => .fi | .fi => .f

section Perm
variable {D : Type} (G : Hypermap D)

def perm3 : L3 → D → D
  | .e => G.edge | .f => G.face | .fi => G.face.symm

def permW : List L3 → D → D
  | [], x => x
  | l :: w, x => permW w (perm3 G l x)

theorem permW_append (u v : List L3) (x : D) : permW G (u ++ v) x = permW G v (permW G u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih _

theorem perm3_injective (l : L3) : Function.Injective (perm3 G l) := by
  cases l
  · exact G.edge.injective
  · exact G.face.injective
  · exact G.face.symm.injective

theorem permW_injective (w : List L3) : Function.Injective (permW G w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons a w ih => exact fun x y h => perm3_injective G a (ih h)

theorem perm3_inv (hp : G.Plain) (l : L3) (x : D) : perm3 G l.inv (perm3 G l x) = x := by
  cases l
  · exact hp.edge_edge x
  · exact G.face.symm_apply_apply x
  · exact G.face.apply_symm_apply x

theorem perm3_of_inv (hp : G.Plain) {l : L3} {x y : D} (h : perm3 G l.inv x = y) :
    perm3 G l y = x := by
  have := perm3_inv G hp l.inv x
  cases l <;> simp_all [L3.inv]

/-- `node x = edge (face⁻¹ x)` in a plain map. -/
theorem node_eq (hp : G.Plain) (x : D) : G.node x = G.edge (G.face.symm x) := by
  have h := congrArg (fun σ : Equiv.Perm D => σ (G.edge (G.face.symm x))) G.node_face_edge
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h
  rw [hp.edge_edge, Equiv.apply_symm_apply] at h
  exact h

def nodeRel : List L3 := [.fi, .e, .fi, .e, .fi, .e]

theorem permW_nodeRel (hp : G.Plain) (hc : G.Cubic) (z : D) : permW G nodeRel z = z := by
  have h := Hypermap.CubicOn.node_node_node hc z (Set.mem_univ z)
  simp only [node_eq G hp] at h
  exact h

theorem permW_face (a : ℕ) (z : D) : permW G (List.replicate a .f) z = G.face^[a] z := by
  induction a generalizing z with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply]
    exact ih _

end Perm

/-! ## Tables -/

structure Tab where
  n : ℕ
  L : List (L3 × ℕ × ℕ)
  A : List (ℕ × ℕ)
  fw : List (ℕ × ℕ)
  deriving DecidableEq, Repr

section Inv
variable {D : Type} [Finite D] (G : Hypermap D) (x0 : D)

/-- The naming `φ` makes every link and arity fact of `t` true. -/
structure Inv (t : Tab) (φ : ℕ → D) : Prop where
  link : ∀ p ∈ t.L, perm3 G p.1 (φ p.2.1) = φ p.2.2 ∧ p.2.1 < t.n ∧ p.2.2 < t.n
  ar : ∀ p ∈ t.A, G.arity (φ p.1) = p.2 ∧ p.1 < t.n
  fw : ∀ p ∈ t.fw, φ p.1 = φ p.2 ∧ p.1 < t.n ∧ p.2 < t.n
  root : φ 0 = x0
  pos : 0 < t.n

def Sound (t : Tab) : Prop := ∃ φ, Inv G x0 t φ

end Inv

/-! ## Lookups and walks -/

def isE (x : ℕ) (p : L3 × ℕ × ℕ) : Bool := p.1 == .e && p.2.1 == x
def isEr (x : ℕ) (p : L3 × ℕ × ℕ) : Bool := p.1 == .e && p.2.2 == x
def isF (x : ℕ) (p : L3 × ℕ × ℕ) : Bool := p.1 == .f && p.2.1 == x
def isFr (x : ℕ) (p : L3 × ℕ × ℕ) : Bool := p.1 == .f && p.2.2 == x

def step (t : Tab) : L3 → ℕ → Option ℕ
  | .e, x => match t.L.find? (isE x) with
    | some p => some p.2.2
    | none => (t.L.find? (isEr x)).map (·.2.1)
  | .f, x => (t.L.find? (isF x)).map (·.2.2)
  | .fi, x => (t.L.find? (isFr x)).map (·.2.1)

def walk (t : Tab) : List L3 → ℕ → Option ℕ
  | [], x => some x
  | l :: w, x => (step t l x).bind (walk t w)

def invRev (w : List L3) : List L3 := (w.reverse).map L3.inv

theorem walk_append (t : Tab) (u v : List L3) (x : ℕ) :
    walk t (u ++ v) x = (walk t u x).bind (walk t v) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, walk]
    cases step t a x <;> simp [ih]

section Sound
variable {D : Type} [Finite D] {G : Hypermap D} {x0 : D} {t : Tab} {φ : ℕ → D}

theorem step_sound (hp : G.Plain) (h : Inv G x0 t φ) {l : L3} {x y : ℕ}
    (hs : step t l x = some y) : perm3 G l (φ x) = φ y ∧ y < t.n := by
  cases l with
  | e =>
    simp only [step] at hs
    split at hs
    · rename_i p hp'
      have hm := List.mem_of_find?_eq_some hp'
      have hq := List.find?_some hp'
      simp only [isE, Bool.and_eq_true, beq_iff_eq] at hq
      obtain ⟨h1, h2, h3⟩ := h.link p hm
      cases hs; rw [hq.1] at h1; rw [hq.2] at h1; exact ⟨h1, h3⟩
    · obtain ⟨p, hp', rfl⟩ := Option.map_eq_some_iff.mp hs
      have hm := List.mem_of_find?_eq_some hp'
      have hq := List.find?_some hp'
      simp only [isEr, Bool.and_eq_true, beq_iff_eq] at hq
      obtain ⟨h1, h2, h3⟩ := h.link p hm
      rw [hq.1, hq.2] at h1
      refine ⟨?_, h2⟩
      simp only [perm3] at h1 ⊢
      rw [← h1, hp.edge_edge]
  | f =>
    simp only [step] at hs
    obtain ⟨p, hp', rfl⟩ := Option.map_eq_some_iff.mp hs
    have hm := List.mem_of_find?_eq_some hp'
    have hq := List.find?_some hp'
    simp only [isF, Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨h1, h2, h3⟩ := h.link p hm
    rw [hq.1, hq.2] at h1; exact ⟨h1, h3⟩
  | fi =>
    simp only [step] at hs
    obtain ⟨p, hp', rfl⟩ := Option.map_eq_some_iff.mp hs
    have hm := List.mem_of_find?_eq_some hp'
    have hq := List.find?_some hp'
    simp only [isFr, Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨h1, h2, h3⟩ := h.link p hm
    rw [hq.1, hq.2] at h1
    refine ⟨?_, h2⟩
    simp only [perm3] at h1 ⊢
    rw [← h1, Equiv.symm_apply_apply]

theorem walk_sound (hp : G.Plain) (h : Inv G x0 t φ) {w : List L3} {x y : ℕ} (hx : x < t.n)
    (hs : walk t w x = some y) : permW G w (φ x) = φ y ∧ y < t.n := by
  induction w generalizing x with
  | nil => cases hs; exact ⟨rfl, hx⟩
  | cons a w ih =>
    simp only [walk] at hs
    obtain ⟨z, hz, hw⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨h1, h2⟩ := step_sound hp h hz
    obtain ⟨h3, h4⟩ := ih h2 hw
    exact ⟨by simp only [permW, h1, h3], h4⟩

theorem walk_invRev (hp : G.Plain) (h : Inv G x0 t φ) {w : List L3} {x y : ℕ} (hx : x < t.n)
    (hs : walk t (invRev w) x = some y) : permW G w (φ y) = φ x ∧ y < t.n := by
  induction w generalizing x y with
  | nil => cases hs; exact ⟨rfl, hx⟩
  | cons a w ih =>
    have : invRev (a :: w) = invRev w ++ [a.inv] := by simp [invRev]
    rw [this] at hs
    rw [walk_append] at hs
    obtain ⟨z, hz, hw⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨h1, h2⟩ := ih hx hz
    simp only [walk] at hw
    obtain ⟨m, hm, hm'⟩ := Option.bind_eq_some_iff.mp hw
    cases hm'
    obtain ⟨h3, h4⟩ := step_sound hp h hm
    refine ⟨?_, h4⟩
    simp only [permW]
    rw [perm3_of_inv G hp h3, h1]

end Sound


/-! ## Operations -/

/-- Stored form of a link: `fi` links are stored as reversed `f` links. -/
def mkLink : L3 → ℕ → ℕ → L3 × ℕ × ℕ
  | .e, x, y => (.e, x, y)
  | .f, x, y => (.f, x, y)
  | .fi, x, y => (.f, y, x)

def addLink (t : Tab) (l : L3) (x y : ℕ) : Tab := { t with L := mkLink l x y :: t.L }

def fresh (t : Tab) (l : L3) (x : ℕ) : Tab × ℕ := (addLink { t with n := t.n + 1 } l x t.n, t.n)

def addAr (t : Tab) (x a : ℕ) : Tab := { t with A := (x, a) :: t.A }

def relab (a b z : ℕ) : ℕ := if z = a then b else z

def merge (t : Tab) (a b : ℕ) : Tab :=
  { t with L := (t.L.map fun p => (p.1, relab a b p.2.1, relab a b p.2.2)).dedup
           A := (t.A.map fun p => (relab a b p.1, p.2)).dedup
           fw := (a, b) :: t.fw }

/-- Current name of a dart (follow merges). -/
def findD (t : Tab) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => match t.fw.find? (fun p => p.1 == x) with
    | some p => findD t k p.2
    | none => x

def find (t : Tab) (x : ℕ) : ℕ := findD t t.fw.length x

section Ops
variable {D : Type} [Finite D] {G : Hypermap D} {x0 : D} {t : Tab} {φ : ℕ → D}

theorem inv_addLink (h : Inv G x0 t φ) {l : L3} {x y : ℕ} (hx : x < t.n) (hy : y < t.n)
    (hl : perm3 G l (φ x) = φ y) : Inv G x0 (addLink t l x y) φ := by
  refine ⟨fun p hp => ?_, h.ar, h.fw, h.root, h.pos⟩
  simp only [addLink, List.mem_cons] at hp
  rcases hp with rfl | hp
  · cases l
    · exact ⟨hl, hx, hy⟩
    · exact ⟨hl, hx, hy⟩
    · refine ⟨?_, hy, hx⟩
      simp only [mkLink, perm3] at hl ⊢
      rw [← hl, Equiv.apply_symm_apply]
  · exact h.link p hp

theorem inv_fresh (h : Inv G x0 t φ) {l : L3} {x : ℕ} (hx : x < t.n) :
    Inv G x0 (fresh t l x).1 (Function.update φ t.n (perm3 G l (φ x))) := by
  set φ' := Function.update φ t.n (perm3 G l (φ x))
  have hφ : ∀ z, z < t.n → φ' z = φ z := fun z hz => Function.update_of_ne (by omega) _ _
  have h' : Inv G x0 { t with n := t.n + 1 } φ' := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_, by simp⟩
    · obtain ⟨h1, h2, h3⟩ := h.link p hp
      exact ⟨by rw [hφ _ h2, hφ _ h3]; exact h1, by simp; omega, by simp; omega⟩
    · obtain ⟨h1, h2⟩ := h.ar p hp
      exact ⟨by rw [hφ _ h2]; exact h1, by simp; omega⟩
    · obtain ⟨h1, h3, h2⟩ := h.fw p hp
      exact ⟨by rw [hφ _ h3, hφ _ h2]; exact h1, by simp; omega, by simp; omega⟩
    · rw [hφ 0 h.pos]; exact h.root
  refine inv_addLink h' (by simp; omega) (by simp) ?_
  rw [hφ x hx]; simp [φ']

theorem inv_addAr (h : Inv G x0 t φ) {x a : ℕ} (hx : x < t.n) (ha : G.arity (φ x) = a) :
    Inv G x0 (addAr t x a) φ := by
  refine ⟨h.link, fun p hp => ?_, h.fw, h.root, h.pos⟩
  simp only [addAr, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact ⟨ha, hx⟩
  · exact h.ar p hp

theorem relab_sound {a b : ℕ} (hab : φ a = φ b) (z : ℕ) : φ (relab a b z) = φ z := by
  unfold relab; split_ifs with h
  · rw [h, hab]
  · rfl

theorem relab_lt {a b n z : ℕ} (hb : b < n) (hz : z < n) : relab a b z < n := by
  unfold relab; split_ifs <;> assumption

theorem inv_merge (h : Inv G x0 t φ) {a b : ℕ} (ha : a < t.n) (hb : b < t.n) (hab : φ a = φ b) :
    Inv G x0 (merge t a b) φ := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, h.root, h.pos⟩
  · simp only [merge, List.mem_dedup, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨h1, h2, h3⟩ := h.link q hq
    exact ⟨by simp only [relab_sound hab]; exact h1, relab_lt hb h2, relab_lt hb h3⟩
  · simp only [merge, List.mem_dedup, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := h.ar q hq
    exact ⟨by simp only [relab_sound hab]; exact h1, relab_lt hb h2⟩
  · simp only [merge, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hab, ha, hb⟩
    · exact h.fw p hp

theorem findD_sound (h : Inv G x0 t φ) (k : ℕ) {x : ℕ} (hx : x < t.n) :
    φ (findD t k x) = φ x ∧ findD t k x < t.n := by
  induction k generalizing x with
  | zero => exact ⟨rfl, hx⟩
  | succ k ih =>
    simp only [findD]
    split
    · rename_i p hp
      have hm := List.mem_of_find?_eq_some hp
      have hq := List.find?_some hp
      simp only [beq_iff_eq] at hq
      obtain ⟨h1, -, h3⟩ := h.fw p hm
      obtain ⟨h4, h5⟩ := ih h3
      exact ⟨by rw [h4, ← h1, hq], h5⟩
    · exact ⟨rfl, hx⟩

theorem find_sound (h : Inv G x0 t φ) {x : ℕ} (hx : x < t.n) :
    φ (find t x) = φ x ∧ find t x < t.n := findD_sound h _ hx

end Ops


/-! ## Relator scans, actions, saturation -/

inductive Act | link (l : L3) (x y : ℕ) | mrg (a b : ℕ) | ar (x a : ℕ)
  deriving DecidableEq, Repr

def applyAct (t : Tab) : Act → Tab
  | .link l x y => addLink t l x y
  | .mrg a b => if a < b then merge t b a else merge t a b
  | .ar x a => addAr t x a

def scanI (t : Tab) (r : List L3) (x i : ℕ) : Option Act :=
  match r[i]?, walk t (r.take i) x, walk t (invRev (r.drop (i + 1))) x with
  | some l, some p, some q => match step t l p with
    | none => some (.link l p q)
    | some p' => if p' = q then none else some (.mrg p' q)
  | _, _, _ => none

def scan (t : Tab) (r : List L3) (x : ℕ) : Option Act :=
  (List.range r.length).findSome? (scanI t r x)

def arOf (t : Tab) (x : ℕ) : Option ℕ := (t.A.find? (fun p => p.1 == x)).map (·.2)

def scanAt (t : Tab) (x : ℕ) : Option Act :=
  match scan t nodeRel x with
  | some a => some a
  | none => (arOf t x).bind fun a => scan t (List.replicate a .f) x

def dupI (t : Tab) (p : L3 × ℕ × ℕ) : Option Act :=
  match p.1 with
  | .e => match step t .e p.2.1, step t .e p.2.2 with
    | some y, some x => if y ≠ p.2.2 then some (.mrg y p.2.2) else
        if x ≠ p.2.1 then some (.mrg x p.2.1) else none
    | _, _ => none
  | .f => match step t .f p.2.1, step t .fi p.2.2 with
    | some y, some x => if y ≠ p.2.2 then some (.mrg y p.2.2) else
        if x ≠ p.2.1 then some (.mrg x p.2.1) else none
    | _, _ => none
  | .fi => none

def arI (t : Tab) (p : L3 × ℕ × ℕ) : Option Act :=
  if p.1 = .f then
    match arOf t p.2.1, arOf t p.2.2 with
    | some a, none => some (.ar p.2.2 a)
    | none, some b => some (.ar p.2.1 b)
    | _, _ => none
  else none

def nextAct (t : Tab) : Option Act :=
  match (List.range t.n).findSome? (scanAt t) with
  | some a => some a
  | none => match t.L.findSome? (dupI t) with
    | some a => some a
    | none => t.L.findSome? (arI t)

def bad (t : Tab) : Bool :=
  t.A.any (fun p => t.A.any fun q => p.1 == q.1 && p.2 != q.2) ||
  t.L.any (fun p => p.1 == .e && p.2.1 == p.2.2) ||
  t.A.any (fun p => (List.range p.2).any fun k => k != 0 &&
    walk t (List.replicate k .f) p.1 == some p.1)

inductive Res | ok (t : Tab) | imposs | stuck
  deriving Repr

def saturate : ℕ → Tab → Res
  | 0, _ => .stuck
  | k + 1, t => match nextAct t with
    | some a => saturate k (applyAct t a)
    | none => if bad t then .imposs else .ok t

section Sat
variable {D : Type} [Finite D] {G : Hypermap D} {x0 : D} {t : Tab} {φ : ℕ → D}

def ActOK (G : Hypermap D) (t : Tab) (φ : ℕ → D) : Act → Prop
  | .link l x y => perm3 G l (φ x) = φ y ∧ x < t.n ∧ y < t.n
  | .mrg a b => φ a = φ b ∧ a < t.n ∧ b < t.n
  | .ar x a => G.arity (φ x) = a ∧ x < t.n

theorem inv_applyAct (h : Inv G x0 t φ) {a : Act} (ha : ActOK G t φ a) :
    Inv G x0 (applyAct t a) φ := by
  cases a with
  | link l x y => exact inv_addLink h ha.2.1 ha.2.2 ha.1
  | mrg a b =>
    simp only [applyAct]
    split_ifs
    · exact inv_merge h ha.2.2 ha.2.1 ha.1.symm
    · exact inv_merge h ha.2.1 ha.2.2 ha.1
  | ar x a => exact inv_addAr h ha.2 ha.1

theorem rel_split {r : List L3} {z p q : D} (hr : permW G r z = z) {i : ℕ} (hi : i < r.length)
    (hp : permW G (r.take i) z = p) (hq : permW G (r.drop (i + 1)) q = z) :
    perm3 G r[i] p = q := by
  have hr' : r = r.take i ++ r[i] :: r.drop (i + 1) := by simp
  rw [hr', permW_append] at hr
  simp only [permW, hp] at hr
  exact permW_injective G _ (hr.trans hq.symm)

theorem scanI_sound (hp : G.Plain) (h : Inv G x0 t φ) {r : List L3} {x i : ℕ} (hx : x < t.n)
    (hr : permW G r (φ x) = φ x) {a : Act} (hs : scanI t r x i = some a) : ActOK G t φ a := by
  unfold scanI at hs
  split at hs
  · rename_i l p q hl hwp hwq
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
    obtain ⟨h1, h2⟩ := walk_sound hp h hx hwp
    obtain ⟨h3, h4⟩ := walk_invRev hp h hx hwq
    have key := rel_split hr hi h1 h3
    split at hs
    · cases hs; exact ⟨key, h2, h4⟩
    · rename_i p' hp'
      obtain ⟨h5, h6⟩ := step_sound hp h hp'
      split_ifs at hs
      cases hs; exact ⟨h5.symm.trans key, h6, h4⟩
  · cases hs

theorem scan_sound (hp : G.Plain) (h : Inv G x0 t φ) {r : List L3} {x : ℕ} (hx : x < t.n)
    (hr : permW G r (φ x) = φ x) {a : Act} (hs : scan t r x = some a) : ActOK G t φ a := by
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some hs
  exact scanI_sound hp h hx hr hi

theorem arOf_sound (h : Inv G x0 t φ) {x a : ℕ} (hs : arOf t x = some a) :
    G.arity (φ x) = a ∧ x < t.n := by
  obtain ⟨p, hp', rfl⟩ := Option.map_eq_some_iff.mp hs
  have hm := List.mem_of_find?_eq_some hp'
  have hq := List.find?_some hp'
  simp only [beq_iff_eq] at hq
  rw [← hq]; exact h.ar p hm

theorem scanAt_sound (hp : G.Plain) (hc : G.Cubic) (h : Inv G x0 t φ) {x : ℕ} (hx : x < t.n)
    {a : Act} (hs : scanAt t x = some a) : ActOK G t φ a := by
  unfold scanAt at hs
  split at hs
  · rename_i b hb; cases hs; exact scan_sound hp h hx (permW_nodeRel G hp hc _) hb
  · obtain ⟨k, hk, hs'⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨h1, -⟩ := arOf_sound h hk
    refine scan_sound hp h hx ?_ hs'
    rw [permW_face, ← h1]
    exact Function.iterate_minimalPeriod

theorem dupI_sound (hp : G.Plain) (h : Inv G x0 t φ) {p : L3 × ℕ × ℕ} (hm : p ∈ t.L) {a : Act}
    (hs : dupI t p = some a) : ActOK G t φ a := by
  obtain ⟨h1, h2, h3⟩ := h.link p hm
  obtain ⟨l, x, y⟩ := p
  simp only at h1 h2 h3
  cases l with
  | e =>
    simp only [dupI] at hs
    split at hs
    · rename_i y' x' hy hx
      obtain ⟨h4, h5⟩ := step_sound hp h hy
      obtain ⟨h6, h7⟩ := step_sound hp h hx
      simp only [perm3] at h1 h4 h6
      split_ifs at hs <;> cases hs
      · exact ⟨h4.symm.trans h1, h5, h3⟩
      · refine ⟨?_, h7, h2⟩
        rw [← h6, ← h1, hp.edge_edge]
    · cases hs
  | f =>
    simp only [dupI] at hs
    split at hs
    · rename_i y' x' hy hx
      obtain ⟨h4, h5⟩ := step_sound hp h hy
      obtain ⟨h6, h7⟩ := step_sound hp h hx
      simp only [perm3] at h1 h4 h6
      split_ifs at hs <;> cases hs
      · exact ⟨h4.symm.trans h1, h5, h3⟩
      · refine ⟨?_, h7, h2⟩
        rw [← h6, ← h1, Equiv.symm_apply_apply]
    · cases hs
  | fi => simp [dupI] at hs

theorem arI_sound (h : Inv G x0 t φ) {p : L3 × ℕ × ℕ} (hm : p ∈ t.L) {a : Act}
    (hs : arI t p = some a) : ActOK G t φ a := by
  obtain ⟨h1, h2, h3⟩ := h.link p hm
  unfold arI at hs
  split_ifs at hs with hf
  rw [hf] at h1
  simp only [perm3] at h1
  split at hs
  · rename_i b hb _; cases hs
    obtain ⟨h4, -⟩ := arOf_sound h hb
    exact ⟨by rw [← h1, G.arity_face, h4], h3⟩
  · rename_i b _ hb; cases hs
    obtain ⟨h4, -⟩ := arOf_sound h hb
    exact ⟨by rw [← G.arity_face, h1, h4], h2⟩
  · cases hs

theorem nextAct_sound (hp : G.Plain) (hc : G.Cubic) (h : Inv G x0 t φ) {a : Act}
    (hs : nextAct t = some a) : ActOK G t φ a := by
  unfold nextAct at hs
  split at hs
  · rename_i b hb; cases hs
    obtain ⟨x, hx, hx'⟩ := List.exists_of_findSome?_eq_some hb
    exact scanAt_sound hp hc h (List.mem_range.mp hx) hx'
  · split at hs
    · rename_i b hb; cases hs
      obtain ⟨q, hq, hq'⟩ := List.exists_of_findSome?_eq_some hb
      exact dupI_sound hp h hq hq'
    · obtain ⟨q, hq, hq'⟩ := List.exists_of_findSome?_eq_some hs
      exact arI_sound h hq hq'

theorem bad_sound (hp : G.Plain) (h : Inv G x0 t φ) (hb : bad t = true) : False := by
  simp only [bad, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at hb
  rcases hb with (⟨p, hp1, q, hq1, he, hne⟩ | ⟨p, hp1, he, hxx⟩) | ⟨p, hp1, k, hk, hk0, hw⟩
  · exact hne ((h.ar p hp1).1.symm.trans (he ▸ (h.ar q hq1).1))
  · obtain ⟨h1, -⟩ := h.link p hp1
    rw [he, hxx] at h1
    exact hp.edge_ne _ h1
  · obtain ⟨h1, h2⟩ := h.ar p hp1
    obtain ⟨h3, -⟩ := walk_sound hp h h2 hw
    rw [permW_face] at h3
    have := Function.IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hk0) h3
    have hk' := List.mem_range.mp hk
    unfold Hypermap.arity at h1
    omega

/-- Outcome of a builder step, given that the input is sound. -/
def Good (G : Hypermap D) (x0 : D) : Res → Prop
  | .ok t => Sound G x0 t
  | .imposs => False
  | .stuck => True

theorem saturate_sound (hp : G.Plain) (hc : G.Cubic) (k : ℕ) (h : Inv G x0 t φ) :
    Good G x0 (saturate k t) := by
  induction k generalizing t with
  | zero => trivial
  | succ k ih =>
    simp only [saturate]
    split
    · rename_i a ha; exact ih (inv_applyAct h (nextAct_sound hp hc h ha))
    · split_ifs with hb
      · exact bad_sound hp h hb
      · exact ⟨φ, h⟩

end Sat


/-! ## Builder: defining darts and closing wheels -/

def Res.bind (r : Res) (k : Tab → Res) : Res :=
  match r with
  | .ok t => k t
  | .imposs => .imposs
  | .stuck => .stuck

def defineAt (t : Tab) (l : L3) (x : ℕ) : Res :=
  let y := find t x
  if y < t.n then
    match step t l y with
    | some _ => .ok t
    | none => .ok (fresh t l y).1
  else .stuck

def ensureN (fuel : ℕ) (w : List L3) (x : ℕ) : ℕ → Tab → Res
  | 0, t => .ok t
  | j + 1, t => (ensureN fuel w x j t).bind fun t =>
      match walk t (w.take j) (find t x) with
      | some y => (defineAt t (w.getD j .e) y).bind (saturate fuel)
      | none => .stuck

/-- Make the walk `w` from (the current name of) `x` defined, saturating after each new dart. -/
def ensure (fuel : ℕ) (t : Tab) (w : List L3) (x : ℕ) : Res := ensureN fuel w x w.length t

def initTab : Tab := ⟨1, [], [], []⟩

/-- Give the face of `x` arity `d` (the hypothesis of a branch), then build its wheel: the face
cycle, every edge out of it, and the triangles on both sides of each edge. -/
def closeW (fuel : ℕ) (t : Tab) (x d : ℕ) : Res :=
  (List.range d).foldl (fun r k => r.bind fun t => ensure fuel t (List.replicate k .f ++ [.e, .fi, .e]) x)
    (((saturate fuel (addAr t (find t x) d)).bind fun t => ensure fuel t (List.replicate d .f) x))

section Build
variable {D : Type} [Finite D] {G : Hypermap D} {x0 : D}

theorem good_bind {r : Res} {k : Tab → Res} (hr : Good G x0 r)
    (hk : ∀ t, Sound G x0 t → Good G x0 (k t)) : Good G x0 (r.bind k) := by
  cases r with
  | ok t => exact hk t hr
  | imposs => exact hr.elim
  | stuck => trivial

theorem defineAt_sound (hp : G.Plain) {t : Tab} (ht : Sound G x0 t) (l : L3) (x : ℕ) :
    Good G x0 (defineAt t l x) := by
  obtain ⟨φ, h⟩ := ht
  unfold defineAt
  simp only
  split_ifs with hy
  · split
    · exact ⟨φ, h⟩
    · exact ⟨_, inv_fresh h hy⟩
  · trivial

theorem ensureN_sound (hp : G.Plain) (hc : G.Cubic) (fuel : ℕ) (w : List L3) (x : ℕ) (j : ℕ) :
    ∀ t, Sound G x0 t → Good G x0 (ensureN fuel w x j t) := by
  induction j with
  | zero => intro t ht; exact ht
  | succ j ih =>
    intro t ht
    simp only [ensureN]
    refine good_bind (ih t ht) fun t ht => ?_
    split
    · refine good_bind (defineAt_sound hp ht _ _) fun t ht => ?_
      obtain ⟨φ, h⟩ := ht
      exact saturate_sound hp hc fuel h
    · trivial

theorem ensure_sound (hp : G.Plain) (hc : G.Cubic) (fuel : ℕ) {t : Tab} (ht : Sound G x0 t)
    (w : List L3) (x : ℕ) : Good G x0 (ensure fuel t w x) :=
  ensureN_sound hp hc fuel w x _ t ht

theorem good_foldl {α : Type} (l : List α) {f : α → Tab → Res} (hf : ∀ a t, Sound G x0 t → Good G x0 (f a t))
    {r : Res} (hr : Good G x0 r) : Good G x0 (l.foldl (fun r a => r.bind (f a)) r) := by
  induction l generalizing r with
  | nil => exact hr
  | cons a l ih => exact ih (good_bind hr (hf a))

/-- Closing a wheel is sound when the face of `x` really has arity `d`. -/
theorem closeW_sound (hp : G.Plain) (hc : G.Cubic) (fuel : ℕ) {t : Tab} {φ : ℕ → D}
    (h : Inv G x0 t φ) {x d : ℕ} (hx : x < t.n) (hd : G.arity (φ x) = d) :
    Good G x0 (closeW fuel t x d) := by
  unfold closeW
  refine good_foldl _ (fun k t ht => ensure_sound hp hc fuel ht _ _) ?_
  refine good_bind ?_ fun t ht => ensure_sound hp hc fuel ht _ _
  obtain ⟨h1, h2⟩ := find_sound h hx
  exact saturate_sound hp hc fuel (inv_addAr h h2 (by rw [h1, hd]))

theorem initTab_inv : Inv G x0 initTab (fun _ => x0) :=
  ⟨by simp [initTab], by simp [initTab], by simp [initTab], rfl, by simp [initTab]⟩

end Build

end FourColor.WinnMayer.Heesch.Dis
