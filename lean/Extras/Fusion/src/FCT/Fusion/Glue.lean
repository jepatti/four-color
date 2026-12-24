import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Gluing two rings along a vertex

Chains outside a ring are described by a relation `r` on its positions `0, …, n-1` that does not cross itself. If two rings share a vertex `v`
and its two neighbors, the chains of both together give such a relation on the ring with `v` removed. -/

namespace FCT.Fusion

/-- An equivalence that does not cross itself on `0, …, n-1` (as points of a circle). -/
structure NC (n : ℕ) (r : ℕ → ℕ → Prop) : Prop where
  refl : ∀ a, r a a
  symm : ∀ {a b}, r a b → r b a
  trans : ∀ {a b c}, r a b → r b c → r a c
  nc : ∀ {a b c d}, a ≤ b → b ≤ c → c ≤ d → d < n → r a c → r b d → r a b

section glue
variable (c d : ℕ → ℕ → Prop) (R l : ℕ)

/-! The first ring is `v b … a` (positions `0, 1, …, R`), the second `v a … b` (positions `0, 1, …, l`). -/

def Jab : Prop := c 1 R ∨ d 1 l ∨ (c 0 R ∧ d 0 l) ∨ (d 0 1 ∧ c 0 1)
def Jav : Prop := c 0 R ∨ d 0 1 ∨ (c 1 R ∧ d 0 l) ∨ (d 1 l ∧ c 0 1)
def Jbv : Prop := c 0 1 ∨ d 0 l ∨ (c 1 R ∧ d 0 1) ∨ (d 1 l ∧ c 0 R)

/-- Position `p` of the glued ring `b … a α` is joined to `a`, `b`, `v`. -/
def Ja (p : ℕ) : Prop :=
  if p < R then c (p + 1) R ∨ (c 1 (p + 1) ∧ Jab c d R l) ∨ (c 0 (p + 1) ∧ Jav c d R l)
  else d 1 (p - R + 2) ∨ (d (p - R + 2) l ∧ Jab c d R l) ∨ (d 0 (p - R + 2) ∧ Jav c d R l)
def Jb (p : ℕ) : Prop :=
  if p < R then c 1 (p + 1) ∨ (c (p + 1) R ∧ Jab c d R l) ∨ (c 0 (p + 1) ∧ Jbv c d R l)
  else d (p - R + 2) l ∨ (d 1 (p - R + 2) ∧ Jab c d R l) ∨ (d 0 (p - R + 2) ∧ Jbv c d R l)
def Jv (p : ℕ) : Prop :=
  if p < R then c 0 (p + 1) ∨ (c (p + 1) R ∧ Jav c d R l) ∨ (c 1 (p + 1) ∧ Jbv c d R l)
  else d 0 (p - R + 2) ∨ (d 1 (p - R + 2) ∧ Jav c d R l) ∨ (d (p - R + 2) l ∧ Jbv c d R l)

/-- The chains of both rings together. -/
def jr (p q : ℕ) : Prop :=
  (p < R ∧ q < R ∧ c (p + 1) (q + 1)) ∨ (R ≤ p ∧ R ≤ q ∧ d (p - R + 2) (q - R + 2)) ∨
    (Ja c d R l p ∧ Ja c d R l q) ∨ (Jb c d R l p ∧ Jb c d R l q) ∨ (Jv c d R l p ∧ Jv c d R l q)

variable {c d R l}

theorem jr_refl (hc : NC (R + 1) c) (hd : NC (l + 1) d) (p : ℕ) : jr c d R l p p := by
  rcases lt_or_ge p R with h | h
  exacts [.inl ⟨h, h, hc.refl _⟩, .inr (.inl ⟨h, h, hd.refl _⟩)]

theorem jr_symm (hc : NC (R + 1) c) (hd : NC (l + 1) d) {p q : ℕ} (h : jr c d R l p q) : jr c d R l q p := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h | h | h
  exacts [.inl ⟨h2, h1, hc.symm h3⟩, .inr (.inl ⟨h2, h1, hd.symm h3⟩), .inr (.inr (.inl h.symm)), .inr (.inr (.inr (.inl h.symm))), .inr (.inr (.inr (.inr h.symm)))]

set_option maxHeartbeats 1000000 in
theorem jr_trans (hc : NC (R + 1) c) (hd : NC (l + 1) d) {p q s : ℕ} (h : jr c d R l p q) (h' : jr c d R l q s) : jr c d R l p s := by
  obtain ⟨r1, s1, t1, -⟩ := hc
  obtain ⟨r2, s2, t2, -⟩ := hd
  unfold jr Ja Jb Jv Jab Jav Jbv at *
  rcases lt_or_ge p R with hp | hp <;> rcases lt_or_ge q R with hq | hq <;> rcases lt_or_ge s R with hs | hs <;>
    simp only [hp, hq, hs, not_lt.2, not_le.2, ite_true, ite_false, true_and, false_and, false_or, and_false] at h h' ⊢ <;> grind

/-- One point on the first ring, three on the second. -/
theorem nc13 (hc : NC (R + 1) c) (hd : NC (l + 1) d) {x y z w : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ R) (h3 : 1 ≤ y) (h4 : y ≤ z) (h5 : z ≤ w) (h6 : w ≤ l)
    {jab jav jbv : Prop} (e1 : jab ↔ (c 1 R ∨ d 1 l ∨ (c 0 R ∧ d 0 l) ∨ (d 0 1 ∧ c 0 1)))
    (e2 : jav ↔ (c 0 R ∨ d 0 1 ∨ (c 1 R ∧ d 0 l) ∨ (d 1 l ∧ c 0 1))) (e3 : jbv ↔ (c 0 1 ∨ d 0 l ∨ (c 1 R ∧ d 0 1) ∨ (d 1 l ∧ c 0 R)))
    {pa pb pv : Prop} (p1 : pa ↔ (c x R ∨ (c 1 x ∧ jab) ∨ (c 0 x ∧ jav))) (p2 : pb ↔ (c 1 x ∨ (c x R ∧ jab) ∨ (c 0 x ∧ jbv)))
    (p3 : pv ↔ (c 0 x ∨ (c x R ∧ jav) ∨ (c 1 x ∧ jbv)))
    {qa qb qv : Prop} (q1 : qa ↔ (d 1 y ∨ (d y l ∧ jab) ∨ (d 0 y ∧ jav))) (q2 : qb ↔ (d y l ∨ (d 1 y ∧ jab) ∨ (d 0 y ∧ jbv)))
    (q3 : qv ↔ (d 0 y ∨ (d 1 y ∧ jav) ∨ (d y l ∧ jbv)))
    {sa sb sv : Prop} (s1 : sa ↔ (d 1 z ∨ (d z l ∧ jab) ∨ (d 0 z ∧ jav))) (s2 : sb ↔ (d z l ∨ (d 1 z ∧ jab) ∨ (d 0 z ∧ jbv)))
    (s3 : sv ↔ (d 0 z ∨ (d 1 z ∧ jav) ∨ (d z l ∧ jbv)))
    {ta tb tv : Prop} (t1 : ta ↔ (d 1 w ∨ (d w l ∧ jab) ∨ (d 0 w ∧ jav))) (t2 : tb ↔ (d w l ∨ (d 1 w ∧ jab) ∨ (d 0 w ∧ jbv)))
    (t3 : tv ↔ (d 0 w ∨ (d 1 w ∧ jav) ∨ (d w l ∧ jbv)))
    (h : (pa ∧ sa) ∨ (pb ∧ sb) ∨ (pv ∧ sv)) (h' : d y w ∨ (qa ∧ ta) ∨ (qb ∧ tb) ∨ (qv ∧ tv)) : (pa ∧ qa) ∨ (pb ∧ qb) ∨ (pv ∧ qv) := by
  obtain ⟨r1, s1, t1, n1⟩ := hc
  obtain ⟨r2, s2, t2, n2⟩ := hd
  rcases h' with h' | h' | h' | h' <;> rcases h with h | h | h <;> grind

/-- All points on the second ring. -/
theorem nc04 (hc : NC (R + 1) c) (hd : NC (l + 1) d) {x y z w : ℕ} (h3 : 1 ≤ x) (h4 : x ≤ y) (h5 : y ≤ z) (h6 : z ≤ w) (h7 : w ≤ l) (_hR : 2 ≤ R)
    {jab jav jbv : Prop} (e1 : jab ↔ (c 1 R ∨ d 1 l ∨ (c 0 R ∧ d 0 l) ∨ (d 0 1 ∧ c 0 1)))
    (e2 : jav ↔ (c 0 R ∨ d 0 1 ∨ (c 1 R ∧ d 0 l) ∨ (d 1 l ∧ c 0 1))) (e3 : jbv ↔ (c 0 1 ∨ d 0 l ∨ (c 1 R ∧ d 0 1) ∨ (d 1 l ∧ c 0 R)))
    {pa pb pv : Prop} (p1 : pa ↔ (d 1 x ∨ (d x l ∧ jab) ∨ (d 0 x ∧ jav))) (p2 : pb ↔ (d x l ∨ (d 1 x ∧ jab) ∨ (d 0 x ∧ jbv)))
    (p3 : pv ↔ (d 0 x ∨ (d 1 x ∧ jav) ∨ (d x l ∧ jbv)))
    {qa qb qv : Prop} (q1 : qa ↔ (d 1 y ∨ (d y l ∧ jab) ∨ (d 0 y ∧ jav))) (q2 : qb ↔ (d y l ∨ (d 1 y ∧ jab) ∨ (d 0 y ∧ jbv)))
    (q3 : qv ↔ (d 0 y ∨ (d 1 y ∧ jav) ∨ (d y l ∧ jbv)))
    {sa sb sv : Prop} (s1 : sa ↔ (d 1 z ∨ (d z l ∧ jab) ∨ (d 0 z ∧ jav))) (s2 : sb ↔ (d z l ∨ (d 1 z ∧ jab) ∨ (d 0 z ∧ jbv)))
    (s3 : sv ↔ (d 0 z ∨ (d 1 z ∧ jav) ∨ (d z l ∧ jbv)))
    {ta tb tv : Prop} (t1 : ta ↔ (d 1 w ∨ (d w l ∧ jab) ∨ (d 0 w ∧ jav))) (t2 : tb ↔ (d w l ∨ (d 1 w ∧ jab) ∨ (d 0 w ∧ jbv)))
    (t3 : tv ↔ (d 0 w ∨ (d 1 w ∧ jav) ∨ (d w l ∧ jbv)))
    (h : d x z ∨ (pa ∧ sa) ∨ (pb ∧ sb) ∨ (pv ∧ sv)) (h' : d y w ∨ (qa ∧ ta) ∨ (qb ∧ tb) ∨ (qv ∧ tv)) : d x y ∨ (pa ∧ qa) ∨ (pb ∧ qb) ∨ (pv ∧ qv) := by
  obtain ⟨r1, s1, t1, n1⟩ := hc
  obtain ⟨r2, s2, t2, n2⟩ := hd
  rcases h' with h' | h' | h' | h' <;> rcases h with h | h | h | h <;> grind

set_option maxHeartbeats 2000000 in
theorem jr_nc (hR : 2 ≤ R) (hl : 2 ≤ l) (hc : NC (R + 1) c) (hd : NC (l + 1) d) {p q s t : ℕ} (h1 : p ≤ q) (h2 : q ≤ s) (h3 : s ≤ t) (h4 : t < R + l - 2)
    (h : jr c d R l p s) (h' : jr c d R l q t) : jr c d R l p q := by
  obtain ⟨r1, s1, t1, n1⟩ := hc
  obtain ⟨r2, s2, t2, n2⟩ := hd
  unfold jr Ja Jb Jv Jab Jav Jbv at *
  rcases lt_or_ge p R with hp | hp <;> rcases lt_or_ge q R with hq | hq <;> rcases lt_or_ge s R with hs | hs <;> rcases lt_or_ge t R with ht | ht <;>
    first
    | (exfalso; omega)
    | skip
  all_goals simp only [hp, hq, hs, ht, not_lt.2, not_le.2, ite_true, ite_false, true_and, false_and, false_or, and_false] at h h' ⊢
  · grind
  · grind
  · grind
  · exact nc13 ⟨r1, s1, t1, n1⟩ ⟨r2, s2, t2, n2⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl
      Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl h h'
  · exact nc04 ⟨r1, s1, t1, n1⟩ ⟨r2, s2, t2, n2⟩ (by omega) (by omega) (by omega) (by omega) (by omega) hR Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl
      Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl h h'

theorem jr_NC (hR : 2 ≤ R) (hl : 2 ≤ l) (hc : NC (R + 1) c) (hd : NC (l + 1) d) : NC (R + l - 2) (jr c d R l) :=
  ⟨jr_refl hc hd, jr_symm hc hd, jr_trans hc hd, jr_nc hR hl hc hd⟩

end glue
end FCT.Fusion
