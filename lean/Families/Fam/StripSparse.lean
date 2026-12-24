module

public import Fam.StripSpec
public import Fam.HubPath

@[expose] public section

/-!
# The contraction of a family is legal for every size

A `Cut` of a piece says which edges are contracted: from the run pentagon `p s` on, every second one is joined to the hub and to
its ring face `r (s+1)`, up to the last one, and a fixed list of edges inside the piece is added. `Cut.ok` checks once that this is
legal, and `sparse` proves it for every length of the run (of the right parity).
-/

namespace Fam

open FCT.Dred (Conf)
open FCT FCT.Dred.Conf

/-- the contracted edges: the first run pentagon `s`, and the darts of the piece (both darts of each edge) with a rank that goes down along
every way through contracted edges -/
structure Cut where
  s : ℕ
  xs : List (ℕ × ℕ)
deriving DecidableEq

namespace Piece

variable (P : Piece) (X : Cut)

/-- the code of the face across the edge -/
def o0 (y : ℕ) : ℕ :=
  if P.e0 y < P.B then P.f0 (P.e0 y) else if y = P.a1 then P.l + 8 else if y = P.a5 then P.l + 5 else if y = P.a0 then P.l + 9 else P.l + 6

/-- one step along the face of `w` inside the piece does not lead to `z` -/
def off (w z : ℕ) : Bool := decide (P.B ≤ P.e0 w ∨ niS (P.e0 w) ≠ z)

def xL : List (ℕ × ℕ) := (P.a6, 4) :: (P.a0, 3) :: (if X.s = 0 then [(P.a1, 2), (P.a5, 1)] else []) ++ X.xs

/-- kernel faces -/
def ker (c : ℕ) : Bool := decide (P.l + 6 ≤ c)

/-- on one side, and on the other side, of the edge `q` of the hub the next face round the hub is a ring face -/
def sideX (q : ℕ) : Bool := decide (P.e0 (nS q) < P.B ∧ P.f0 (nS (P.e0 (nS q))) ≤ P.l + 5)
def sideY (q : ℕ) : Bool := decide (P.e0 (nS (nS (P.e0 q))) < P.B ∧ P.o0 (niS (P.e0 (nS (nS (P.e0 q))))) ≤ P.l + 5)

def way1 (c : ℕ) : Bool := (List.range P.B).any fun q => decide (P.f0 q = P.l + 9) && decide (P.o0 q = c)
def way2 (c : ℕ) : Bool := (List.range P.B).any fun q => decide (P.f0 q = P.l + 9) && P.ker (P.o0 q) &&
  (List.range P.B).any fun r => decide (P.f0 r = P.o0 q) && decide (P.o0 r = c)
def way3 (c : ℕ) : Bool := (List.range P.B).any fun q => decide (P.f0 q = P.l + 9) && P.ker (P.o0 q) && decide (P.e0 q < P.B) &&
  (List.range P.B).any fun r => decide (P.f0 r = P.o0 q) && P.ker (P.o0 r) && decide (P.e0 r < P.B) &&
    (List.range P.B).any fun s => decide (P.f0 s = P.o0 r) && decide (P.o0 s = c) && decide (P.e0 s < P.B) &&
      (P.off (nS r) (nS q) || P.off (nS s) (nS r) || P.sideX q) &&
      (P.off (nS (P.e0 q)) (nS (P.e0 r)) || P.off (nS (P.e0 r)) (nS (P.e0 s)) || P.sideY q)

/-- number of kernel faces on a short way to the hub, 3 if none shorter -/
def far (c : ℕ) : ℕ := if c = P.l + 9 then 0 else if P.way1 c then 1 else if P.way2 c then 2 else 3

/-- a short chain of kernel faces between two faces of the piece -/
def nearB (c d : ℕ) : Bool := (List.range P.B).any fun p => decide (P.o0 p = c) && P.ker (P.f0 p) && (decide (P.f0 p = d) ||
  (List.range P.B).any fun q => decide (P.f0 q = P.f0 p) && (decide (P.o0 q = d) || (P.ker (P.o0 q) &&
    (List.range P.B).any fun r => decide (P.f0 r = P.o0 q) && (decide (P.o0 r = d) || (P.ker (P.o0 r) &&
      (List.range P.B).any fun s => decide (P.f0 s = P.o0 r) && decide (P.o0 s = d))))))

/-- the ways of four contracted edges inside the piece -/
def apexB : Bool :=
  let L := (P.a6 :: P.a0 :: X.xs.map (·.1))
  let nx := fun u v => decide (P.o0 u = P.f0 v ∧ v ≠ P.e0 u)
  let viol := fun u v => decide (P.e0 (nS v) ≠ nS v) && P.off (nS v) (nS u)
  L.all fun u0 => L.all fun u1 => !nx u0 u1 || L.all fun u2 => !nx u1 u2 || L.all fun u3 => !nx u2 u3 ||
    (viol u0 u1 || viol u1 u2 || viol u2 u3 ||
      (let w := nS u0; decide (P.e0 w < P.B ∧ P.e0 w ≠ w) && decide (P.e0 (niS (P.e0 w)) ≠ niS (P.e0 w)) && P.off (niS (P.e0 w)) (nS u3)))

def okX : Bool :=
  (X.xs.all fun (y, r) => decide (y < P.B ∧ P.e0 y < P.B ∧ P.e0 y ≠ y ∧ P.f0 y ≠ 1 ∧ P.f0 y ≠ P.l + 5 ∧ P.f0 y ≠ P.l + 6 ∧ P.f0 y ≠ P.l + 8 ∧
      1 ≤ r ∧ r ≤ 4 ∧ (P.f0 y = P.l + 9 → r ≤ 2) ∧ (P.o0 y = P.l + 9 → 3 ≤ r)) &&
    X.xs.any (fun z => decide (z.1 = P.e0 y)) &&
    X.xs.all (fun (z, r') => !decide (P.f0 z = P.o0 y ∧ z ≠ P.e0 y) || decide (r' < r)) &&
    (decide (P.far (P.f0 y) < 3) || (P.way3 (P.f0 y) &&
      X.xs.all fun (z, _) => decide (P.far (P.f0 z) < 3) || decide (P.f0 z = P.f0 y) || P.nearB (P.f0 y) (P.f0 z)))) &&
  ((P.xL X).all fun (y, _) => (P.xL X).all fun (z, _) => decide (z ≠ nS y)) &&
  decide (X.s = 0 → P.e0 (nS P.a5) ≠ nS P.a5 ∧ P.off (nS P.a5) (nS P.a1) = true) && P.apexB X

variable {P X}

/-- what `okX` says -/
structure OkX (P : Piece) (X : Cut) : Prop where
  xs : ∀ y r, (y, r) ∈ X.xs → (y < P.B ∧ P.e0 y < P.B ∧ P.e0 y ≠ y ∧ P.f0 y ≠ 1 ∧ P.f0 y ≠ P.l + 5 ∧ P.f0 y ≠ P.l + 6 ∧ P.f0 y ≠ P.l + 8 ∧
      1 ≤ r ∧ r ≤ 4 ∧ (P.f0 y = P.l + 9 → r ≤ 2) ∧ (P.o0 y = P.l + 9 → 3 ≤ r)) ∧ (∃ r', (P.e0 y, r') ∈ X.xs) ∧
    (∀ z r', (z, r') ∈ X.xs → P.f0 z = P.o0 y → z ≠ P.e0 y → r' < r) ∧
    (P.far (P.f0 y) < 3 ∨ P.way3 (P.f0 y) = true ∧ ∀ z r', (z, r') ∈ X.xs → P.far (P.f0 z) < 3 ∨ P.f0 z = P.f0 y ∨ P.nearB (P.f0 y) (P.f0 z) = true)
  node : ∀ y ∈ P.xL X, ∀ z ∈ P.xL X, z.1 ≠ nS y.1
  start : X.s = 0 → P.e0 (nS P.a5) ≠ nS P.a5 ∧ P.off (nS P.a5) (nS P.a1) = true
  apex : P.apexB X = true

theorem okX_of (h : P.okX X = true) : OkX P X := by
  simp only [okX, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun y r hy => ?_, fun y hy z hz => h2 y hy z hz, h3, h4⟩
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1 _ hy
  refine ⟨a1, ?_, fun z r' hz e1 e2 => ?_, ?_⟩
  · simp only [List.any_eq_true, decide_eq_true_eq] at a2
    obtain ⟨⟨z, r'⟩, hz, e⟩ := a2
    exact ⟨r', by rw [← e]; exact hz⟩
  · have := a3 _ hz
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at this
    exact this.resolve_left fun h => h ⟨e1, e2⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a4
    refine a4.imp_right fun h => ⟨h.1, fun z r' hz => ?_⟩
    have := h.2 _ hz
    simp only [or_assoc] at this
    exact this

/-! ### The contracted darts of a member -/

/-- the darts of the two contracted edges at the run pentagon `p s`: from its ring face to it and on to the hub, and back -/
def leg (P : Piece) (n s : ℕ) : ℕ → ℕ
  | 0 => if s = n then P.a6 else P.u s 5
  | 1 => if s = n then P.a0 else P.u s 1
  | 2 => if s = 0 then P.a1 else P.u (s - 1) 0
  | _ => if s = 0 then P.a5 else P.u (s - 1) 6

/-- the labels of the faces of these darts -/
def legF (P : Piece) (n s : ℕ) : ℕ → ℕ
  | 0 => P.a + s
  | 2 => P.k n
  | _ => P.p0 n + s

/-- the run pentagons whose edges are contracted -/
def Leg (X : Cut) (n s : ℕ) : Prop := X.s ≤ s ∧ s ≤ n ∧ s % 2 = X.s % 2

/-- the contracted darts -/
def In (P : Piece) (X : Cut) (n y : ℕ) : Prop := (∃ s i, Leg X n s ∧ i < 4 ∧ y = P.leg n s i) ∨ ∃ r, (y, r) ∈ X.xs

section
variable (hP : P.Ok) {n : ℕ} (hn : 1 ≤ n)
include hP hn

theorem leg_facts {s i : ℕ} (hs : s ≤ n) (hi : i < 4) :
    P.leg n s i < P.B + 9 * n ∧ P.fS n (P.leg n s i) = P.legF n s i ∧ P.eS n (P.leg n s i) = P.leg n s (3 - i) ∧
      P.eS n (P.leg n s i) ≠ P.leg n s i := by
  have a0 := hP.a0_lt; have a1 := hP.a1_lt; have a5 := hP.a5_lt; have a6 := hP.a6_lt
  have code : ∀ y < P.B, ∀ c, P.e0 y ≥ P.B → (P.e0 y = P.B + 1 → c = P.l + 9) → (P.e0 y = P.B + 5 → c = P.l + 8) →
      (P.e0 y = P.B + 9 → c = P.l + 6) → (P.e0 y = P.B + 15 → c = 1) → P.f0 y = c := by
    intro y hy c h h1 h2 h3 h4
    rcases hP.edge y hy with ⟨h', -⟩ | ⟨e, -, e'⟩ | ⟨e, -, e'⟩ | ⟨e, -, e'⟩ | ⟨e, -, e'⟩
    · omega
    · rw [e', h1 e]
    · rw [e', h2 e]
    · rw [e', h3 e]
    · rw [e', h4 e]
  have f1 : P.fS n P.a1 = P.k n := by rw [fS_b n a1, code _ a1 (P.l + 9) (by have := hP.e_a1; omega) (fun _ => rfl) (by have := hP.e_a1; omega) (by have := hP.e_a1; omega) (by have := hP.e_a1; omega), lab_hub]
  have f5 : P.fS n P.a5 = P.p0 n := by rw [fS_b n a5, code _ a5 (P.l + 8) (by have := hP.e_a5; omega) (by have := hP.e_a5; omega) (fun _ => rfl) (by have := hP.e_a5; omega) (by have := hP.e_a5; omega), lab_p0]
  have f0 : P.fS n P.a0 = P.p0 n + n := by rw [fS_b n a0, code _ a0 (P.l + 6) (by have := hP.e_a0; omega) (by have := hP.e_a0; omega) (by have := hP.e_a0; omega) (fun _ => rfl) (by have := hP.e_a0; omega), lab_pn]
  have f6 : P.fS n P.a6 = P.a + n := by rw [fS_b n a6, code _ a6 1 (by have := hP.e_a6; omega) (by have := hP.e_a6; omega) (by have := hP.e_a6; omega) (by have := hP.e_a6; omega) (fun _ => rfl), lab_rn]
  have ne : ∀ {y t j}, y < P.B → P.u t j ≠ y := fun h => by unfold u; omega
  interval_cases i <;> simp only [leg, legF, Nat.sub_zero, Nat.reduceSub]
  · by_cases h : s = n
    · subst h
      rw [ite_eq_left rfl, ite_eq_right (by omega), e_a6 hP hn]
      exact ⟨by omega, f6, rfl, ne a6⟩
    · rw [ite_eq_right h, fS_u n (by decide), eS_u n (by decide)]
      refine ⟨u_lt (by omega) (by decide), rfl, rfl, ?_⟩
      simp only [unitE]; split_ifs
      · exact (ne a5).symm
      · unfold u; omega
  · by_cases h : s = n
    · subst h
      rw [ite_eq_left rfl, ite_eq_right (by omega), e_a0 hP hn]
      exact ⟨by omega, f0, rfl, ne a0⟩
    · rw [ite_eq_right h, fS_u n (by decide), eS_u n (by decide)]
      refine ⟨u_lt (by omega) (by decide), rfl, rfl, ?_⟩
      simp only [unitE]; split_ifs
      · exact (ne a1).symm
      · unfold u; omega
  · by_cases h : s = 0
    · subst h
      rw [ite_eq_left rfl, ite_eq_right (by omega), e_a1 hP hn]
      exact ⟨by omega, f1, rfl, ne a1⟩
    · rw [ite_eq_right h, fS_u n (by decide), eS_u n (by decide)]
      refine ⟨u_lt (by omega) (by decide), rfl, ?_, ?_⟩
      · simp only [unitE]; split_ifs <;> first | omega | rfl | (congr 1; omega)
      · simp only [unitE]; split_ifs
        · exact (ne a0).symm
        · unfold u; omega
  · by_cases h : s = 0
    · subst h
      rw [ite_eq_left rfl, ite_eq_right (by omega), e_a5 hP hn]
      exact ⟨by omega, f5, rfl, ne a5⟩
    · rw [ite_eq_right h, fS_u n (by decide), eS_u n (by decide)]
      refine ⟨u_lt (by omega) (by decide), by simp only [unitF]; omega, ?_, ?_⟩
      · simp only [unitE]; split_ifs <;> first | omega | rfl | (congr 1; omega)
      · simp only [unitE]; split_ifs
        · exact (ne a6).symm
        · unfold u; omega

end

end Piece

end Fam
