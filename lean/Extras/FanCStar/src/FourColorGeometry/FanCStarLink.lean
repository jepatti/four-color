import FourColorGeometry.FanCStarOpen
import FourColorGeometry.FanCStarAuto

/-!
# The n−4 fan: closed walks of the automaton lie in the open set

`SW q κ fl q'`: a walk of the automaton reading the edge colors `κ` (each moves the current vertex
color), using the seam transition exactly where `fl` says.  `link`: a closed walk whose seam is at
edge `2` reads a trace of `Wc (fan4Seq n)`.  The walk is cut into the hub part
(`E2 → E3 → E4 → B`, one 2-extension), the first five (`B → C → M`) and the remaining fives
(`claimC`, by induction: each `M → M` step is one 2-extension, `M → E1 → E2` is the Pentagon).
-/

namespace FourColor
namespace FanCStar

open Color Stromquist

def SW : St → List Color → List Bool → St → Prop
  | q, [], [], q' => q = q'
  | q, d :: ds, b :: bs, q' => ∃ q1, (q1, b) ∈ vstep q (vcol q + d) ∧ SW q1 ds bs q'
  | _, _, _, _ => False

/-- Plain walk (no seam). -/
def PW : St → List Color → St → Prop
  | q, [], q' => q = q'
  | q, d :: ds, q' => ∃ q1, (q1, false) ∈ vstep q (vcol q + d) ∧ PW q1 ds q'

theorem SW_PW : ∀ (q q' : St) (t : List Color), SW q t (List.replicate t.length false) q' → PW q t q'
  | q, q', [], h => h
  | q, q', d :: t, ⟨q1, h1, h2⟩ => ⟨q1, h1, SW_PW q1 q' t h2⟩

/-- Every transition, by the shape of the source state. -/
theorem vstep_shape {q q' : St} {x : Color} {b : Bool} (h : (q', b) ∈ vstep q x) :
    (∃ u0, q = .B u0 ∧ q' = .C u0 x ∧ b = false) ∨
    (∃ u0 u1 g, q = .C u0 u1 ∧ q' = .M g x ∧ b = false) ∨
    (∃ g u g2, q = .M g u ∧ q' = .M g2 x ∧ b = false) ∨
    (∃ g u need, q = .M g u ∧ q' = .E1 x need ∧ b = false) ∨
    (∃ x0 need, q = .E1 x0 need ∧ q' = .E2 x ∧ b = false) ∨
    (∃ y0, q = .E2 y0 ∧ q' = .E3 y0 x ∧ b = false) ∨
    (∃ y0 n1 need, q = .E3 y0 n1 ∧ q' = .E4 x need ∧ b = false) ∨
    (∃ n2 need, q = .E4 n2 need ∧ q' = .B x ∧ b = true) := by
  cases q <;> simp only [vstep] at h <;> split_ifs at h <;> simp at h <;> aesop

theorem add_cancel_left' : ∀ a b : Color, a + (a + b) = b := by decide

/-! ### Finite facts about the transitions (edge letters) -/

theorem F_MM : ∀ g u d g2 : Color, (St.M g2 (u + d), false) ∈ vstep (St.M g u) (u + d) →
    g ≠ 0 → g ≠ u → p5 g2 (g2 + (u + d)) g (g + u) d = true ∧ g2 ≠ 0 ∧ g2 ≠ u + d := by
  decide +kernel

theorem F_ME : ∀ g u d d2 need : Color, (St.E1 (u + d) need, false) ∈ vstep (St.M g u) (u + d) →
    (St.E2 (u + d + d2), false) ∈ vstep (St.E1 (u + d) need) (u + d + d2) → g ≠ 0 → g ≠ u →
    wpB [g + u, d, d2, u + d + d2, g] = true ∧ u + d + d2 ≠ 0 := by decide +kernel

theorem F_top : ∀ y p q r need : Color, (St.E3 y (y + p), false) ∈ vstep (St.E2 y) (y + p) →
    (St.E4 (y + p + q) need, false) ∈ vstep (St.E3 y (y + p)) (y + p + q) →
    (St.B (y + p + q + r), true) ∈ vstep (St.E4 (y + p + q) need) (y + p + q + r) →
    y ≠ 0 → p5 y (y + p + q + r) p q r = true ∧ y + p + q + r ≠ 0 := by decide +kernel

theorem F_BC : ∀ u0 q r g : Color, (St.C u0 (u0 + q), false) ∈ vstep (St.B u0) (u0 + q) →
    (St.M g (u0 + q + r), false) ∈ vstep (St.C u0 (u0 + q)) (u0 + q + r) → u0 ≠ 0 →
    p5 g (g + (u0 + q + r)) u0 q r = true ∧ g ≠ 0 ∧ g ≠ u0 + q + r := by decide +kernel

theorem F_seam : ∀ a need x : Color, (St.B x, true) ∈ vstep (St.E4 a need) x → x ≠ 0 := by
  decide +kernel

/-! ### The fives, one 2-extension at a time -/

def sq : ℕ → List ℕ
  | 0 => []
  | m + 1 => List.replicate m 0 ++ [4]

def JC (m : ℕ) : ℕ := if m = 0 then 4 else 0

theorem Wc_sq_succ (m : ℕ) : Wc (sq (m + 1)) = spl (rotSet (JC m) (Wc (sq m))) := by
  cases m with
  | zero => rfl
  | succ m => simp [sq, JC, List.replicate_succ, Wc]

def kind : St → ℕ
  | .B _ => 0
  | .C _ _ => 1
  | .M _ _ => 2
  | .E1 _ _ => 3
  | .E2 _ => 4
  | .E3 _ _ => 5
  | .E4 _ _ => 6

theorem kind_step {q q1 : St} {x : Color} (h : (q1, false) ∈ vstep q x) (hk : 4 ≤ kind q) :
    kind q1 = kind q + 1 ∧ kind q < 6 := by
  rcases vstep_shape h with ⟨_, rfl, rfl, -⟩ | ⟨_, _, _, rfl, rfl, -⟩ | ⟨_, _, _, rfl, rfl, -⟩ |
    ⟨_, _, _, rfl, rfl, -⟩ | ⟨_, _, rfl, rfl, -⟩ | ⟨_, rfl, rfl, -⟩ | ⟨_, _, _, rfl, rfl, -⟩ |
    ⟨_, _, -, -, h⟩ <;> simp_all [kind]

theorem kind_PW : ∀ (t : List Color) (q q' : St), PW q t q' → 4 ≤ kind q → kind q' = kind q + t.length
  | [], q, q', h, _ => by cases h; rfl
  | d :: t, q, q', ⟨q1, h1, h2⟩, hk => by
    obtain ⟨e, -⟩ := kind_step h1 hk
    have := kind_PW t q1 q' h2 (by omega)
    simp only [List.length_cons]; omega

theorem PW_E2 (t : List Color) (y y' : Color) (h : PW (.E2 y) t (.E2 y')) : t = [] ∧ y = y' := by
  have := kind_PW t _ _ h (by simp [kind])
  simp only [kind] at this
  have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ht
  simp only [PW, St.E2.injEq] at h
  exact ⟨rfl, h⟩

theorem claimC : ∀ (t : List Color) (g u y : Color), g ≠ 0 → g ≠ u → PW (.M g u) t (.E2 y) →
    2 ≤ t.length ∧ y ≠ 0 ∧
      rotSet (JC (t.length - 2)) (Wc (sq (t.length - 2))) ([g, g + u] ++ t ++ [y])
  | [], g, u, y, _, _, h => by cases h
  | d :: t, g, u, y, hg, hgu, h => by
    obtain ⟨q1, h1, h2⟩ := h
    simp only [vcol] at h1
    rcases vstep_shape h1 with ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨g', u', g2, h, rfl, -⟩ |
      ⟨g', u', need, h, rfl, -⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;>
      try cases h
    · -- another five
      obtain ⟨hp, hg2, hg2x⟩ := F_MM g u d g2 h1 hg hgu
      obtain ⟨hl, hy, hW⟩ := claimC t g2 (u + d) y hg2 hg2x h2
      refine ⟨by simp; omega, hy, ?_⟩
      have e : (d :: t).length - 2 = (t.length - 2) + 1 := by simp; omega
      rw [e, show JC (t.length - 2 + 1) = 0 by simp [JC], rotSet_zero, Wc_sq_succ]
      exact ⟨g2 :: (g2 + (u + d)) :: (t ++ [y]), ⟨[g, g + u, d], [g2, g2 + (u + d)], t ++ [y],
        by simp, rfl, rfl, rfl, by simpa [rel1] using hp⟩, by simpa using hW⟩
    · -- the last five: the Pentagon
      cases t with
      | nil => cases h2
      | cons d2 t =>
        obtain ⟨q2, h3, h4⟩ := h2
        simp only [vcol] at h3
        rcases vstep_shape h3 with ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨x0, need', h, rfl, -⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> try cases h
        obtain ⟨rfl, rfl⟩ := PW_E2 t _ _ h4
        obtain ⟨hw, hy⟩ := F_ME g u d d2 need h1 h3 hg hgu
        refine ⟨by simp, hy, ?_⟩
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self, JC, if_true, sq]
        exact ⟨[g + u, d, d2, u + d + d2, g], hw, by simp [List.rotate_cons_succ]⟩

/-! ### The whole ring -/

theorem fan4Seq_eq (n : ℕ) (hn : 6 ≤ n) : fan4Seq n = (n - 1) :: sq (n - 6 + 1) := by
  simp [fan4Seq, sq, show ¬ n ≤ 5 by omega]

theorem seam_src {q q3 : St} {x : Color} (h : (q3, true) ∈ vstep q x) :
    ∃ n2 need, q = .E4 n2 need ∧ q3 = .B x := by
  rcases vstep_shape h with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨n2, need, h1, h2, -⟩
  all_goals first | cases h | exact ⟨n2, need, h1, h2⟩

theorem pred_E4 {q : St} {n2 need x : Color} (h : (St.E4 n2 need, false) ∈ vstep q x) :
    ∃ y n1, q = .E3 y n1 ∧ n2 = x := by
  rcases vstep_shape h with ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
    ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨y, n1, _, h1, h, -⟩ | ⟨_, _, _, h, _⟩
  all_goals (cases h; try exact ⟨_, _, h1, rfl⟩)

theorem pred_E3 {q : St} {y n1 x : Color} (h : (St.E3 y n1, false) ∈ vstep q x) :
    q = .E2 y ∧ n1 = x := by
  rcases vstep_shape h with ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
    ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨y', h1, h, -⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
  all_goals (cases h; try exact ⟨h1, rfl⟩)

theorem from_B {u0 x : Color} {q1 : St} (h : (q1, false) ∈ vstep (.B u0) x) : q1 = .C u0 x := by
  rcases vstep_shape h with ⟨_, h1, h2, -⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
    ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩
  all_goals first | cases h | (cases h1; exact h2)

theorem from_C {u0 u1 x : Color} {q1 : St} (h : (q1, false) ∈ vstep (.C u0 u1) x) :
    ∃ g, q1 = .M g x := by
  rcases vstep_shape h with ⟨_, h, _⟩ | ⟨_, _, g, h1, h2, -⟩ | ⟨_, _, _, h, _⟩ |
    ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩
  all_goals first | cases h | exact ⟨g, h2⟩

/-- **Language link**: a closed walk with the seam at edge `2` reads a trace of the fan's open set. -/
theorem link (n : ℕ) (hn : 6 ≤ n) (p q r : Color) (t : List Color) (hl : t.length = n - 2) (q0 : St)
    (hw : SW q0 (p :: q :: r :: t) ([false, false, true] ++ List.replicate (n - 2) false) q0) :
    Wc (fan4Seq n) (p :: q :: r :: t) := by
  obtain ⟨q1, h1, q2, h2, q3, h3, h4⟩ := hw
  obtain ⟨n2, need, rfl, rfl⟩ := seam_src h3
  obtain ⟨y, n1, rfl, rfl⟩ := pred_E4 h2
  obtain ⟨rfl, rfl⟩ := pred_E3 h1
  simp only [vcol] at h1 h2 h3
  rw [← hl] at h4
  have hpw := SW_PW _ _ t h4
  match t, hl, hpw with
  | q' :: r' :: t'', hl, hpw =>
    obtain ⟨qa, ha, qb, hb, hc⟩ := hpw
    simp only [vcol] at ha
    have := from_B ha; subst this
    simp only [vcol] at hb
    obtain ⟨g, rfl⟩ := from_C hb
    have hu0 := F_seam _ _ _ h3
    obtain ⟨hpb, hg0, hgu⟩ := F_BC _ q' r' g ha hb hu0
    obtain ⟨hl2, hy, hW⟩ := claimC t'' g _ y hg0 hgu hc
    · obtain ⟨hp, -⟩ := F_top y p q r need h1 h2 h3 hy
      simp only [List.length_cons] at hl
      rw [fan4Seq_eq n hn]
      refine ⟨y :: (y + p + q + r) :: q' :: r' :: t'', ⟨[p, q, r], [y, y + p + q + r],
        q' :: r' :: t'', rfl, rfl, rfl, rfl, by simpa [rel1] using hp⟩, ?_⟩
      refine ⟨(y + p + q + r) :: q' :: r' :: (t'' ++ [y]), ?_, ?_⟩
      · rw [show n - 6 + 1 = (t''.length - 2) + 1 by omega, Wc_sq_succ]
        exact ⟨g :: (g + (y + p + q + r + q' + r')) :: (t'' ++ [y]),
          ⟨[y + p + q + r, q', r'], [g, g + (y + p + q + r + q' + r')], t'' ++ [y], rfl, rfl, rfl,
            rfl, by simpa [rel1] using hpb⟩, by simpa using hW⟩
      · have e : (y + p + q + r) :: q' :: r' :: (t'' ++ [y]) =
            ((y + p + q + r) :: q' :: r' :: t'') ++ [y] := by simp
        rw [e, show n - 1 = ((y + p + q + r) :: q' :: r' :: t'').length by simp; omega,
          List.rotate_append_length_eq]
        rfl
  | [], hl, _ => simp at hl; omega
  | [_], hl, _ => simp at hl; omega

end FanCStar
end FourColor
