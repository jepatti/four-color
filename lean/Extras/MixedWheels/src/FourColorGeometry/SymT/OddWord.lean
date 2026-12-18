import FourColorGeometry.SymT.OddStep

/-!
# The contract words of the odd-hub game

A contract coloring of the frame `(corner inner)^m a` (`R = 2m + 1`; block `s` is a hexagon if `bt s`, else a
pentagon pair, read as two syllables; the syllable count `S m` is even and `≥ 4`) has color `0` on every
corner, nonzero inner positions and `a = c1`. Its run through `Wc` (the shared automaton of the contract classes
A1, B, D1, Dm) is explicit (`qsOf`); the class is read off the last state, after swapping the colors `c2, c3`
when the last private run is `c2` (`e132`). So every contract coloring's trace is, up to a color permutation, a
class trace (`contract_cls`).
-/

namespace FourColor
namespace SymT
namespace Odd

open _root_.List Color

def wcNext (q y : ℕ) : ℕ := (if q % 6 < 5 then q % 6 + 1 else 4) + 6 * OddCls.wcD (q / 6) y

/-- the `Wc` state after one block: a pair block is two syllables with the same inner color -/
def blkNext (b : Bool) (q y : ℕ) : ℕ := if b then wcNext q y else wcNext (wcNext q y) y

/-- the `Wc` state after `s` blocks -/
def qsOf (bt : ℕ → Bool) (z : ℕ → Color) : ℕ → ℕ
  | 0 => 0
  | s + 1 => blkNext (bt s) (qsOf bt z s) (colN (z (2 * s + 1)))

/-- syllables in the first `s` blocks -/
def sylS (bt : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | s + 1 => sylS bt s + if bt s then 1 else 2

def liveQ (i q : ℕ) : Bool := OddCls.handLive i (2 + 8 * q)

/-- swapping `c2` and `c3` in the private colors -/
def swD (d : ℕ) : ℕ := if 5 ≤ d ∧ d < 21 then (if (d - 5) % 2 = 0 then d + 1 else d - 1) else d
def swQ (q : ℕ) : ℕ := q % 6 + 6 * swD (q / 6)

/-! ### Finite checks (kernel) -/

def cI : List ℕ := [0, 1, 8, 10]

theorem k_start : ∀ i ∈ cI, 3 ∈ cstepL i 0 c0 false := by decide +kernel
theorem k_corner : ∀ i ∈ cI, ∀ q < 126, liveQ i q = true → 3 + 8 * q ∈ cstepL i (2 + 8 * q) c0 false := by
  decide +kernel
theorem k_priv : ∀ i ∈ cI, ∀ q < 126, ∀ c : Color, c ≠ c0 → liveQ i (wcNext q (colN c)) = true →
    2 + 8 * wcNext q (colN c) ∈ cstepL i (3 + 8 * q) c true := by decide +kernel
theorem k_a : ∀ i ∈ cI, ∀ q < 126, OddCls.sacc i q = true → 1 ∈ cstepL i (2 + 8 * q) c1 false := by
  decide +kernel
theorem k_bound : ∀ q < 126, ∀ c : Color, c ≠ c0 → wcNext q (colN c) < 126 := by decide +kernel
theorem k_priv2 : ∀ i ∈ cI, ∀ q < 126, ∀ c : Color, c ≠ c0 → liveQ i (wcNext (wcNext q (colN c)) (colN c)) = true →
    2 + 8 * wcNext (wcNext q (colN c)) (colN c) ∈ cstepL i (3 + 8 * q) c false := by decide +kernel
theorem k_live0 : ∀ i ∈ cI, liveQ i 0 = true := by decide +kernel
theorem k_back : ∀ i ∈ cI, ∀ q < 126, ∀ c : Color, c ≠ c0 → liveQ i (wcNext q (colN c)) = true →
    liveQ i q = true := by decide +kernel
theorem k_lastlive : ∀ i ∈ cI, ∀ q < 126, OddCls.sacc i q = true → liveQ i q = true := by decide +kernel
theorem k_swap : ∀ q < 126, ∀ c : Color, c ≠ c0 →
    wcNext (swQ q) (colN (EdgePerm.e132 c)) = swQ (wcNext q (colN c)) := by decide +kernel
theorem k_class : ∀ q < 126, q % 6 = 4 →
    (∃ i ∈ cI, OddCls.sacc i q = true) ∨ (∃ i ∈ cI, OddCls.sacc i (swQ q) = true) := by decide +kernel

/-! ### The run -/

variable {m : ℕ} {bt : ℕ → Bool}

theorem blk_bound {b : Bool} {q : ℕ} (hq : q < 126) {c : Color} (hc : c ≠ c0) : blkNext b q (colN c) < 126 := by
  unfold blkNext; split_ifs
  · exact k_bound q hq c hc
  · exact k_bound _ (k_bound q hq c hc) c hc

theorem blk_back {i : ℕ} (hi : i ∈ cI) {b : Bool} {q : ℕ} (hq : q < 126) {c : Color} (hc : c ≠ c0)
    (h : liveQ i (blkNext b q (colN c)) = true) : liveQ i q = true := by
  unfold blkNext at h; split_ifs at h
  · exact k_back i hi q hq c hc h
  · exact k_back i hi q hq c hc (k_back i hi _ (k_bound q hq c hc) c hc h)

theorem blk_swap {b : Bool} {q : ℕ} (hq : q < 126) {c : Color} (hc : c ≠ c0) :
    blkNext b (swQ q) (colN (EdgePerm.e132 c)) = swQ (blkNext b q (colN c)) := by
  unfold blkNext; split_ifs
  · exact k_swap q hq c hc
  · rw [k_swap q hq c hc, k_swap _ (k_bound q hq c hc) c hc]

/-- contract colorings -/
structure Contract (m : ℕ) (z : ℕ → Color) : Prop where
  ev : ∀ p, p + 2 < 2 * m + 1 → p % 2 = 0 → z p = c0
  prop : ∀ p, p + 1 < 2 * m + 1 → z p ≠ z (p + 1)
  a : z (2 * m) = c1

theorem Contract.priv {z : ℕ → Color} (hz : Contract m z) {s : ℕ} (hs : s < m) : z (2 * s + 1) ≠ c0 := by
  intro h
  apply hz.prop (2 * s) (by omega)
  rw [hz.ev (2 * s) (by omega) (by omega), h]

theorem qs_lt {z : ℕ → Color} (hz : Contract m z) : ∀ s, s ≤ m → qsOf bt z s < 126
  | 0, _ => by simp [qsOf]
  | s + 1, h => blk_bound (qs_lt hz s (by omega)) (hz.priv (by omega))

def cntF (n : ℕ) : ℕ := if n < 4 then n else 4 + n % 2

theorem wc_cnt (q y : ℕ) : wcNext q y % 6 = if q % 6 < 5 then q % 6 + 1 else 4 := by
  simp only [wcNext]
  have h6 : ∀ a b, a < 6 → (a + 6 * b) % 6 = a := by intro a b h; omega
  rw [h6 _ _ (by split_ifs <;> omega)]

theorem cnt_succ {q n : ℕ} (h : q % 6 = cntF n) (y : ℕ) : wcNext q y % 6 = cntF (n + 1) := by
  rw [wc_cnt, h]; simp only [cntF]; split_ifs <;> omega

theorem qs_cnt (z : ℕ → Color) : ∀ s, qsOf bt z s % 6 = cntF (sylS bt s)
  | 0 => by simp [qsOf, sylS, cntF]
  | s + 1 => by
    have ih := qs_cnt z s
    simp only [qsOf, sylS, blkNext]
    split_ifs
    · exact cnt_succ ih _
    · exact cnt_succ (cnt_succ ih _) _

theorem live_all {z : ℕ → Color} (hz : Contract m z) {i : ℕ} (hi : i ∈ cI)
    (hacc : OddCls.sacc i (qsOf bt z m) = true) : ∀ s, s ≤ m → liveQ i (qsOf bt z s) = true := by
  have key : ∀ d s, s + d = m → liveQ i (qsOf bt z s) = true := by
    intro d
    induction d with
    | zero => intro s hs; rw [show s = m by omega]; exact k_lastlive i hi _ (qs_lt hz m le_rfl) hacc
    | succ d ih =>
      intro s hs
      exact blk_back hi (qs_lt hz s (by omega)) (hz.priv (by omega)) (ih (s + 1) (by omega))
  intro s hs; exact key (m - s) s (by omega)

theorem tgO_odd {R p : ℕ} (h1 : p % 2 = 1) (h2 : p + 1 < R) : tgO R p = true := by simp [tgO, h1, h2]
theorem tgO_even {R p : ℕ} (h1 : p % 2 = 0) : tgO R p = false := by simp [tgO, h1]
theorem tgO_last {R p : ℕ} (h : p + 1 = R) : tgO R p = false := by simp [tgO]; omega

/-- **The run of a contract coloring.** -/
theorem incls_of_contract (hm : 1 ≤ m) {z : ℕ → Color} (hz : Contract m z) {tg : ℕ → Bool}
    (htgE : ∀ s, s ≤ m → tg (2 * s) = false) (htgO : ∀ s, s < m → tg (2 * s + 1) = bt s) {i : ℕ} (hi : i ∈ cI)
    (hacc : OddCls.sacc i (qsOf bt z m) = true) : InCls (2 * m + 1) tg i (trace ((range (2 * m + 1)).map z)) := by
  set R := 2 * m + 1 with hR
  have hlive := live_all hz hi hacc
  let σ : ℕ → ℕ := fun p => if p = 0 then 0 else if p = R then 1 else if p % 2 = 1 then 3 + 8 * qsOf bt z (p / 2)
    else 2 + 8 * qsOf bt z (p / 2)
  have hz0 : z 0 = c0 := hz.ev 0 (by omega) rfl
  refine ⟨z, σ, hz0, hz.prop, by rw [show R - 1 = 2 * m by omega, hz.a, hz0]; decide, by simp [σ], ?_,
    by simp [σ, show R ≠ 0 by omega], rfl⟩
  intro p hp
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · have : σ 1 = 3 := by simp [σ, show (1 : ℕ) ≠ R by omega, qsOf]
    rw [this, show σ 0 = 0 by simp [σ], hz0, show (0 : ℕ) = 2 * 0 by rfl, htgE 0 (by omega)]
    exact k_start i hi
  rcases Nat.lt_or_ge (p + 1) R with hlt | hge
  · rcases Nat.mod_two_eq_zero_or_one p with he | ho
    · -- a corner
      obtain ⟨s, rfl⟩ : ∃ s, p = 2 * s := ⟨p / 2, by omega⟩
      have e1 : σ (2 * s) = 2 + 8 * qsOf bt z s := by
        simp only [σ, if_neg (show 2 * s ≠ 0 by omega), if_neg (show 2 * s ≠ R by omega),
          if_neg (show ¬ (2 * s % 2 = 1) by omega), show 2 * s / 2 = s by omega]
      have e2 : σ (2 * s + 1) = 3 + 8 * qsOf bt z s := by
        simp only [σ, if_neg (show 2 * s + 1 ≠ 0 by omega), if_neg (show 2 * s + 1 ≠ R by omega),
          if_pos (show (2 * s + 1) % 2 = 1 by omega), show (2 * s + 1) / 2 = s by omega]
      rw [e1, e2, hz.ev (2 * s) (by omega) he, htgE s (by omega)]
      exact k_corner i hi _ (qs_lt hz s (by omega)) (hlive s (by omega))
    · -- a private
      obtain ⟨s, rfl⟩ : ∃ s, p = 2 * s + 1 := ⟨p / 2, by omega⟩
      have e1 : σ (2 * s + 1) = 3 + 8 * qsOf bt z s := by
        simp only [σ, if_neg (show 2 * s + 1 ≠ 0 by omega), if_neg (show 2 * s + 1 ≠ R by omega),
          if_pos (show (2 * s + 1) % 2 = 1 by omega), show (2 * s + 1) / 2 = s by omega]
      have e2 : σ (2 * s + 1 + 1) = 2 + 8 * qsOf bt z (s + 1) := by
        simp only [σ, if_neg (show 2 * s + 1 + 1 ≠ 0 by omega), if_neg (show 2 * s + 1 + 1 ≠ R by omega),
          if_neg (show ¬ ((2 * s + 1 + 1) % 2 = 1) by omega), show (2 * s + 1 + 1) / 2 = s + 1 by omega]
      rw [e1, e2, htgO s (by omega)]
      have hl := hlive (s + 1) (by omega)
      simp only [qsOf, blkNext] at hl ⊢
      cases hb : bt s <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at hl ⊢
      · exact k_priv2 i hi _ (qs_lt hz s (by omega)) _ (hz.priv (by omega)) hl
      · exact k_priv i hi _ (qs_lt hz s (by omega)) _ (hz.priv (by omega)) hl
  · -- the last position `a`
    have hp' : p = 2 * m := by omega
    subst hp'
    have e1 : σ (2 * m) = 2 + 8 * qsOf bt z m := by
      simp only [σ, if_neg (show 2 * m ≠ 0 by omega), if_neg (show 2 * m ≠ R by omega),
        if_neg (show ¬ (2 * m % 2 = 1) by omega), show 2 * m / 2 = m by omega]
    have e2 : σ (2 * m + 1) = 1 := by simp [σ, hR]
    rw [e1, e2, hz.a, htgE m le_rfl]
    exact k_a i hi _ (qs_lt hz m le_rfl) hacc

theorem qs_swap {z : ℕ → Color} (hz : Contract m z) :
    ∀ s, s ≤ m → qsOf bt (fun p => EdgePerm.e132 (z p)) s = swQ (qsOf bt z s)
  | 0, _ => by simp [qsOf, swQ, swD]
  | s + 1, h => by
    simp only [qsOf]
    rw [qs_swap hz s (by omega)]
    exact blk_swap (qs_lt hz s (by omega)) (hz.priv (by omega))

theorem e123_id : ∀ c : Color, EdgePerm.e123 c = c := by decide

/-- **Cover.** Every contract coloring's trace is, after a color permutation, the trace of a contract class. -/
theorem contract_cls (hm : 1 ≤ m) (hS : 4 ≤ sylS bt m) (hme : sylS bt m % 2 = 0) {z : ℕ → Color}
    (hz : Contract m z) {tg : ℕ → Bool} (htgE : ∀ s, s ≤ m → tg (2 * s) = false)
    (htgO : ∀ s, s < m → tg (2 * s + 1) = bt s) :
    ∃ g : EdgePerm, ∃ i ∈ cI, InCls (2 * m + 1) tg i ((trace ((range (2 * m + 1)).map z)).map g) := by
  have hc : qsOf bt z m % 6 = 4 := by rw [qs_cnt]; simp only [cntF]; split_ifs <;> omega
  rcases k_class _ (qs_lt hz m le_rfl) hc with ⟨i, hi, ha⟩ | ⟨i, hi, ha⟩
  · refine ⟨.e123, i, hi, ?_⟩
    have : (trace ((range (2 * m + 1)).map z)).map EdgePerm.e123 = trace ((range (2 * m + 1)).map z) := by
      conv_rhs => rw [← map_id (trace _)]
      exact map_congr_left (fun c _ => e123_id c)
    rw [this]; exact incls_of_contract hm hz htgE htgO hi ha
  · refine ⟨.e132, i, hi, ?_⟩
    have hz' : Contract m (fun p => EdgePerm.e132 (z p)) :=
      ⟨fun p h1 h2 => by show EdgePerm.e132 (z p) = c0; rw [hz.ev p h1 h2]; rfl,
       fun p h he => hz.prop p h (EdgePerm.apply_injective _ he),
       by show EdgePerm.e132 (z (2 * m)) = c1; rw [hz.a]; rfl⟩
    have := incls_of_contract hm hz' htgE htgO hi (by rw [qs_swap hz m le_rfl]; exact ha)
    rwa [← trace_map, map_map]

theorem kc_map {P : List Color → Prop} {et : List Color} (g : EdgePerm) (h : KempeCoclosure P (et.map g)) :
    KempeCoclosure P et := fun P' hP' hP'et => h P' hP' ((hP' et hP'et).1 g)

end Odd
end SymT
end FourColor
