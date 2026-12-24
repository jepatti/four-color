module

public import Bernhart.Turn
public import Bernhart.HexCol
public import Bernhart.Feet

@[expose] public section

/-!
# The ring of a wheel of hexagons

`HexT n`: the traces that extend to the hub with `n` hexagons, written with colors on the integers. They are kept when the ring is turned by a whole
hexagon or read backwards. For odd `n` every ring coloring that the contraction leaves extends, except the one that has one color at all places between
two neighbors and one other color at all middle places. `reducible_hexes`: it is enough that this one trace leads to `HexT n`.
-/

namespace Bernhart
open List Fam Fam.Color Wheels

/-- the trace `t` extends to the hub with `n` hexagons: `z` colors the ring, `f` the hexagons, `h` the hub -/
def HexT (n : ℕ) (t : List Color) : Prop := t.length = 2 * n ∧ ∃ (z f : ℤ → Color) (h : Color), (∀ q, z (q + 2 * n) = z q) ∧ (∀ i, f (i + n) = f i) ∧
  (∀ i, f i ≠ h ∧ f i ≠ f (i + 1) ∧ f i ≠ z (2 * i) ∧ f i ≠ z (2 * i + 1) ∧ f i ≠ z (2 * i + 2)) ∧ ∀ q < 2 * n, t.getD q 0 = z q + z (q + 1)

theorem periodic {α : Type*} {z : ℤ → α} {m : ℤ} (h : ∀ q, z (q + m) = z q) (k : ℤ) (q : ℤ) : z (q + m * k) = z q := by
  have a : ∀ (k : ℕ) q, z (q + m * k) = z q := fun k => by
    induction k with
    | zero => intro q; simp
    | succ k ih => intro q; rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, h, ih]
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact a k q
  · rw [← a k (q + m * -k)]; congr 1; ring

theorem hexT_rotate {n : ℕ} (j : ℕ) (t : List Color) (h : HexT n t) : HexT n (t.rotate (2 * j)) := by
  obtain ⟨hl, z, f, h, h1, h2, h3, h4⟩ := h
  refine ⟨by simpa using hl, fun q => z (q + 2 * j), fun i => f (i + j), h, fun q => ?_, fun i => ?_, fun i => ?_, fun q hq => ?_⟩
  · dsimp only; rw [← h1 (q + 2 * j)]; congr 1; ring
  · dsimp only; rw [← h2 (i + j)]; congr 1; ring
  · have := h3 (i + j)
    rwa [show i + j + 1 = i + 1 + j by ring, show 2 * (i + (j : ℤ)) = 2 * i + 2 * j by ring, show 2 * i + 2 * (j : ℤ) + 1 = 2 * i + 1 + 2 * j by ring,
      show 2 * i + 2 * (j : ℤ) + 2 = 2 * i + 2 + 2 * j by ring] at this
  · have hm : (q + 2 * j) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
    have e : ((q + 2 * j : ℕ) : ℤ) = (((q + 2 * j) % (2 * n) : ℕ) : ℤ) + 2 * n * (((q + 2 * j) / (2 * n) : ℕ) : ℤ) := by
      have := Nat.mod_add_div (q + 2 * j) (2 * n)
      conv_lhs => rw [← this]
      push_cast; ring
    have P : ∀ q k : ℤ, z (q + 2 * n * k) = z q := fun q k => periodic (z := z) (m := 2 * n) h1 k q
    rw [getD_eq_getElem _ _ (by simpa [hl] using hq), getElem_rotate, ← getD_eq_getElem _ 0, hl, h4 _ hm]
    dsimp only
    rw [show ((q : ℤ) + 2 * j) = ((q + 2 * j : ℕ) : ℤ) by push_cast; ring, show ((q : ℤ) + 1 + 2 * j) = ((q + 2 * j : ℕ) : ℤ) + 1 by push_cast; ring, e, P,
      show ∀ a b c : ℤ, a + b + c = a + c + b by intros; ring, P]

theorem hexT_reverse {n : ℕ} (t : List Color) (h : HexT n t) : HexT n t.reverse := by
  obtain ⟨hl, z, f, h, h1, h2, h3, h4⟩ := h
  refine ⟨by simpa using hl, fun q => z (-q), fun i => f (-i - 1), h, fun q => ?_, fun i => ?_, fun i => ?_, fun q hq => ?_⟩
  · dsimp only; rw [← h1 (-(q + 2 * n))]; congr 1; ring
  · dsimp only; rw [← h2 (-(i + n) - 1)]; congr 1; ring
  · obtain ⟨a1, -, a3, a4, a5⟩ := h3 (-i - 1)
    have a2 := (h3 (-(i + 1) - 1)).2.1
    rw [show -(i + 1) - 1 + 1 = -i - 1 by ring] at a2
    rw [show 2 * (-i - 1) = -(2 * i + 2) by ring] at a3
    rw [show 2 * (-i - 1) + 1 = -(2 * i + 1) by ring] at a4
    rw [show 2 * (-i - 1) + 2 = -(2 * i) by ring] at a5
    exact ⟨a1, a2.symm, a5, a4, a3⟩
  · have := h4 (2 * n - 1 - q) (by omega)
    rw [getD_eq_getElem _ _ (by omega)] at this
    rw [getD_eq_getElem _ _ (by simpa [hl] using hq), getElem_reverse]
    simp only [hl]
    rw [this, add_comm]
    have c : ((2 * n - 1 - q : ℕ) : ℤ) = 2 * n - 1 - q := by omega
    rw [c, ← h1 (-(q : ℤ)), ← h1 (-((q : ℤ) + 1))]
    congr 2 <;> ring

theorem hexT_turn {n : ℕ} (k : ℕ) (t : List Color) (h : Traces.Leads (HexT n) t) : Traces.Leads (HexT n) (turn k t) :=
  leads_turn (fun j t h => hexT_rotate j t h) hexT_reverse k t h

/-! ### Colorings and their traces -/

theorem steps_getD : ∀ (l : List Color) (c : Color) (q : ℕ), q < l.length → (steps c l).getD q 0 = (c :: l).getD q 0 + l.getD q 0
  | [], _, _, h => by simp at h
  | d :: l, c, 0, _ => by simp [steps]
  | d :: l, c, q + 1, h => by have := steps_getD l d q (by simpa using h); simpa [steps] using this

theorem trace_length (l : List Color) : (trace l).length = l.length := by
  have len : ∀ (l : List Color) (c : Color), (steps c l).length = l.length := fun l => by
    induction l with
    | nil => intro c; rfl
    | cons x l ih => intro c; simp [steps, ih]
  cases l with
  | nil => rfl
  | cons c l => rw [trace_cons, len]; simp

theorem trace_getD {l : List Color} {q : ℕ} (h : q < l.length) : (trace l).getD q 0 = l.getD q 0 + l.getD ((q + 1) % l.length) 0 := by
  obtain _ | ⟨c, l⟩ := l
  · simp at h
  simp only [length_cons] at h ⊢
  rw [trace_cons, steps_getD _ _ _ (by simpa using h)]
  have a : (c :: (l ++ [c])).getD q 0 = (c :: l).getD q 0 := by
    rw [← cons_append, getD_eq_getElem _ _ (by simp; omega), getD_eq_getElem _ _ (by simpa using h), getElem_append_left (by simpa using h)]
  rw [a]
  congr 1
  by_cases e : q + 1 = l.length + 1
  · obtain rfl : q = l.length := by omega
    simp
  · rw [Nat.mod_eq_of_lt (by omega), getD_eq_getElem _ _ (by simp; omega), getElem_append_left (by omega)]
    rw [getD_eq_getElem _ _ (by simp; omega)]; simp

/-- a list read round and round -/
def cyc (l : List Color) (m : ℕ) (q : ℤ) : Color := l.getD (q % m).toNat 0

theorem cyc_add {l : List Color} {m : ℕ} (q : ℤ) : cyc l m (q + m) = cyc l m q := by simp [cyc]
theorem cyc_nat {l : List Color} {m q : ℕ} (h : q < m) : cyc l m q = l.getD q 0 := by
  rw [cyc, Int.emod_eq_of_lt (by omega) (by omega)]; simp
theorem cyc_succ {l : List Color} {m q : ℕ} (h : q < m) : cyc l m (q + 1) = l.getD ((q + 1) % m) 0 := by
  rw [cyc]; congr 1
theorem cyc_mod {l : List Color} {m : ℕ} (q : ℕ) : cyc l m q = l.getD (q % m) 0 := by rw [cyc, ← Int.natCast_mod, Int.toNat_natCast]

section
variable {n : ℕ}

/-- a coloring of the ring whose trace is in `HexT` extends -/
theorem good_of_hexT (h3 : 3 ≤ n) {z : List Color} (hl : z.length = 2 * n) (h : HexT n (trace z)) : (hexes n).conf.Good (z.map num) := by
  obtain ⟨-, Z, f, h, h1, h2, h3', h4⟩ := h
  set k := z.getD 0 0 + Z 0
  have ne : ∀ {x y : Color}, x ≠ y → num (x + k) ≠ num (y + k) := fun {x y} h e => h (by revert e h; generalize k = k; revert x y k; decide)
  have hz : ∀ q, q < 2 * n → z.getD q 0 = Z q + k := by
    intro q
    induction q with
    | zero =>
      intro _; simp only [k, Nat.cast_zero]; generalize z.getD 0 0 = a; generalize Z 0 = b; revert a b; decide
    | succ q ih =>
      intro hq
      have a := h4 q (by omega)
      rw [trace_getD (by omega), hl, Nat.mod_eq_of_lt hq, ih (by omega)] at a
      push_cast
      revert a
      generalize Z q = x; generalize z.getD (q + 1) 0 = y; generalize Z (q + 1) = w; generalize k = k
      revert x y w k; decide
  have ok := hexes_ok h3
  have gt : ∀ q < 2 * n, FCT.Dred.get (z.map num) q = num (Z q + k) := fun q hq => by
    unfold FCT.Dred.get
    rw [← hz q hq, getD_eq_getElem _ _ (by simp; omega), getD_eq_getElem _ _ (by omega), getElem_map]
  refine Wheel.good_of ok (s := fun i => num (f i + k)) (a := num (h + k)) (by rw [hexes_r]; simpa using hl) (by simp; exact fun x _ => by cases x <;> decide)
    (fun i => by generalize f i + k = x; cases x <;> decide) (by generalize h + k = x; cases x <;> decide) (fun i hi => ⟨ne (h3' i).1, ?_⟩) (fun q hq => ?_)
  · rw [hexes_n] at hi
    rw [hexes_sc]
    have := (h3' i).2.1
    split_ifs with e
    · have p := h2 0
      rw [show (0 : ℤ) + n = i + 1 by omega] at p
      rw [p] at this; exact ne this
    · exact ne (by exact_mod_cast this)
  · rw [hexes_r] at hq
    rw [hexes_ow h3 hq, hexes_wr, gt q hq]
    obtain ⟨-, -, a, b, c⟩ := h3' ((q / 2 : ℕ) : ℤ)
    rcases Nat.mod_two_eq_zero_or_one q with hp | hp
    · rw [if_neg (by omega), gt _ (by omega)]
      rw [show (2 * ((q / 2 : ℕ) : ℤ)) = (q : ℤ) by omega] at a b
      exact ⟨ne a, ne (by exact_mod_cast b)⟩
    · rw [show (2 * ((q / 2 : ℕ) : ℤ) + 1) = (q : ℤ) by omega] at b
      rw [show (2 * ((q / 2 : ℕ) : ℤ) + 2) = ((q + 1 : ℕ) : ℤ) by omega] at c
      refine ⟨ne b, ?_⟩
      split_ifs with e
      · rw [gt 0 (by omega)]
        have p := h1 0
        rw [show (0 : ℤ) + 2 * n = ((q + 1 : ℕ) : ℤ) by omega] at p
        rw [p] at c; exact ne c
      · rw [gt _ (by omega)]; exact ne c

/-- the words of the wheel automaton have their traces in `HexT` -/
theorem hexT_of_ext (h3 : 3 ≤ n) {z : List Color} (hz : Ext (replicate n 6) z) : HexT n (trace z) := by
  obtain _ | ⟨c, z⟩ := z
  · exact hz.elim
  obtain ⟨a, p, hp, hf⟩ := hz
  obtain ⟨s, b1, b2, b3, b4⟩ := fits_index (fun k hk => by obtain ⟨x, hx, rfl⟩ := mem_map.1 hk; have := (mem_replicate.1 hx).2; omega) hf
  have hs : (edges (replicate n 6)) = replicate n 2 := by simp [edges]
  rw [hs] at b1 b2 b3 b4
  obtain ⟨b4, b5⟩ := b4 (by intro e; have := congrArg length e; simp at this; omega)
  simp only [length_replicate, sum_replicate, smul_eq_mul, length_append, length_cons, length_nil] at b1 b2 b3 b5
  have hl : (c :: z).length = 2 * n := by simp; omega
  -- the ring place `q` for `q ≤ 2 n`
  have e : ∀ q, q ≤ 2 * n → (c :: (z ++ [c])).getD q 0 = cyc (c :: z) (2 * n) q := by
    intro q hq
    by_cases h : q = 2 * n
    · subst h
      rw [show ((2 * n : ℕ) : ℤ) = 0 + ((2 * n : ℕ) : ℤ) by omega, cyc_add]
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, cyc_nat (by omega)]
      rw [show 2 * n = z.length + 1 by omega]; simp
    · rw [cyc_nat (by omega), ← cons_append, getD_eq_getElem _ _ (by simp; omega), getD_eq_getElem _ _ (by omega), getElem_append_left (by omega)]
  refine ⟨by rw [trace_length, hl], cyc (c :: z) (2 * n), fun i => s (i % n).toNat, a, fun q => ?_, fun i => by simp, fun i => ?_, fun q hq => ?_⟩
  · have := cyc_add (l := c :: z) (m := 2 * n) q; push_cast at this; exact this
  · have hi : (i % n).toNat < n := by have := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega); omega
    set k := (i % n).toNat with hk
    have hki : (i : ℤ) = k + n * (i / n) := by have := Int.emod_add_mul_ediv i n; have := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega); omega
    obtain ⟨g1, g⟩ := b2 k hi
    have hd : (replicate n 2).getD k 0 = 2 := by simp [hi]
    rw [hd] at g
    simp only [take_replicate, Nat.min_eq_left hi.le, sum_replicate, smul_eq_mul] at g
    have cc : ∀ j : ℕ, j ≤ 2 → s k ≠ cyc (c :: z) (2 * n) (2 * i + j) := by
      intro j hj
      have := g j hj
      rw [e _ (by omega)] at this
      have q := periodic (z := cyc (c :: z) (2 * n)) (m := ((2 * n : ℕ) : ℤ)) cyc_add (i / n) ((k * 2 + j : ℕ) : ℤ)
      rw [← q] at this
      have e2 : ((k * 2 + j : ℕ) : ℤ) + ((2 * n : ℕ) : ℤ) * (i / n) = 2 * i + j := by
        conv_rhs => rw [hki]
        push_cast; ring
      rwa [e2] at this
    refine ⟨g1, show s k ≠ s ((i + 1) % n).toNat from ?_, by simpa using cc 0 (by omega), by simpa using cc 1 (by omega), by simpa using cc 2 (by omega)⟩
    by_cases h : k + 1 = n
    · have : ((i + 1) % n).toNat = 0 := by
        have hkn : (k : ℤ) + 1 = n := by omega
        have : i + 1 = n * (i / n + 1) := by rw [mul_add, mul_one]; omega
        rw [this]; simp
      rw [this, show k = n - 1 by omega, b5]; exact b4.symm
    · have : ((i + 1) % n).toNat = k + 1 := by
        have : i + 1 = ((k + 1 : ℕ) : ℤ) + n * (i / n) := by push_cast; omega
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        simp
      rw [this]; exact b3 k (by omega)
  · rw [trace_getD (by omega), hl, cyc_nat hq, cyc_succ hq]

/-- the tags of the ring of `n` hexagons, without the first place -/
def hexTags (n : ℕ) : List Bool := ((places (replicate n ⟨true, false, false, false⟩)).map Prod.fst).tail

theorem hexT_of_extT (h3 : 3 ≤ n) {t : List Color} (h : ExtT false (hexTags n) t) : HexT n t := by
  obtain ⟨L, h, f, h1, rfl, h2, -, h4, h5, h6⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := ext_of_good (b := ⟨true, false, false, false⟩) (N := replicate m ⟨true, false, false, false⟩) (z := c0 :: L.map Prod.fst)
    ⟨L, rfl, h1, h2, some ⟨h, f, c0, f, false⟩, by simp [ustepB, h4]; exact h5, h6⟩
  refine hexT_of_ext h3 ?_
  simpa [sizes, Nb.size, replicate_succ] using this

/-! ### The ring colorings of the contraction -/

/-- a color that is not `0`, `a` or `b` -/
def pick (a b : Color) : Color := if c1 ≠ a ∧ c1 ≠ b then c1 else if c2 ≠ a ∧ c2 ≠ b then c2 else c3
theorem pick_ne : ∀ a b : Color, a ≠ 0 → pick a b ≠ 0 ∧ pick a b ≠ a ∧ (b ≠ 0 → pick a b ≠ b) := by decide

/-- **Only one ring coloring is left.** If the middle places do not all have one color, the coloring extends. -/
theorem hexT_of_ne (h3 : 3 ≤ n) {z : List Color} (hl : z.length = 2 * n) (h0 : ∀ i < n, z.getD (2 * i) 0 = 0) (h1 : ∀ i < n, z.getD (2 * i + 1) 0 ≠ 0)
    (hne : ∃ i < n, z.getD (2 * i + 1) 0 ≠ z.getD ((2 * i + 3) % (2 * n)) 0) : HexT n (trace z) := by
  obtain ⟨i, hi, hne⟩ := hne
  set Z := cyc z (2 * n)
  have P : ∀ q, Z (q + 2 * n) = Z q := fun q => by have := cyc_add (l := z) (m := 2 * n) q; push_cast at this; exact this
  have m0 : ∀ i : ℤ, (i % n).toNat < n ∧ i = (i % n).toNat + n * (i / n) := fun i => by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega); have := Int.emod_add_mul_ediv i n; have := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega); omega
  have red : ∀ (i : ℤ) (j : ℕ), j < 2 → Z (2 * i + j) = z.getD (2 * (i % n).toNat + j) 0 := fun i j hj => by
    obtain ⟨a, b⟩ := m0 i
    have q := periodic (z := Z) (m := 2 * n) P (i / n) ((2 * (i % n).toNat + j : ℕ) : ℤ)
    rw [← cyc_nat (l := z) (m := 2 * n) (by omega)]
    refine Eq.trans ?_ q
    congr 1
    conv_lhs => rw [b]
    push_cast; ring
  have e0 : ∀ i : ℤ, Z (2 * i) = 0 := fun i => by have := red i 0 (by omega); rw [Nat.cast_zero, add_zero, add_zero] at this; rw [this, h0 _ (m0 i).1]
  have e1 : ∀ i : ℤ, Z (2 * i + 1) ≠ 0 := fun i => by have := red i 1 (by omega); rw [Nat.cast_one] at this; rw [this]; exact h1 _ (m0 i).1
  let p : ℤ → Color := fun i => Z (2 * i + 1)
  have pn : ∀ i, p (i + n) = p i := fun i => by simp only [p]; rw [← P (2 * i + 1)]; congr 1; ring
  have hp : p i ≠ p (i + 1) := by
    have a : p i = z.getD (2 * i + 1) 0 := by
      have := cyc_nat (l := z) (m := 2 * n) (q := 2 * i + 1) (by omega)
      simp only [p]; rw [← this]; push_cast; rfl
    have b : p (i + 1) = z.getD ((2 * i + 3) % (2 * n)) 0 := by
      have := cyc_mod (l := z) (m := 2 * n) (2 * i + 3)
      rw [← this]
      simp only [p, Z]; congr 1
    rw [a, b]; exact hne
  -- one hexagon after the other
  let g : ℕ → Color := fun k => Nat.rec (p i) (fun k c => pick (p (i + 1 + (k + 1))) c) k
  have gs : ∀ k : ℕ, g (k + 1) = pick (p (i + 1 + (k + 1))) (g k) := fun k => rfl
  have g0 : ∀ k : ℕ, g k ≠ 0 ∧ g k ≠ p (i + 1 + k) := by
    intro k
    cases k with
    | zero => exact ⟨e1 _, by simpa [g] using hp⟩
    | succ k => rw [gs]; have := pick_ne (p (i + 1 + (k + 1))) (g k) (e1 _); push_cast; exact ⟨this.1, this.2.1⟩
  have g1 : ∀ k : ℕ, g k ≠ g (k + 1) := fun k => by rw [gs]; exact ((pick_ne _ _ (e1 _)).2.2 (g0 k).1).symm
  have key : ∀ m : ℤ, p (i + 1 + ((m - i - 1) % n).toNat) = p m := fun m => by
    obtain ⟨-, b⟩ := m0 (m - i - 1)
    rw [← periodic (z := p) (m := n) pn ((m - i - 1) / n)]; congr 1; omega
  refine ⟨by rw [trace_length, hl], Z, fun m => g ((m - i - 1) % n).toNat, 0, P, fun m => ?_, fun m => ?_, fun q hq => ?_⟩
  · dsimp only; rw [show m + n - i - 1 = m - i - 1 + n by ring]; simp
  · obtain ⟨a, b⟩ := m0 (m - i - 1)
    set k := ((m - i - 1) % n).toNat with hk
    have g2 := (g0 k).2
    rw [hk, key m, ← hk] at g2
    refine ⟨(g0 k).1, show g k ≠ g ((m + 1 - i - 1) % n).toNat from ?_, by rw [e0]; exact (g0 k).1, g2, by rw [show 2 * m + 2 = 2 * (m + 1) by ring, e0]; exact (g0 k).1⟩
    by_cases h : k + 1 = n
    · have : ((m + 1 - i - 1) % n).toNat = 0 := by
        rw [show m + 1 - i - 1 = n * ((m - i - 1) / n + 1) by rw [mul_add, mul_one]; omega]; simp
      rw [this]
      have hm : p m = p i := by
        rw [← key m, ← hk, ← pn i]; congr 1; omega
      show g k ≠ p i
      rw [← hm]; exact g2
    · have : ((m + 1 - i - 1) % n).toNat = k + 1 := by
        rw [show m + 1 - i - 1 = ((k + 1 : ℕ) : ℤ) + n * ((m - i - 1) / n) by push_cast; omega, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        simp
      rw [this]; exact g1 k
  · rw [trace_getD (by omega), hl]; simp only [Z]; rw [cyc_nat hq, cyc_succ hq]

/-- **The wheel of `n` hexagons, `n` odd**, is reducible if the trace with only one letter leads to one that extends. -/
theorem reducible_hexes (h5 : 5 ≤ n) (ho : n % 2 = 1) (H : Traces.Leads (HexT n) (replicate (2 * n) c1)) : FCT.Map.Reducible (hexes n).conf := by
  have ok := hexes_ok (n := n) (by omega)
  have i2 : (hexes n).In (.h (n - 2) 2) := ⟨by rw [hexes_n]; omega, by omega⟩
  have j1 : (hexes n).In (.c (n - 2) 1) := ⟨by rw [hexes_n]; omega, by omega⟩
  have i0 : (hexes n).In (.h (n - 2) 0) := ⟨by rw [hexes_n]; omega, by omega⟩
  have j2 : (hexes n).In (.c (n - 2) 2) := ⟨by rw [hexes_n]; omega, by omega⟩
  have S := (hexes n).conf.spec_of_valid (Wheel.valid ok)
  have hI := (Wheel.csparse ok (gA h5)).inner
  refine FCT.Map.reducible_of_col (Wheel.valid ok) (Wheel.conn ok)
    (J := fun y => (gA h5).Xn y ∨ y = (hexes n).num (.h (n - 2) 2) ∨ y = (hexes n).num (.c (n - 2) 1)) ?_ ?_
    (R := fun a b => ((gA h5).Xn a ∧ b = (hexes n).conf.eC a) ∨ (a = (hexes n).num (.h (n - 2) 0) ∧ b = (hexes n).num (.c (n - 2) 2))) ?_ ?_ ?_
  · rintro y (h | rfl | rfl)
    · exact hI _ h
    · exact ⟨Wheel.num_lt i2, (Wheel.inner_iff ok i2).2 (by simp [Wheel.E])⟩
    · exact ⟨Wheel.num_lt j1, (Wheel.inner_iff ok j1).2 (by simp [Wheel.E])⟩
  · rintro y (h | rfl | rfl)
    · exact .inl ((Wheel.csparse ok (gA h5)).edge _ h)
    · rw [Wheel.eC_eq i2]; exact .inr (.inr rfl)
    · rw [Wheel.eC_eq j1]; exact .inr (.inl rfl)
  · rintro a b (⟨h, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(hI _ h).1, S.eC_lt _ (hI _ h).1⟩
    · exact ⟨Wheel.num_lt i0, Wheel.num_lt j2⟩
  · intro D _ _ G hG o
    obtain ⟨c, c1, c2, c3, c4⟩ := hex_col h5 ho hG o
    refine ⟨c, c1, c2, ?_⟩
    rintro a b (⟨h, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (c3 _ h).symm
    · exact c4
  intro Λ hR ψ h4 hψ hΛ
  rw [Wheel.conf_k, hexes_r] at hR hΛ
  have eq : ∀ {d}, (hexes n).In d → (gA h5).X d → ψ ((hexes n).F d) = ψ ((hexes n).F ((hexes n).E d)) := fun {d} hd hx => by
    have := hψ _ _ (.inl ⟨⟨d, hd, hx, rfl⟩, rfl⟩)
    rwa [Wheel.eC_eq hd, Wheel.face_eq (Wheel.in_E ok hd), Wheel.face_eq hd] at this
  -- every second ring place has the color of the hub
  have leg : ∀ i, i % 2 = 0 → i + 1 < n → ψ (2 * n + i) = ψ (2 * n + n) := fun i h h' => by
    have := eq (d := .h i 1) ⟨by rw [hexes_n]; omega, by omega⟩ ⟨h, h'⟩
    simpa only [Wheel.F, Wheel.E, hexes_n, hexes_r] using this
  have hub : ∀ i < n, ψ (2 * i) = ψ (2 * n + n) := by
    intro i hi
    by_cases h : i + 1 = n
    · have := hψ _ _ (.inr ⟨rfl, rfl⟩)
      rw [Wheel.face_eq i0, Wheel.face_eq j2] at this
      have e : (hexes n).F (.c (n - 2) 2) = 2 * i := by
        show (hexes n).wr _ = _
        rw [hexes_st (by omega), hexes_wr, if_neg (by omega)]; omega
      rw [e] at this
      simpa only [Wheel.F, hexes_n, hexes_r] using this.symm
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · have ow : (hexes n).ow (2 * i) = i := by rw [hexes_ow (by omega) (by omega)]; omega
      have hd : (hexes n).In (.p (2 * i) 1) := ⟨by rw [hexes_r]; omega, by omega⟩
      have := eq hd (show (gA h5).M ((hexes n).ow (2 * i)) (2 * i) by rw [ow]; exact ⟨⟨h2, by omega⟩, .inl rfl⟩)
      rw [Wheel.F_E_p1 ok (by rw [hexes_r]; omega), ow, hexes_r] at this
      exact this.trans (leg i h2 (by omega))
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hd : (hexes n).In (.c j 2) := ⟨by rw [hexes_n]; omega, by omega⟩
      have st : (hexes n).st ((hexes n).sc j) = 2 * (j + 1) := by rw [hexes_sc, if_neg (by omega), hexes_st (by omega)]
      have hF : (hexes n).F (.c j 2) = 2 * (j + 1) := by show (hexes n).wr _ = _; rw [Wheel.wr_st ok (by rw [hexes_n]; omega), st]
      have := eq hd (show (gA h5).M j ((hexes n).st ((hexes n).sc j)) by rw [st]; exact ⟨⟨by omega, by omega⟩, .inr (by ring)⟩)
      rw [hF] at this
      have e : (hexes n).F ((hexes n).E (.c j 2)) = 2 * n + j := by
        show (hexes n).r + (hexes n).ow _ = _
        rw [hexes_r, hexes_st (by omega), hexes_ow (by omega) (by omega)]; omega
      rw [e] at this
      exact this.trans (leg j (by omega) (by omega))
  have hprop := (hR.proper _ hΛ).2.2
  have adj : ∀ i < n, ψ (2 * i) ≠ ψ (2 * i + 1) := by
    intro i hi
    simp only [FCT.Dred.properV, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hprop
    have := hprop (2 * i + 1) (by omega)
    rw [show (2 * i + 1 + 2 * n - 1) % (2 * n) = 2 * i by rw [show 2 * i + 1 + 2 * n - 1 = 2 * i + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
      FCT.Dred.get_map_range _ (by omega), FCT.Dred.get_map_range _ (by omega)] at this
    exact Ne.symm this
  set B := ψ (2 * n + n)
  have inj : ∀ {x y}, of (ψ x) + of B = of (ψ y) + of B → ψ x = ψ y := fun e => of_inj (h4 _) (h4 _) (add_right_cancel e)
  set z := (List.range (2 * n)).map fun x => of (ψ x) + of B with hz
  have hl : z.length = 2 * n := by simp [hz]
  have gd : ∀ q < 2 * n, z.getD q 0 = of (ψ q) + of B := fun q hq => by rw [List.getD_eq_getElem _ _ (by omega)]; simp [hz]
  have h0 : ∀ i < n, z.getD (2 * i) 0 = 0 := fun i hi => by rw [gd _ (by omega), hub i hi]; exact add_self _
  have h1 : ∀ i < n, z.getD (2 * i + 1) 0 ≠ 0 := fun i hi => by
    intro e; have a := h0 i hi; rw [gd _ (by omega)] at a e; exact adj i hi (inj (a.trans e.symm))
  have L : Leads (Traces fun z => z.length = 2 * n ∧ HexT n (trace z)) (trace z) := by
    have up : ∀ t, HexT n t → Traces (fun z => z.length = 2 * n ∧ HexT n (trace z)) t := by
      intro t ht
      obtain ⟨hl, Z, f, h, h1, h2, h3, h4⟩ := ht
      set y : List Color := (List.range (2 * n)).map fun q => Z ((q : ℕ) : ℤ) + Z 0 with hy
      have yl : y.length = 2 * n := by simp [hy]
      have yt : trace y = t := by
        refine List.ext_getElem (by rw [trace_length, yl, hl]) fun q a b => ?_
        rw [← getD_eq_getElem _ 0, ← getD_eq_getElem _ 0, h4 q (by omega), trace_getD (by omega), yl]
        have yg : ∀ q < 2 * n, y.getD q 0 = Z ((q : ℕ) : ℤ) + Z 0 := fun q hq => by rw [getD_eq_getElem _ _ (by omega)]; simp [hy]
        have e : Z (((q + 1) % (2 * n) : ℕ) : ℤ) = Z (q + 1) := by
          by_cases e : q + 1 = 2 * n
          · have := h1 0
            rw [e, Nat.mod_self, show (q : ℤ) + 1 = 0 + 2 * n by omega, this]; rfl
          · rw [Nat.mod_eq_of_lt (by omega)]; push_cast; rfl
        rw [yg q (by omega), yg _ (Nat.mod_lt _ (by omega)), e]
        generalize Z q = a; generalize Z (q + 1) = b; generalize Z 0 = c; revert a b c; decide
      obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
      have hc : y = c0 :: y.tail := by
        rw [hy, hm, List.range_succ_eq_map]
        simp only [map_cons, tail_cons, Nat.cast_zero]
        congr 1; exact add_self _
      refine ⟨1, y.tail, ?_, by rw [← hc, yt]; simp⟩
      rw [← hc]; exact ⟨yl, by rw [yt]; exact ⟨hl, Z, f, h, h1, h2, h3, h4⟩⟩
    refine Traces.leads_iff.1 (Traces.Leads.mono up ?_)
    by_cases hne : ∃ i < n, z.getD (2 * i + 1) 0 ≠ z.getD ((2 * i + 3) % (2 * n)) 0
    · exact fun Q _ hq => ⟨_, hexT_of_ne (by omega) hl h0 h1 hne, hq⟩
    · push Not at hne
      -- all middle places have one color `x`
      have all : ∀ i < n, z.getD (2 * i + 1) 0 = z.getD 1 0 := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          rw [← ih (by omega), hne i (by omega), Nat.mod_eq_of_lt (by omega)]
          rfl
      have hx := h1 0 (by omega)
      rw [Nat.mul_zero, Nat.zero_add] at hx
      obtain ⟨g, hg⟩ : ∃ g : Ren, g c1 = z.getD 1 0 := by revert hx; generalize z.getD 1 0 = x; revert x; decide
      have : trace z = (replicate (2 * n) c1).map g := by
        rw [map_replicate, hg]
        refine List.ext_getElem (by rw [trace_length, hl]; simp) fun q a b => ?_
        have hq : q < 2 * n := by simpa using b
        rw [← getD_eq_getElem _ 0, trace_getD (by omega), hl, getElem_replicate]
        rcases Nat.mod_two_eq_zero_or_one q with e | e
        · have a1 := h0 (q / 2) (by omega); have a2 := all (q / 2) (by omega)
          rw [show 2 * (q / 2) = q by omega] at a1 a2
          rw [Nat.mod_eq_of_lt (by omega), a1, a2, zero_add]
        · have a2 := all (q / 2) (by omega)
          rw [show 2 * (q / 2) + 1 = q by omega] at a2
          have a1 : z.getD ((q + 1) % (2 * n)) 0 = 0 := by
            by_cases e2 : q + 1 = 2 * n
            · rw [e2, Nat.mod_self]; exact h0 0 (by omega)
            · have := h0 ((q + 1) / 2) (by omega)
              rwa [show 2 * ((q + 1) / 2) = q + 1 by omega, ← Nat.mod_eq_of_lt (show q + 1 < 2 * n by omega)] at this
          rw [a1, a2, add_zero]
      rw [this]; exact leads_map g H
  rw [show z = (((List.range (2 * n)).map ψ).map of).map (· + of B) by simp [hz], trace_shift] at L
  obtain ⟨l, hl', hΛ'⟩ := exists_word hR (by omega) hΛ L
  exact ⟨_, hΛ', good_of_hexT (by omega) hl'.1 hl'.2⟩

end
end Bernhart
