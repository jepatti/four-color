import FCT.Riordan.Mat

/-! # The four-point equations are not enough at ring 12 -/

namespace FCT.Riordan
open Finset

/-- The words with the same pairs as `w` at every place: letters other than `0`, `c` may change by `c`. -/
def fam (c : K) : List K → List (List K)
  | [] => [[]]
  | y :: w => if y = 0 ∨ y = c then (fam c w).map (y :: ·) else (fam c w).map (y :: ·) ++ (fam c w).map ((y + c) :: ·)

/-- **The four-point equation** for the pairing `c`, the sides given by `w`, and four ring vertices `a < b < d < e` with `a`, `d` on one side and `b`, `e` on the other:
over all ring colorings with these sides, count `+1` if (`a`, `d` agree) ↔ (`b`, `e` agree) and `-1` otherwise. The difference of the colors of two vertices is the sum of the letters between them. -/
def fourPoint (c : K) (f : List K → ℤ) (w : List K) (a b d e : ℕ) : ℤ :=
  ((fam c w).map fun v => (if ((v.take a).sum = (v.take d).sum ↔ (v.take b).sum = (v.take e).sum) then 1 else -1) * f v).sum

/-- `f` satisfies all four-point equations for a ring of `n` vertices. -/
def FourPoint (n : ℕ) (f : List K → ℤ) : Prop := ∀ c, c ≠ 0 → ∀ w : List K, w.length = n → 0 ∉ w → ∀ a b d e, a < b → b < d → d < e → e < n →
  ((w.take a).sum + (w.take d).sum = 0 ∨ (w.take a).sum + (w.take d).sum = c) → ((w.take b).sum + (w.take e).sum = 0 ∨ (w.take b).sum + (w.take e).sum = c) →
  ¬ ((w.take a).sum + (w.take b).sum = 0 ∨ (w.take a).sum + (w.take b).sum = c) → fourPoint c f w a b d e = 0

/-- The sign of a product of two quaternions out of `1, i, j, k`. -/
def oq (x y : K) : ℤ := if x = 0 ∨ y = 0 then 1 else if x = y then -1 else if (x = (1, 0) ∧ y = (0, 1)) ∨ (x = (0, 1) ∧ y = (1, 1)) ∨ (x = (1, 1) ∧ y = (1, 0)) then 1 else -1

/-- The sign of a product of the quaternions `1, i, j, k`. -/
def qs : List K → ℤ
  | [] => 1
  | y :: w => oq y w.sum * qs w

/-- Symmetric function of the numbers of letters. -/
def mm (x y z : ℕ) : ℤ :=
  if x * y * z = 0 then (if x * y + y * z + z * x = 0 then 16 else if x * y + y * z + z * x = 20 then -8 else if x * y + y * z + z * x = 32 then 6 else if x * y + y * z + z * x = 36 then -5 else 0)
  else if x * y * z = 32 then 2 else if x * y * z = 48 then -1 else if x * y * z = 64 then 2 else 0

/-- The counterexample. -/
def bad (w : List K) : ℤ := if w.length = 12 ∧ 0 ∉ w then qs w * mm (w.count (1, 0)) (w.count (0, 1)) (w.count (1, 1)) else 0

/-- The ring equation over the integers. -/
def rotZ (c : K) (f : List K → ℤ) : List K → ℤ
  | [] => 0
  | y :: w => if y = 0 ∨ y = c then rotZ c (fun t => f (y :: t)) w else f ((y + c) :: w) - rotZ c (fun t => f (y :: t)) w

theorem rot_cast (c : K) (f : List K → ℤ) (w : List K) : rot c (fun t => (f t : ℚ)) w = (rotZ c f w : ℚ) := by
  induction w generalizing f with
  | nil => simp [rot, rotZ]
  | cons y w ih => simp only [rot, rotZ, ih]; split_ifs <;> push_cast <;> rfl

/-! ## Sums over a family, step by step -/

/-- `Σ x_i G(i)`. -/
def evl (G : ℕ → ℤ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | i, x :: l => x * G i + evl G (i + 1) l

def tw (σ : ℕ → ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, x :: l => σ i * x :: tw σ (i + 1) l

def ad : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | x :: l, y :: m => (x + y) :: ad l m

theorem ev_tw (G σ : ℕ → ℤ) (l : List ℤ) : ∀ i, evl G i (tw σ i l) = evl (fun p => σ p * G p) i l := by
  induction l with
  | nil => intro i; rfl
  | cons x l ih => intro i; simp only [tw, evl, ih]; ring
theorem ev_ad (G : ℕ → ℤ) : ∀ (l m : List ℤ) (i : ℕ), evl G i (ad l m) = evl G i l + evl G i m
  | [], m, i => by simp [ad, evl]
  | x :: l, [], i => by simp [ad, evl]
  | x :: l, y :: m, i => by simp only [ad, evl, ev_ad G l m]; ring
theorem ev_shift (G : ℕ → ℤ) (l : List ℤ) : ∀ i, evl G (i + 1) l = evl (fun p => G (p + 1)) i l := by
  induction l with
  | nil => intro i; rfl
  | cons x l ih => intro i; simp only [evl, ih]

/-- What a sum over a family needs to know about the rest of the word: the number of letters `c`, the number of letters that may change, the sides of the
chosen vertices, and the signed number of words by the number of letters `c`, `u + c`. -/
structure St where
  k : ℕ
  q : ℕ
  ts : List Bool
  W : List ℤ
deriving DecidableEq

variable (c u : K)

/-- The sum of a word. -/
def pt (p q : ℕ) : K := (if p % 2 = 1 then c else 0) + if q % 2 = 1 then u else 0

/-- Which of the two colors of its side. -/
def th (x : K) : ℤ := if x = 0 ∨ x = u then 1 else -1

def base (sw : Bool) (s : St) : List ℤ :=
  if sw then ad (tw (fun p => oq u (pt c u p s.q)) 0 s.W) (0 :: tw (fun p => oq (u + c) (pt c u p s.q)) 0 s.W) else 0 :: tw (fun p => oq c (pt c u p s.q)) 0 s.W

def next (sw b : Bool) (s : St) : St :=
  let q := if sw then s.q + 1 else s.q
  { k := if sw then s.k else s.k + 1, q := q, ts := if b then (q % 2 == 0) :: s.ts else s.ts, W := if b then tw (fun p => th u (pt c u p q)) 0 (base c u sw s) else base c u sw s }

def run : (ℕ → Bool) → List K → St
  | _, [] => ⟨0, 0, [], [1]⟩
  | m, y :: w => next c u (!(y = 0 ∨ y = c)) (m 0) (run (fun i => m (i + 1)) w)

/-- The product of the signs of the chosen vertices. -/
def Th : (ℕ → Bool) → List K → ℤ
  | _, [] => 1
  | m, y :: v => (if m 0 then th u (y :: v).sum else 1) * Th (fun i => m (i + 1)) v

/-- The number of letters `c`, `u + c`. -/
def pc (v : List K) : ℕ := v.countP fun y => y = c ∨ y = u + c

variable {c u}

theorem k_cases {c u : K} (hc : c ≠ 0) (hu : u ≠ 0) (huc : u ≠ c) (y : K) (hy : y ≠ 0) : y = c ∨ y = u ∨ y = u + c := by revert c u y; decide

theorem pt_c (c u : K) (p q : ℕ) : c + pt c u p q = pt c u (p + 1) q := by
  unfold pt
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · rw [ite_eq_right (show ¬ p % 2 = 1 by omega), ite_eq_left (show (p + 1) % 2 = 1 by omega), zero_add]
  · rw [ite_eq_left h, ite_eq_right (show ¬ (p + 1) % 2 = 1 by omega), ← add_assoc, two]
theorem pt_u (c u : K) (p q : ℕ) : u + pt c u p q = pt c u p (q + 1) := by
  unfold pt
  rw [add_left_comm]
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · rw [ite_eq_right (show ¬ q % 2 = 1 by omega), ite_eq_left (show (q + 1) % 2 = 1 by omega), add_zero]
  · rw [ite_eq_left h, ite_eq_right (show ¬ (q + 1) % 2 = 1 by omega), two]

theorem part {w : List K} {m : ℕ → Bool} {W : List ℤ} {q q' a : ℕ} {z : K} (h1 : ∀ v ∈ fam c w, v.sum = pt c u (pc c u v) q)
    (h2 : ∀ G : ℕ → ℤ, ((fam c w).map fun v => Th u (fun i => m (i + 1)) v * qs v * G (pc c u v)).sum = evl G 0 W)
    (hz : ∀ p, z + pt c u p q = pt c u (p + a) q') (hp : ∀ v, pc c u (z :: v) = pc c u v + a) (G : ℕ → ℤ) :
    (((fam c w).map (z :: ·)).map fun v => Th u m v * qs v * G (pc c u v)).sum = evl (fun p => oq z (pt c u p q) * ((if m 0 then th u (pt c u (p + a) q') else 1) * G (p + a))) 0 W := by
  rw [← h2, List.map_map]
  congr 1
  refine List.map_congr_left fun v hv => ?_
  simp only [Function.comp, Th, qs, hp, List.sum_cons, h1 v hv, hz]
  ring

/-- Everything about the family of `w`. -/
theorem run_spec (hc : c ≠ 0) (hu : u ≠ 0) (huc : u ≠ c) : ∀ (w : List K) (m : ℕ → Bool), 0 ∉ w →
    (∀ v ∈ fam c w, v.sum = pt c u (pc c u v) (run c u m w).q ∧ v.length = w.length ∧ 0 ∉ v ∧ v.count c = (run c u m w).k ∧ pc c u v = v.count c + v.count (u + c) ∧ v.count u + v.count (u + c) = (run c u m w).q) ∧
    (∀ G : ℕ → ℤ, ((fam c w).map fun v => Th u m v * qs v * G (pc c u v)).sum = evl G 0 (run c u m w).W) := by
  have ucc : u + c ≠ 0 ∧ u + c ≠ c ∧ u + c ≠ u := by revert c u; decide
  have ucc2 : u + c + c = u := by revert c u; decide
  intro w
  induction w with
  | nil =>
    intro m _
    refine ⟨fun v hv => ?_, fun G => by simp [fam, Th, qs, run, evl, pc]⟩
    obtain rfl : v = [] := by simpa [fam] using hv
    simp [run, pt, pc]
  | cons y w ih =>
    intro m h0
    have hy : y ≠ 0 := fun h => h0 (by simp [h])
    obtain ⟨h1, h2⟩ := ih (fun i => m (i + 1)) fun h => h0 (by simp [h])
    have g1 := fun v hv => (h1 v hv).1
    set R := run c u (fun i => m (i + 1)) w with hR
    have mark : ∀ (G : ℕ → ℤ) (q' : ℕ) (B : List ℤ), evl G 0 (if m 0 then tw (fun p => th u (pt c u p q')) 0 B else B) = evl (fun p => (if m 0 then th u (pt c u p q') else 1) * G p) 0 B := by
      intro G q' B
      split_ifs
      · exact ev_tw _ _ _ _
      · simp
    by_cases hs : y = 0 ∨ y = c
    · obtain rfl : y = c := hs.resolve_left hy
      have e1 : run y u m (y :: w) = next y u false (m 0) R := by rw [run]; simp [hR]
      have p1 : ∀ v, pc y u (y :: v) = pc y u v + 1 := fun v => by simp [pc]
      rw [e1, show fam y (y :: w) = (fam y w).map (y :: ·) by simp [fam]]
      constructor
      · intro v hv
        obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 v hv'
        have n1 : (y :: v).count (u + y) = v.count (u + y) := List.count_cons_of_ne ucc.2.1.symm
        have n2 : (y :: v).count u = v.count u := List.count_cons_of_ne huc.symm
        refine ⟨?_, by simp [a2], by simp [a3, hc.symm], ?_, ?_, ?_⟩
        · rw [List.sum_cons, a1, p1, pt_c]; simp [next]
        · rw [List.count_cons_self, a4]; simp [next]
        · rw [p1, List.count_cons_self, n1, a5]; omega
        · rw [n1, n2, a6]; simp [next]
      · intro G
        rw [part (q' := R.q) (a := 1) g1 h2 (fun p => pt_c _ _ _ _) p1]
        simp only [next, base, Bool.false_eq_true, ite_false]
        rw [mark, evl, zero_mul, zero_add, ev_shift, ev_tw]
    · have e1 : run c u m (y :: w) = next c u true (m 0) R := by rw [run]; simp [hR, hs]
      have p1 : ∀ v, pc c u (u :: v) = pc c u v + 0 := fun v => by simp [pc, huc, hc]
      have p2 : ∀ v, pc c u ((u + c) :: v) = pc c u v + 1 := fun v => by simp [pc]
      have yu : y = u ∨ y = u + c := (k_cases hc hu huc y hy).resolve_left fun h => hs (.inr h)
      have fm : ∀ v, v ∈ fam c (y :: w) ↔ v ∈ (fam c w).map (u :: ·) ++ (fam c w).map ((u + c) :: ·) := fun v => by
        rcases yu with rfl | rfl
        · simp [fam, hs]
        · simp only [fam, hs, ite_false, ucc2, List.mem_append]; tauto
      rw [e1]
      constructor
      · intro v hv
        rw [fm, List.mem_append] at hv
        rcases hv with hv | hv
        · obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 v hv'
          have n1 : (u :: v).count (u + c) = v.count (u + c) := List.count_cons_of_ne ucc.2.2.symm
          have n2 : (u :: v).count c = v.count c := List.count_cons_of_ne huc
          refine ⟨?_, by simp [a2], by simp [a3, hu.symm], ?_, ?_, ?_⟩
          · rw [List.sum_cons, a1, p1, pt_u]; simp [next]
          · rw [n2, a4]; simp [next]
          · rw [p1, n1, n2, a5]; omega
          · rw [n1, List.count_cons_self, ← show _ = (next c u true (m 0) R).q from rfl]; simp only [next, ite_true]; omega
        · obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 v hv'
          have n1 : ((u + c) :: v).count u = v.count u := List.count_cons_of_ne ucc.2.2
          have n2 : ((u + c) :: v).count c = v.count c := List.count_cons_of_ne ucc.2.1
          refine ⟨?_, by simp [a2], by simp [a3, ucc.1.symm], ?_, ?_, ?_⟩
          · rw [List.sum_cons, a1, p2, add_assoc, pt_c, pt_u]; simp [next]
          · rw [n2, a4]; simp [next]
          · rw [p2, List.count_cons_self, n2, a5]; omega
          · rw [n1, List.count_cons_self]; simp only [next, ite_true]; omega
      · intro G
        have : ((fam c (y :: w)).map fun v => Th u m v * qs v * G (pc c u v)).sum = (((fam c w).map (u :: ·)).map fun v => Th u m v * qs v * G (pc c u v)).sum +
            (((fam c w).map ((u + c) :: ·)).map fun v => Th u m v * qs v * G (pc c u v)).sum := by
          rcases yu with rfl | rfl
          · simp only [fam, hs, ite_false, List.map_append, List.sum_append]
          · simp only [fam, hs, ite_false, ucc2, List.map_append, List.sum_append]; ring
        rw [this, part (q' := R.q + 1) (a := 0) g1 h2 (fun p => pt_u _ _ _ _) p1, part (q' := R.q + 1) (a := 1) g1 h2 (fun p => by rw [add_assoc, pt_c, pt_u]) p2]
        simp only [next, base, ite_true]
        rw [mark, ev_ad, ev_tw, evl, zero_mul, zero_add, ev_shift, ev_tw]
        rfl

/-! ## All states that occur -/

def altb : List Bool → Bool
  | x :: y :: l => x != y && altb (y :: l)
  | _ => true
def okb (l : List Bool) : Bool := altb l && l.length ≤ 4

theorem okb_tail {x : Bool} {l : List Bool} (h : okb (x :: l)) : okb l := by
  unfold okb at *
  cases l with
  | nil => rfl
  | cons y l => simp [altb] at h ⊢; exact ⟨h.1.2, by omega⟩

/-- The signs as a table. -/
def tab (T : List ℤ) (i p q : ℕ) : ℤ := T.getD (4 * i + 2 * (p % 2) + q % 2) 0

def baseT (T : List ℤ) (sw : Bool) (s : St) : List ℤ :=
  if sw then ad (tw (fun p => tab T 0 p s.q) 0 s.W) (0 :: tw (fun p => tab T 1 p s.q) 0 s.W) else 0 :: tw (fun p => tab T 2 p s.q) 0 s.W

def nextT (T : List ℤ) (sw b : Bool) (s : St) : St :=
  let q := if sw then s.q + 1 else s.q
  { k := if sw then s.k else s.k + 1, q := q, ts := if b then (q % 2 == 0) :: s.ts else s.ts, W := if b then tw (fun p => if p % 2 = 0 then 1 else -1) 0 (baseT T sw s) else baseT T sw s }

/-- The table is right. -/
def Tab (c u : K) (T : List ℤ) : Prop := ∀ p < 2, ∀ q < 2, oq u (pt c u p q) = tab T 0 p q ∧ oq (u + c) (pt c u p q) = tab T 1 p q ∧ oq c (pt c u p q) = tab T 2 p q ∧ th u (pt c u p q) = if p % 2 = 0 then 1 else -1

theorem next_tab {T : List ℤ} (h : Tab c u T) : next c u = nextT T := by
  have r : ∀ p q, pt c u p q = pt c u (p % 2) (q % 2) := fun p q => by simp [pt]
  have r' : ∀ i p q, tab T i p q = tab T i (p % 2) (q % 2) := fun i p q => by simp [tab]
  have h' := fun p q => h (p % 2) (Nat.mod_lt _ (by omega)) (q % 2) (Nat.mod_lt _ (by omega))
  have e1 : ∀ p q, oq u (pt c u p q) = tab T 0 p q := fun p q => by rw [r, r', (h' p q).1]
  have e2 : ∀ p q, oq (u + c) (pt c u p q) = tab T 1 p q := fun p q => by rw [r, r', (h' p q).2.1]
  have e3 : ∀ p q, oq c (pt c u p q) = tab T 2 p q := fun p q => by rw [r, r', (h' p q).2.2.1]
  have e4 : ∀ p q, th u (pt c u p q) = if p % 2 = 0 then 1 else -1 := fun p q => by rw [r, (h' p q).2.2.2, Nat.mod_mod]
  funext sw b s
  simp only [next, nextT, base, baseT, e1, e2, e3, e4]

def states (T : List ℤ) : ℕ → List St
  | 0 => [⟨0, 0, [], [1]⟩]
  | n + 1 => (((states T n).flatMap fun s => [nextT T false false s, nextT T false true s, nextT T true false s, nextT T true true s]).filter fun s => okb s.ts).dedup

theorem run_mem {T : List ℤ} (hT : Tab c u T) (w : List K) : ∀ m : ℕ → Bool, okb (run c u m w).ts → run c u m w ∈ states T w.length := by
  induction w with
  | nil => intro m _; simp [run, states]
  | cons y w ih =>
    intro m h
    have h' : okb (run c u (fun i => m (i + 1)) w).ts := by
      rw [run, next] at h
      simp only at h
      split_ifs at h <;> first | exact okb_tail h | exact h
    rw [List.length_cons, states, List.mem_dedup, List.mem_filter]
    refine ⟨List.mem_flatMap.2 ⟨_, ih _ h', ?_⟩, h⟩
    rw [run, next_tab hT]
    generalize (!decide (y = 0 ∨ y = c)) = a
    generalize m 0 = b
    cases a <;> cases b <;> simp

/-- The finite check. -/
def okSt (s : St) : Bool := s.ts.length != 4 || evl (fun p => mm s.k (p - s.k) (s.q + s.k - p)) 0 s.W == 0

def T1 : List ℤ := [1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1]
theorem tab1 : Tab (1, 0) (0, 1) T1 := by unfold Tab; decide
theorem tab2 : Tab (0, 1) (1, 1) T1 := by unfold Tab; decide
theorem tab3 : Tab (1, 1) (1, 0) T1 := by unfold Tab; decide
theorem check : (states T1 12).all okSt = true := by decide +kernel

end FCT.Riordan
