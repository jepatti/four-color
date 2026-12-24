module

public import Fam.Round
public import FCT.Place

@[expose] public section

/-!
# The same members in another frame

A family can be cut into a run and an end piece in more than one way: the end piece `Q` may also hold the first pentagon of the run that
`P` begins with, or the last one. `Piece.shiftOK` and `Piece.shiftFarOK` compare the two pieces once; `reducible_shift` and `reducible_far`
then carry reducibility from `Q.conf n` to `P.conf (n + 1)` for every `n ≥ 1`.
-/

namespace Fam

open FCT FCT.Map FCT.Dred Equiv

deriving instance DecidableEq for Conf

/-- **A configuration found inside another one**: `σ` numbers the darts of `C'` in `C`. -/
theorem reducible_of_inside {C C' : Conf} (σ : ℕ → ℕ) (S : C'.Spec) (lt : ∀ y < C'.m, σ y < C.m)
    (inj : ∀ y < C'.m, ∀ y' < C'.m, σ y = σ y' → y = y') (hn : ∀ y < C'.m, C.nC (σ y) = σ (C'.nC y))
    (he : ∀ y < C'.m, C'.inner y = true → C.eC (σ y) = σ (C'.eC y)) (h : FCT.Map.Reducible C') : FCT.Map.Reducible C := by
  intro D _ _ G hG o
  refine h D G hG ⟨o.φ ∘ σ, fun y hy y' hy' e => inj y hy y' hy' (o.inj _ (lt y hy) _ (lt y' hy') e), fun y hy => ?_, fun y hy hi => ?_⟩
  · simp only [Function.comp, o.hn _ (lt y hy), hn y hy]
  · have hi' : C'.eC y ≠ y := by simpa [Conf.inner] using hi
    have : C.inner (σ y) = true := by
      simp only [Conf.inner, bne_iff_ne, he y hy hi]
      exact fun e => hi' (inj _ (S.eC_lt y hy) _ hy e)
    simp only [Function.comp, o.he _ (lt y hy) this, he y hy hi]

namespace Piece

variable (P Q : Piece) (π : List ℕ)

/-- the place in the frame `P` of the darts of the frame `Q`: `π` for the darts of the piece, one unit later along the run -/
def shift (y : ℕ) : ℕ := if y < Q.B then π.getD y 0 else P.B + 9 + (y - Q.B)

/-- the other dart of an edge that begins in the piece `P` or in the first unit of its run; `true` adds `9 * n` -/
def shiftE (y : ℕ) : ℕ × Bool :=
  if y < P.B then (if P.e0 y < P.B + 9 then (P.e0 y, false) else (P.e0 y - 9, true))
  else ([P.B + 10, P.a1, P.B + 4, P.B + 7, P.B + 2, P.a5, P.B + 14, P.B + 3, P.B + 8].getD (y - P.B) 0, false)

def shiftC (c : ℕ) : ℕ × Bool :=
  if c < Q.B then (π.getD c 0, false) else if c < Q.B + 9 then (P.B + 9 + (c - Q.B), false) else (P.B + (c - Q.B) - 9, true)

def shiftOK : Bool :=
  decide (π.length = Q.B) && decide π.Nodup &&
  decide (π.getD Q.a0 0 = P.a0 ∧ π.getD Q.a1 0 = P.B ∧ π.getD Q.a5 0 = P.B + 6 ∧ π.getD Q.a6 0 = P.a6) &&
  (List.range Q.B).all fun y => decide (π.getD y 0 < P.B + 9 ∧ nS (π.getD y 0) = π.getD (nS y) 0 ∧
    (Q.e0 y = y ∨ P.shiftE (π.getD y 0) = P.shiftC Q π (Q.e0 y)))

/-- the renumbering, found by walking through the piece from the dart `a0`; `fuel` bounds the walk -/
def walkShift : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, l => l
  | _, [], l => l
  | fuel + 1, (y, x) :: todo, l =>
    if l.any fun p => Nat.beq p.1 y then walkShift fuel todo l else
      let c := Q.e0 y
      walkShift fuel ((nS y, nS x) :: (if c < Q.B ∧ c ≠ y then (c, (P.shiftE x).1) :: todo else todo)) ((y, x) :: l)

def findShift : List ℕ :=
  let l := walkShift P Q (3 * Q.B) [(Q.a0, P.a0)] []
  (List.range Q.B).map fun y => ((l.find? fun p => Nat.beq p.1 y).map Prod.snd).getD 0

variable {P Q π}

theorem shiftE_eq {n y : ℕ} (hn : 1 ≤ n) (hy : y < P.B + 9) :
    P.eS (n + 1) y = (P.shiftE y).1 + if (P.shiftE y).2 then 9 * n else 0 := by
  by_cases h : y < P.B
  · rw [eS_b _ h]
    unfold dec shiftE
    simp only [ite_eq_left h]
    split_ifs <;> simp_all <;> omega
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 9, y = P.u 0 j := ⟨y - P.B, by omega, by unfold u; omega⟩
    rw [eS_u _ hj]
    have e : P.u 0 j - P.B = j := by unfold u; omega
    unfold shiftE
    rw [ite_eq_right h, e]
    interval_cases j <;> simp [unitE, u] <;> omega

theorem shiftC_eq {n c : ℕ} (hn : 1 ≤ n) :
    P.shift Q π (Q.dec n c) = (P.shiftC Q π c).1 + if (P.shiftC Q π c).2 then 9 * n else 0 := by
  unfold dec shift shiftC
  by_cases h1 : c < Q.B
  · simp [h1, show c < Q.B + 9 by omega]
  · by_cases h2 : c < Q.B + 9
    · simp [h1, h2]
    · simp only [h1, h2, ite_false, show ¬ c + 9 * n - 18 < Q.B by omega, ite_true]
      omega

/-- **The two frames describe the same members.** -/
theorem reducible_shift (hP : P.Ok) (hQ : Q.Ok) (h : P.shiftOK Q π = true) {n : ℕ} (hn : 1 ≤ n) (hr : FCT.Map.Reducible (Q.conf n)) :
    FCT.Map.Reducible (P.conf (n + 1)) := by
  simp only [shiftOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hl, hnd⟩, h0, h1, h5, h6⟩, hb⟩ := h
  have b3 := hP.B3
  have q3 := hQ.B3
  have sb : ∀ {y}, y < Q.B → P.shift Q π y = π.getD y 0 := fun h => ite_eq_left h
  have su : ∀ {t j}, P.shift Q π (Q.u t j) = P.u (t + 1) j := by
    intro t j; unfold shift u; rw [ite_eq_right (by omega)]; omega
  have S := (Q.conf n).spec_of_valid (valid hQ hn)
  refine reducible_of_inside (P.shift Q π) S ?_ ?_ ?_ ?_ hr
  · intro y hy
    rw [conf_m] at hy ⊢
    by_cases h : y < Q.B
    · rw [sb h]; have := (hb y h).1; omega
    · unfold shift; rw [ite_eq_right h]; omega
  · intro y hy y' hy' e
    by_cases h : y < Q.B <;> by_cases h' : y' < Q.B
    · rw [sb h, sb h'] at e
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
      exact (List.Nodup.getElem_inj_iff hnd).1 e
    · rw [sb h] at e; have := (hb y h).1; unfold shift at e; rw [ite_eq_right h'] at e; omega
    · rw [sb h'] at e; have := (hb y' h').1; unfold shift at e; rw [ite_eq_right h] at e; omega
    · unfold shift at e; rw [ite_eq_right h, ite_eq_right h'] at e; omega
  · intro y hy
    rw [conf_m] at hy
    have key : nS (P.shift Q π y) = P.shift Q π (nS y) := by
      by_cases h : y < Q.B
      · have h' : nS y < Q.B := by unfold nS; split_ifs <;> omega
        rw [sb h, sb h']; exact (hb y h).2.1
      · obtain ⟨t, _, j, _, rfl⟩ := (cases_dart _ hy).resolve_left h
        rw [su, nS_u hP, nS_u hQ, su]
    have hlt : P.shift Q π y < P.B + 9 * (n + 1) := by
      by_cases h : y < Q.B
      · rw [sb h]; have := (hb y h).1; omega
      · unfold shift; rw [ite_eq_right h]; omega
    rw [nC_eq hlt, nC_eq hy, key]
  · intro y hy hi
    rw [conf_m] at hy
    have hlt : P.shift Q π y < P.B + 9 * (n + 1) := by
      by_cases h : y < Q.B
      · rw [sb h]; have := (hb y h).1; omega
      · unfold shift; rw [ite_eq_right h]; omega
    have hi' : Q.eS n y ≠ y := by simpa [Conf.inner, eC_eq hy] using hi
    rw [eC_eq hlt, eC_eq hy]
    by_cases h : y < Q.B
    · rw [eS_b _ h] at hi' ⊢
      obtain ⟨c1, -, c3⟩ := hb y h
      have : Q.e0 y ≠ y := fun e => hi' (by rw [e]; unfold dec; rw [ite_eq_left (by omega)])
      rw [sb h, shiftE_eq hn c1, shiftC_eq hn, c3.resolve_left this]
    · obtain ⟨t, ht, j, hj, rfl⟩ := (cases_dart _ hy).resolve_left h
      rw [su, eS_u _ hj, eS_u _ hj]
      have a0 := hQ.a0_lt; have a1 := hQ.a1_lt; have a5 := hQ.a5_lt; have a6 := hQ.a6_lt
      have e1 : (t + 1 + 1 = n + 1) = (t + 1 = n) := by simp
      interval_cases j <;> simp only [unitE, e1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      · split_ifs
        · rw [sb a0, h0]
        · rw [su]
      · split_ifs with h
        · subst h; rw [sb a1, h1]; rfl
        · rw [su, show t - 1 + 1 = t by omega]
      · rw [su]
      · rw [su]
      · rw [su]
      · split_ifs with h
        · subst h; rw [sb a5, h5]; rfl
        · rw [su, show t - 1 + 1 = t by omega]
      · split_ifs
        · rw [sb a6, h6]
        · rw [su]
      · rw [su]
      · rw [su]

/-! ### One pentagon less at the far end of the run -/

variable (P Q π)

/-- the place in the frame `P` of the darts of the frame `Q`: `π` for the darts of the piece, as darts of the second member of `P` -/
def farS (n y : ℕ) : ℕ := if y < Q.B then P.dec (n + 1) (π.getD y 0) else P.B + (y - Q.B)

def shiftFarOK : Bool :=
  decide (π.length = Q.B) && decide π.Nodup &&
  decide (π.getD Q.a0 0 = P.B + 10 ∧ π.getD Q.a1 0 = P.a1 ∧ π.getD Q.a5 0 = P.a5 ∧ π.getD Q.a6 0 = P.B + 14) &&
  (List.range Q.B).all fun y => decide ((π.getD y 0 < P.B ∨ P.B + 9 ≤ π.getD y 0 ∧ π.getD y 0 < P.B + 18) ∧ nS (π.getD y 0) = π.getD (nS y) 0 ∧
    (Q.e0 y = y ∨ Q.B ≤ Q.e0 y ∨ P.plain (π.getD y 0) = true ∧ P.eS 2 (π.getD y 0) = π.getD (Q.e0 y) 0))

/-- the renumbering, found by walking through the piece from the dart `a1` -/
def walkFar : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, l => l
  | _, [], l => l
  | fuel + 1, (y, x) :: todo, l =>
    if l.any fun p => Nat.beq p.1 y then walkFar fuel todo l else
      let c := Q.e0 y
      walkFar fuel ((nS y, nS x) :: (if c < Q.B ∧ c ≠ y then (c, P.eS 2 x) :: todo else todo)) ((y, x) :: l)

def findFar : List ℕ :=
  let l := walkFar P Q (3 * Q.B) [(Q.a1, P.a1)] []
  (List.range Q.B).map fun y => ((l.find? fun p => Nat.beq p.1 y).map Prod.snd).getD 0

variable {P Q π}

/-- **The two frames describe the same members**, one pentagon taken from the far end of the run. -/
theorem reducible_far (hP : P.Ok) (hQ : Q.Ok) (h : P.shiftFarOK Q π = true) {n : ℕ} (hn : 1 ≤ n) (hr : FCT.Map.Reducible (Q.conf n)) :
    FCT.Map.Reducible (P.conf (n + 1)) := by
  simp only [shiftFarOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hl, hnd⟩, h0, h1, h5, h6⟩, hb⟩ := h
  have b3 := hP.B3
  have q3 := hQ.B3
  have hn2 : 2 ≤ n + 1 := by omega
  have sb : ∀ {y}, y < Q.B → farS P Q π n y = P.dec (n + 1) (π.getD y 0) := fun h => ite_eq_left h
  have su : ∀ {t j}, farS P Q π n (Q.u t j) = P.u t j := by
    intro t j; unfold farS u; rw [ite_eq_right (by omega)]; omega
  have rng : ∀ {y}, y < Q.B → farS P Q π n y < P.B ∨ P.B + 9 * n ≤ farS P Q π n y ∧ farS P Q π n y < P.B + 9 * (n + 1) := by
    intro y h; rw [sb h]; have := (hb y h).1; unfold dec; split_ifs <;> omega
  have S := (Q.conf n).spec_of_valid (valid hQ hn)
  have hlt : ∀ y < Q.B + 9 * n, farS P Q π n y < P.B + 9 * (n + 1) := by
    intro y hy
    by_cases h : y < Q.B
    · have := rng h; omega
    · unfold farS; rw [ite_eq_right h]; omega
  have key : ∀ y < Q.B + 9 * n, nS (farS P Q π n y) = farS P Q π n (nS y) := by
    intro y hy
    by_cases h : y < Q.B
    · have h' : nS y < Q.B := by unfold nS; split_ifs <;> omega
      rw [sb h, sb h', ← (hb y h).2.1]
      have := (hb y h).1
      unfold nS dec; split_ifs <;> omega
    · obtain ⟨t, _, j, _, rfl⟩ := (cases_dart _ hy).resolve_left h
      rw [su, nS_u hP, nS_u hQ, su]
  refine reducible_of_inside (farS P Q π n) S (fun y hy => ?_) ?_ (fun y hy => ?_) ?_ hr
  · rw [conf_m] at hy ⊢; exact hlt y hy
  · intro y hy y' hy' e
    rw [conf_m] at hy hy'
    by_cases h : y < Q.B <;> by_cases h' : y' < Q.B
    · have r1 := (hb y h).1; have r2 := (hb y' h').1
      rw [sb h, sb h'] at e
      have e := dec_inj hP hn2 (by omega) (by omega) e
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
      exact (List.Nodup.getElem_inj_iff hnd).1 e
    · have := rng h; rw [e] at this; unfold farS at this; rw [ite_eq_right h'] at this; omega
    · have := rng h'; rw [← e] at this; unfold farS at this; rw [ite_eq_right h] at this; omega
    · unfold farS at e; rw [ite_eq_right h, ite_eq_right h'] at e; omega
  · rw [conf_m] at hy
    rw [nC_eq (hlt y hy), nC_eq hy, key y hy]
  · intro y hy hi
    rw [conf_m] at hy
    have hi' : Q.eS n y ≠ y := by simpa [Conf.inner, eC_eq hy] using hi
    rw [eC_eq (hlt y hy), eC_eq hy]
    have b1 := hP.a1_lt; have b5 := hP.a5_lt
    have d0 : ∀ {c}, c < P.B → P.dec (n + 1) c = c := fun h => by unfold dec; rw [ite_eq_left (by omega)]
    have d1 : ∀ {j}, P.dec (n + 1) (P.B + 9 + j) = P.u n j := by intro j; unfold dec u; rw [ite_eq_right (by omega)]; omega
    by_cases h : y < Q.B
    · rcases base_cases hQ hn h with ⟨g1, g2, -⟩ | ⟨rfl, -, g2⟩ | ⟨rfl, -, g2⟩ | ⟨rfl, -, g2⟩ | ⟨rfl, -, g2⟩
      · rw [g2] at hi' ⊢
        obtain ⟨-, -, c3⟩ := hb y h
        obtain ⟨p1, p2⟩ := (c3.resolve_left hi').resolve_left (by omega)
        rw [sb h, sb g1, (eS_dec hP hn2 p1).1, p2]
      · rw [g2, su, sb h, h1, d0 b1, e_a1 hP (by omega)]
      · rw [g2, su, sb h, h5, d0 b5, e_a5 hP (by omega)]
      · rw [g2, su, sb h, h0, show P.B + 10 = P.B + 9 + 1 by omega, d1, eS_u _ (by omega)]
        simp only [unitE]; rw [ite_eq_right (by omega)]
      · rw [g2, su, sb h, h6, show P.B + 14 = P.B + 9 + 5 by omega, d1, eS_u _ (by omega)]
        simp only [unitE]; rw [ite_eq_right (by omega)]
    · obtain ⟨t, ht, j, hj, rfl⟩ := (cases_dart _ hy).resolve_left h
      rw [su, eS_u _ hj, eS_u _ hj]
      have a0 := hQ.a0_lt; have a1 := hQ.a1_lt; have a5 := hQ.a5_lt; have a6 := hQ.a6_lt
      have ne : ¬ t + 1 = n + 1 := by omega
      interval_cases j <;> simp only [unitE, ite_eq_right ne]
      · split_ifs with e
        · rw [sb a0, h0, show P.B + 10 = P.B + 9 + 1 by omega, d1, e]
        · rw [su]
      · split_ifs
        · rw [sb a1, h1, d0 b1]
        · rw [su]
      · rw [su]
      · rw [su]
      · rw [su]
      · split_ifs
        · rw [sb a5, h5, d0 b5]
        · rw [su]
      · split_ifs with e
        · rw [sb a6, h6, show P.B + 14 = P.B + 9 + 5 by omega, d1, e]
        · rw [su]
      · rw [su]
      · rw [su]

end Piece
end Fam
