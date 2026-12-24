module

public import Fam.StripSpec

@[expose] public section

/-!
# What a member of a family looks like

`C.Around y w` says in plain terms what lies round the inner face of the dart `y`: it has `w.length` sides, and the faces met on the way round it
have the sizes in the list `w`, where `0` stands for a ring face. `around_of` checks it for one configuration, `Piece.hub_of` and `Piece.around_of`
for all members of a family at once.
-/

namespace FCT.Dred.Conf

variable (C : Conf)

/-- number of sides of the face of the dart `y` -/
noncomputable def size (y : ℕ) : ℕ := Function.minimalPeriod C.fC y

/-- the dart on the other side of side `i` of the face of `y`, counted from `y` -/
def across (y i : ℕ) : ℕ := C.eC (C.fC^[i] y)

/-- **The faces round the face of `y` have the sizes `w`**, `0` for a ring face. -/
def Around (y : ℕ) (w : List ℕ) : Prop :=
  y < C.m ∧ C.k ≤ C.face y ∧ C.size y = w.length ∧
  ∀ i < w.length, if C.face (C.across y i) < C.k then w.getD i 0 = 0 else w.getD i 0 = C.size (C.across y i)

variable {C}

theorem cycle {f : ℕ → ℕ} {y : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (h : ∀ i < d, f (y i) = if i + 1 = d then y 0 else y (i + 1))
    (inj : ∀ i < d, 0 < i → y i ≠ y 0) : (∀ i < d, f^[i] (y 0) = y i) ∧ Function.minimalPeriod f (y 0) = d := by
  have hi : ∀ i < d, f^[i] (y 0) = y i := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [Function.iterate_succ_apply', ih (by omega), h i (by omega), ite_eq_right (by omega)]
  have hp : Function.IsPeriodicPt f d (y 0) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    show f^[e + 1] (y 0) = y 0
    rw [Function.iterate_succ_apply', hi e (by omega), h e (by omega), ite_eq_left rfl]
  refine ⟨hi, le_antisymm (hp.minimalPeriod_le hd) (not_lt.1 fun hl => ?_)⟩
  have h0 := hp.minimalPeriod_pos hd
  exact inj _ hl h0 ((hi _ hl).symm.trans (Function.isPeriodicPt_minimalPeriod f (y 0)))

/-- `d` steps of `f` lead back to `y`, no fewer do -/
def loop (f : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | 1, y, z => Nat.beq (f z) y
  | d + 1, y, z => let z' := f z; !(Nat.beq z' y) && loop f d y z'

theorem loop_spec {f : ℕ → ℕ} {y : ℕ} : ∀ {d z}, loop f d y z = true → 0 < d ∧ f^[d] z = y ∧ ∀ i < d, 0 < i → f^[i] z ≠ y
  | 0, _, h => by simp [loop] at h
  | 1, z, h => ⟨one_pos, Nat.eq_of_beq_eq_true h, fun i h h' => by omega⟩
  | d + 2, z, h => by
    simp only [loop, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨-, h2, h3⟩ := loop_spec h.2
    refine ⟨by omega, by rw [Function.iterate_succ_apply]; exact h2, fun i hi h0 => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos i with rfl | h0'
    · exact Nat.ne_of_beq_eq_false h.1
    · exact h3 i (by omega) h0'

theorem period_of_loop {f : ℕ → ℕ} {y d : ℕ} (h : loop f d y y = true) : Function.minimalPeriod f y = d := by
  obtain ⟨h0, h1, h2⟩ := loop_spec h
  refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le h0 h1) (not_lt.1 fun hl => ?_)
  exact h2 _ hl (Function.IsPeriodicPt.minimalPeriod_pos h0 h1) (Function.isPeriodicPt_minimalPeriod f y)

/-- the check for one configuration -/
def aroundOK (C : Conf) (y : ℕ) (w : List ℕ) : Bool :=
  Nat.blt y C.m && Nat.ble C.k (C.face y) && loop C.fC w.length y y &&
  (List.range w.length).all fun i => let z := C.across y i
    bif Nat.blt (C.face z) C.k then Nat.beq (w.getD i 0) 0 else loop C.fC (w.getD i 0) z z

theorem around_of {y : ℕ} {w : List ℕ} (h : C.aroundOK y w = true) : C.Around y w := by
  simp only [aroundOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := h
  refine ⟨h1, h2, period_of_loop h3, fun i hi => ?_⟩
  have := h5 i hi
  by_cases hk : C.face (C.across y i) < C.k
  · simp only [show Nat.blt _ _ = true from Nat.ble_eq_true_of_le hk, Bool.cond_true] at this
    rw [ite_eq_left hk, Nat.eq_of_beq_eq_true this]
  · simp only [show Nat.blt (C.face (C.across y i)) C.k = false from Bool.eq_false_iff.2 fun h => hk (Nat.le_of_ble_eq_true h), Bool.cond_false] at this
    rw [ite_eq_right hk]; exact (period_of_loop this).symm

end FCT.Dred.Conf

namespace Fam.Piece

open FCT FCT.Dred FCT.Dred.Conf

variable {P : Piece}

/-- one step along a face in the second member, whose darts are the darts of the piece and of the first and the last unit of the run -/
def st (P : Piece) (c : ℕ) : ℕ := niS (P.eS 2 c)

/-- the steps from `c` that are the same in every member -/
def plain (P : Piece) (c : ℕ) : Bool := decide (c < P.B + 18 ∧ c ≠ P.B ∧ c ≠ P.B + 6 ∧ c ≠ P.B + 10 ∧ c ≠ P.B + 14)

/-- the face of `c` has `d` sides in every member -/
def sizeOK (P : Piece) (d c : ℕ) : Bool := (List.range d).all (fun i => P.plain (P.st^[i] c)) && loop P.st d c c

/-- the check for the hub in all members: `w` is the list of the sizes round the hub before the run -/
def hubOK (P : Piece) (w : List ℕ) : Bool :=
  let c := niS P.a0
  P.sizeOK 5 (P.B + 1) && P.sizeOK 5 P.a0 && Nat.blt 0 w.length && Nat.beq (P.st^[w.length] c) P.a1 &&
  (List.range w.length).all fun i => let y := P.st^[i] c; let z := P.e0 y
    decide (y < P.B ∧ z < P.B ∧ y ≠ P.a1 ∧ (0 < i → y ≠ c)) && bif Nat.ble (P.f0 z) (P.l + 5) then Nat.beq (w.getD i 0) 0 else P.sizeOK (w.getD i 0) z

/-- the check for another face, that of the dart `c` of the piece; `none` stands for the hub -/
def aroundOK (P : Piece) (c : ℕ) (w : List (Option ℕ)) : Bool :=
  decide (c < P.B ∧ P.l + 5 < P.f0 c) && P.sizeOK w.length c &&
  (List.range w.length).all fun i => let y := P.st^[i] c; let z := P.e0 y
    decide (y < P.B ∧ z < P.B) && match w.getD i none with
      | none => Nat.beq (P.f0 z) (P.l + 9)
      | some s => bif Nat.ble (P.f0 z) (P.l + 5) then Nat.beq s 0 else P.sizeOK s z

/-- the way to side `i` stays in the piece -/
def acrossOK (P : Piece) (c i : ℕ) : Bool := (List.range (i + 1)).all fun j => decide (P.st^[j] c < P.B ∧ P.e0 (P.st^[j] c) < P.B)

section
variable (hP : P.Ok) {n : ℕ} (hn : 2 ≤ n)
include hP hn

theorem dec_lt {c : ℕ} (hc : c < P.B + 18) : P.dec n c < P.B + 9 * n := by unfold dec; split_ifs <;> omega

theorem dec_inj {c d : ℕ} (hc : c < P.B + 18) (hd : d < P.B + 18) (h : P.dec n c = P.dec n d) : c = d := by
  unfold dec at h; split_ifs at h <;> omega

theorem niS_dec (c : ℕ) : niS (P.dec n c) = P.dec n (niS c) := by
  have := hP.B3
  unfold niS dec; split_ifs <;> omega

theorem eS_dec {c : ℕ} (hc : P.plain c = true) : P.eS n (P.dec n c) = P.dec n (P.eS 2 c) ∧ P.eS 2 c < P.B + 18 := by
  simp only [plain, decide_eq_true_eq] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  by_cases hb : c < P.B
  · have e0 : P.dec n c = c := by unfold dec; rw [ite_eq_left (by omega)]
    have e2 : P.eS 2 c = P.e0 c := by rw [eS_b 2 hb]; unfold dec; split_ifs <;> omega
    rw [e0, eS_b n hb, e2]
    refine ⟨rfl, ?_⟩
    rcases hP.edge c hb with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · have b1 := hP.a1_lt; have b2 := hP.a5_lt; have b3 := hP.a0_lt; have b4 := hP.a6_lt
    by_cases hc9 : c < P.B + 9
    · obtain ⟨j, rfl⟩ : ∃ j, c = P.B + j := ⟨c - P.B, by omega⟩
      have e0 : P.dec n (P.B + j) = P.u 0 j := by unfold dec u; rw [ite_eq_left (by omega)]; omega
      have e1 : P.B + j = P.u 0 j := by unfold u; omega
      rw [e0, eS_u n (by omega), e1, eS_u 2 (by omega)]
      have hj : j < 9 := by omega
      interval_cases j <;> simp [unitE, u, dec] at * <;> (try split_ifs) <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, c = P.B + 9 + j := ⟨c - P.B - 9, by omega⟩
      have e0 : P.dec n (P.B + 9 + j) = P.u (n - 1) j := by unfold dec u; rw [ite_eq_right (by omega)]; omega
      have e1 : P.B + 9 + j = P.u 1 j := by unfold u; omega
      rw [e0, eS_u n (by omega), e1, eS_u 2 (by omega)]
      have hj : j < 9 := by omega
      have h1' : n - 1 + 1 = n := by omega
      have h2' : n - 1 ≠ 0 := by omega
      interval_cases j <;> simp [unitE, u, dec, h1', h2'] at * <;> (try split_ifs) <;> omega

theorem fC_dec {c : ℕ} (hc : P.plain c = true) : (P.conf n).fC (P.dec n c) = P.dec n (P.st c) := by
  have h := eS_dec hP hn hc
  have hc' : c < P.B + 18 := by simp only [plain, decide_eq_true_eq] at hc; exact hc.1
  unfold Conf.fC st
  rw [eC_eq (dec_lt hP hn hc'), h.1, ni_eq (dec_lt hP hn h.2), niS_dec hP hn]

theorem size_dec {d c : ℕ} (h : P.sizeOK d c = true) : (P.conf n).size (P.dec n c) = d := by
  simp only [sizeOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h0, h3, h4⟩ := loop_spec h2
  have hl : ∀ i < d, P.st^[i] c < P.B + 18 := fun i hi => by
    have := h1 i hi; simp only [plain, decide_eq_true_eq] at this; exact this.1
  refine (cycle (f := (P.conf n).fC) (y := fun i => P.dec n (P.st^[i] c)) h0 (fun i hi => ?_) fun i hi h0' e => ?_).2
  · show (P.conf n).fC (P.dec n (P.st^[i] c)) = _
    rw [fC_dec hP hn (h1 i hi), ← Function.iterate_succ_apply' P.st]
    split_ifs with hd
    · rw [show i.succ = d from hd, h3]; rfl
    · rfl
  · exact h4 i hi h0' (dec_inj hP hn (hl i hi) (hl 0 h0) e)

theorem size_run {t : ℕ} (h0 : 0 < t) (ht : t < n) : (P.conf n).size (P.u t 1) = 5 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have st : ∀ t < n, ∀ j < 9, ∀ t' < n, ∀ j' < 9, P.unitE n t j = P.u t' j' → (P.conf n).fC (P.u t j) = P.u t' (niS j') := by
    intro t ht j hj t' ht' j' hj' e
    unfold Conf.fC
    rw [eC_eq (u_lt ht hj), eS_u n hj, e, ni_eq (u_lt ht' hj'), niS_u hP]
  refine (cycle (f := (P.conf n).fC) (d := 5) (y := fun i => if i = 0 then P.u (s + 1) 1 else if i = 1 then P.u s 2 else if i = 2 then P.u s 3
    else if i = 3 then P.u s 6 else P.u (s + 1) 4) (by omega) (fun i hi => ?_) fun i hi h0' e => ?_).2
  · interval_cases i
    · exact st (s + 1) ht 1 (by omega) s (by omega) 0 (by omega) (by simp [unitE])
    · exact st s (by omega) 2 (by omega) s (by omega) 4 (by omega) (by simp [unitE])
    · exact st s (by omega) 3 (by omega) s (by omega) 7 (by omega) (by simp [unitE])
    · exact st s (by omega) 6 (by omega) (s + 1) ht 5 (by omega) (by simp [unitE]; omega)
    · exact st (s + 1) ht 4 (by omega) (s + 1) ht 2 (by omega) (by simp [unitE])
  · unfold u at e
    interval_cases i <;> simp at e <;> omega

theorem size_b {d c : ℕ} (hc : c < P.B) (h : P.sizeOK d c = true) : (P.conf n).size c = d := by
  have := size_dec hP hn h; rwa [show P.dec n c = c by unfold dec; rw [ite_eq_left (by omega)]] at this

theorem fC_b {y : ℕ} (hy : y < P.B) : (P.conf n).fC y = niS (P.eS n y) := by
  unfold Conf.fC; rw [eC_eq (by omega), ni_eq (edge_cases hP (by omega) (by omega)).1]

/-- the darts round the hub, from the one after the run -/
theorem hub_walk {h : ℕ} (h3 : 0 < h) (h4 : P.st^[h] (niS P.a0) = P.a1)
    (h6 : ∀ i < h, P.st^[i] (niS P.a0) < P.B ∧ P.e0 (P.st^[i] (niS P.a0)) < P.B ∧ P.st^[i] (niS P.a0) ≠ P.a1 ∧
      (0 < i → P.st^[i] (niS P.a0) ≠ niS P.a0)) :
    (∀ i < h, (P.conf n).fC^[i] (niS P.a0) = P.st^[i] (niS P.a0)) ∧ (P.conf n).fC^[h] (niS P.a0) = P.a1 ∧
    (∀ t < n, (P.conf n).fC^[h + 1 + t] (niS P.a0) = P.u t 0) ∧ (P.conf n).size (niS P.a0) = h + (n + 1) := by
  have hn1 : 1 ≤ n := by omega
  have b1 := hP.a1_lt; have b3 := hP.a0_lt
  let z : ℕ → ℕ := fun i => if i < h then P.st^[i] (niS P.a0) else if i = h then P.a1 else P.u (i - h - 1) 0
  have z0 : z 0 = niS P.a0 := by simp only [z]; rw [ite_eq_left h3]; rfl
  have hst : ∀ y, y < P.B → P.e0 y < P.B → P.st y = niS (P.e0 y) := fun y hy h => by unfold st; rw [e_in hy h]
  have hc := cycle (f := (P.conf n).fC) (d := h + (n + 1)) (y := z) (by omega) (fun i hi => by
    rcases Nat.lt_trichotomy i h with hi' | rfl | hi'
    · rw [ite_eq_right (by omega)]
      have hj := h6 i hi'
      simp only [z]
      rw [ite_eq_left hi', fC_b hP hn hj.1, e_in hj.1 hj.2.1, ← hst _ hj.1 hj.2.1, ← Function.iterate_succ_apply' P.st]
      by_cases hd : i + 1 < h
      · rw [ite_eq_left hd]
      · rw [ite_eq_right hd, ite_eq_left (by omega), show i.succ = h by omega, h4]
    · rw [ite_eq_right (by omega)]
      simp only [z]
      rw [ite_eq_right (by omega), ite_eq_left trivial, ite_eq_right (by omega), ite_eq_right (by omega), fC_b hP hn b1, e_a1 hP hn1, niS_u hP]
      simp [niS]
    · obtain ⟨t, rfl⟩ : ∃ t, i = h + 1 + t := ⟨i - h - 1, by omega⟩
      have e1 : z (h + 1 + t) = P.u t 0 := by
        simp only [z]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
      rw [e1]
      unfold Conf.fC
      split_ifs with hd
      · have e : P.unitE n t 0 = P.a0 := by simp only [unitE]; rw [ite_eq_left (by omega)]
        rw [eC_eq (u_lt (by omega) (by omega)), eS_u n (by omega), e, ni_eq (by omega), z0]
      · have e : P.unitE n t 0 = P.u (t + 1) 1 := by simp only [unitE]; rw [ite_eq_right (by omega)]
        rw [eC_eq (u_lt (by omega) (by omega)), eS_u n (by omega), e, ni_eq (u_lt (by omega) (by omega)), niS_u hP]
        simp only [z]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp only [niS]; congr 1; omega) (fun i hi h0 e => by
    rw [z0] at e
    have b0 := ni_lt hP hn1 b3
    simp only [z] at e
    split_ifs at e with h1 h2
    · exact (h6 i h1).2.2.2 h0 e
    · exact (h6 0 h3).2.2.1 e.symm
    · have := u_ge (P := P) (t := i - h - 1) (j := 0); omega)
  rw [z0] at hc
  refine ⟨fun i hi => ?_, ?_, fun t ht => ?_, hc.2⟩
  · rw [hc.1 i (by omega)]; simp only [z]; rw [ite_eq_left hi]
  · rw [hc.1 h (by omega)]; simp only [z]; simp
  · rw [hc.1 _ (by omega)]; simp only [z]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega

theorem behind_b {z s : ℕ} (hz : z < P.B)
    (h : (bif Nat.ble (P.f0 z) (P.l + 5) then Nat.beq s 0 else P.sizeOK s z) = true) :
    if (P.conf n).face z < (P.conf n).k then s = 0 else s = (P.conf n).size z := by
  have ha := hP.a_le
  have hc := hP.code _ hz
  rw [conf_k, face_eq (by omega), fS_b n hz]
  by_cases hb : P.f0 z ≤ P.l + 5
  · rw [Nat.ble_eq_true_of_le hb, Bool.cond_true] at h
    rw [ite_eq_left (by unfold lab k; split_ifs <;> omega)]; exact Nat.eq_of_beq_eq_true h
  · rw [show Nat.ble (P.f0 z) (P.l + 5) = false from Bool.eq_false_iff.2 fun h => hb (Nat.le_of_ble_eq_true h), Bool.cond_false] at h
    rw [ite_eq_right (by unfold lab p0 k; split_ifs <;> omega)]; exact (size_b hP hn hz h).symm

/-- **What lies round the hub in the member `n`**: the faces `w`, then the `n + 1` pentagons of the run. -/
theorem hub_of {w : List ℕ} (h : P.hubOK w = true) : (P.conf n).Around (niS P.a0) (w ++ List.replicate (n + 1) 5) := by
  simp only [hubOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩ := h
  obtain ⟨w1, w2, w3, w4⟩ := hub_walk hP hn h3 (Nat.eq_of_beq_eq_true h4) fun i hi => (h6 i hi).1
  have hn1 : 1 ≤ n := by omega
  have b1 := hP.a1_lt; have b3 := hP.a0_lt; have b0 := ni_lt hP hn1 b3
  have hl : (w ++ List.replicate (n + 1) 5).length = w.length + (n + 1) := by simp
  have five : ∀ i < n + 1, (List.replicate (n + 1) 5).getD i 0 = 5 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
  have pent : ∀ x, x < P.B + 9 * n → P.k n ≤ P.fS n x → (P.conf n).size x = 5 →
      if (P.conf n).face x < (P.conf n).k then 5 = 0 else 5 = (P.conf n).size x := fun x hx h h' => by
    rw [conf_k, face_eq hx, ite_eq_right (by omega), h']
  have hk : P.k n ≤ P.p0 n := by unfold k p0; omega
  have run : ∀ t < n, if (P.conf n).face (P.u t 1) < (P.conf n).k then 5 = 0 else 5 = (P.conf n).size (P.u t 1) := fun t ht =>
    pent _ (u_lt ht (by omega)) (by rw [fS_u n (by omega)]; simp only [unitF]; omega) (by
      rcases Nat.eq_zero_or_pos t with rfl | h0
      · have := size_dec hP hn h1; rwa [show P.dec n (P.B + 1) = P.u 0 1 by unfold dec u; rw [ite_eq_left (by omega)]] at this
      · exact size_run hP hn h0 ht)
  refine ⟨by rw [conf_m]; omega, ?_, by rw [hl]; exact w4, fun i hi => ?_⟩
  · rw [conf_k, face_eq (by omega), fS_b n b0, hP.n0, lab_hub]
  · rw [hl] at hi
    unfold across
    rcases Nat.lt_trichotomy i w.length with hi' | rfl | hi'
    · obtain ⟨⟨g1, g2, -⟩, g3⟩ := h6 i hi'
      rw [w1 i hi', eC_eq (by omega), e_in g1 g2, List.getD_append _ _ _ _ hi']
      exact behind_b hP hn g2 g3
    · rw [w2, eC_eq (by omega), e_a1 hP hn1, List.getD_append_right _ _ _ _ le_rfl, five _ (by omega)]
      exact run 0 (by omega)
    · obtain ⟨t, rfl⟩ : ∃ t, i = w.length + 1 + t := ⟨i - w.length - 1, by omega⟩
      rw [w3 t (by omega), eC_eq (u_lt (by omega) (by omega)), eS_u n (by omega), List.getD_append_right _ _ _ _ (by omega),
        five _ (by omega)]
      by_cases hin : t + 1 = n
      · have e : P.unitE n t 0 = P.a0 := by simp only [unitE]; rw [ite_eq_left hin]
        have e6 : P.f0 P.a0 = P.l + 6 := by
          rcases hP.edge _ b3 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ <;> first | exact h | (have := hP.e_a0; omega)
        rw [e]
        exact pent _ (by omega) (by rw [fS_b _ b3, e6, lab_pn]; omega) (size_b hP hn b3 h2)
      · have e : P.unitE n t 0 = P.u (t + 1) 1 := by simp only [unitE]; rw [ite_eq_right hin]
        rw [e]; exact run (t + 1) (by omega)

/-- every dart on the way round the hub sees the whole hub -/
theorem hub_size {w : List ℕ} (h : P.hubOK w = true) {j : ℕ} (hj : j < w.length) : (P.conf n).size (P.st^[j] (niS P.a0)) = w.length + (n + 1) := by
  simp only [hubOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, h3⟩, h4⟩, h6⟩ := h
  obtain ⟨w1, -, -, w4⟩ := hub_walk hP hn h3 (Nat.eq_of_beq_eq_true h4) fun i hi => (h6 i hi).1
  rw [← w1 j hj, ← w4]
  exact Function.minimalPeriod_apply_iterate (Function.minimalPeriod_pos_iff_mem_periodicPts.1 (by unfold Conf.size at w4; omega)) j

/-- the face behind side `i` is seen by the same dart in every member -/
theorem across_of {c i : ℕ} (h : P.acrossOK c i = true) : (P.conf n).across c i = P.e0 (P.st^[i] c) := by
  simp only [acrossOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hi : ∀ j ≤ i, (P.conf n).fC^[j] c = P.st^[j] c := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      obtain ⟨g1, g2⟩ := h j (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      rw [fC_b hP hn g1, e_in g1 g2, show P.st (P.st^[j] c) = niS (P.eS 2 (P.st^[j] c)) from rfl, e_in g1 g2]
  obtain ⟨g1, g2⟩ := h i (by omega)
  unfold across; rw [hi i le_rfl, eC_eq (by omega), e_in g1 g2]

/-- **What lies round another face of the end piece**, that of the dart `c`, in the member `n` with a hub of `N` sides. -/
theorem around_of {c N : ℕ} {w : List (Option ℕ)} (h : P.aroundOK c w = true) 
    (hN : ∀ i < w.length, w[i]? = some none → (P.conf n).size (P.e0 (P.st^[i] c)) = N) :
    (P.conf n).Around c (w.map (·.getD N)) := by
  simp only [aroundOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨c1, c2⟩, h1⟩, h2⟩ := h
  have ha := hP.a_le
  have hst : ∀ y, y < P.B → P.e0 y < P.B → (P.conf n).fC y = P.st y := fun y hy h => by
    unfold st; rw [fC_b hP hn hy, e_in hy h, e_in hy h]
  have hi : ∀ i < w.length, (P.conf n).fC^[i] c = P.st^[i] c := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), hst _ (h2 i (by omega)).1.1 (h2 i (by omega)).1.2]
  have hcd := hP.code _ c1
  refine ⟨by rw [conf_m]; omega, ?_, by rw [List.length_map]; exact size_b hP hn c1 h1, fun i hi' => ?_⟩
  · rw [conf_k, face_eq (by omega), fS_b n c1]; unfold lab p0 k; split_ifs <;> omega
  · rw [List.length_map] at hi'
    obtain ⟨⟨g1, g2⟩, g3⟩ := h2 i hi'
    unfold across
    rw [hi i hi', eC_eq (by omega), e_in g1 g2]
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
    rw [List.getD_eq_getElem _ _ hi'] at g3
    have hN' := hN i hi'
    rw [List.getElem?_eq_getElem hi'] at hN'
    generalize w[i] = o at g3 hN' ⊢
    cases o with
    | some s => exact behind_b hP hn g2 g3
    | none =>
      have g3 := Nat.eq_of_beq_eq_true g3
      rw [conf_k, face_eq (by omega), fS_b n g2, g3, lab_hub, ite_eq_right (by omega)]
      exact (hN' rfl).symm

end

end Fam.Piece
