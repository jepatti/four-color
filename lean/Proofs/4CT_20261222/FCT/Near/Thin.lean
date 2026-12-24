module

public import FCT.Near.Sound

@[expose] public section

/-!
# The conditions on a configuration, computed

`thin c nF` checks `Thin C` from the packed tables of `C`: the darts of every face form one walk, a neighbor matrix
(one row of 64 bits per face) gives the ring faces with at most four kernel neighbors and the distances between faces.
No certificates.
-/
namespace FCT.Near
open FCT.Dred FCT.Map Function

namespace Fn
variable (c : Fn)

/-- every dart lies on one walk per face; `K` darts seen, `Q` faces seen -/
def faces : List ℕ → ℕ → ℕ → Option ℕ
  | [], K, _ => some K
  | r :: l, K, Q => bif has K r then faces l K Q else
    let ring := Nat.blt (c.F r) c.k
    let s := bif ring then c.back c.m r else r
    let W := c.run s c.m s
    bif c.closes s ring W && !has Q (c.F r) && Nat.beq (c.F s) (c.F r) && (ring || Nat.beq W.length (c.len (c.F r))) then
      match c.put K W with
      | none => none
      | some K' => faces l K' (Nat.lor Q (Nat.shiftLeft 1 (c.F r)))
    else none

/-- the neighbor matrix -/
def mat : List ℕ → ℕ
  | [] => 0
  | y :: l => bif c.inner y then Nat.lor (mat l) (Nat.shiftLeft 1 (Nat.add (Nat.mul 64 (c.F y)) (c.F (c.e y)))) else mat l

/-- the conditions at one dart -/
def dartOK (y : ℕ) : Bool :=
  Nat.beq (c.n (c.n (c.n y))) y && !Nat.beq (c.F (c.n y)) (c.F y) &&
  (Nat.ble c.k (c.F y) || Nat.ble c.k (c.F (c.n y)) || Nat.ble c.k (c.F (c.n (c.n y)))) &&
  (c.inner y || c.inner (c.n y) && c.inner (c.n (c.n y)))
end Fn

/-- row `P` of a matrix -/
def row (M P : ℕ) : ℕ := Nat.land (Nat.shiftRight M (Nat.mul 64 P)) 18446744073709551615

/-- at most `j` bits -/
def few : ℕ → ℕ → Bool
  | 0, x => Nat.beq x 0
  | j + 1, x => Nat.beq x 0 || few j (Nat.xor x (Nat.shiftLeft 1 (Nat.log2 x)))

/-- the faces next to the kernel faces of `R` -/
def grow (M R : ℕ) : List ℕ → ℕ
  | [] => R
  | Q :: l => bif has R Q then Nat.lor (grow M R l) (row M Q) else grow M R l

/-- all faces but `P` are reached in at most `t` more steps -/
def reach (M nF P : ℕ) (kl : List ℕ) : ℕ → ℕ → Bool
  | 0, R => Nat.beq (Nat.succ (Nat.lor R (Nat.shiftLeft 1 P))) (Nat.shiftLeft 1 nF)
  | t + 1, R => Nat.beq (Nat.succ (Nat.lor R (Nat.shiftLeft 1 P))) (Nat.shiftLeft 1 nF) || reach M nF P kl t (grow M R kl)

def thin (c : Fn) (nF : ℕ) : Bool :=
  (List.range c.m).all c.dartOK && Nat.ble nF 64 &&
  (match c.faces (List.range c.m) 0 0 with
    | none => false
    | some K => Nat.beq (Nat.succ K) (Nat.shiftLeft 1 c.m)) &&
  (let M := c.mat (List.range c.m)
   (List.range c.k).all (fun Q => few 4 (Nat.shiftRight (row M Q) c.k)) &&
   (List.range' c.k (nF - c.k)).all (fun P => reach M nF P (List.range' c.k (nF - c.k)) 4 (row M P)))

/-! ### Soundness -/

variable {C : Conf}

theorem Steps.iter : ∀ {W : List ℕ}, Steps C W → ∀ i (h : i < W.length),
    (C.fC)^[i] (W[0]'(by omega)) = W[i] ∧ ∀ j < i, C.inner ((C.fC)^[j] (W[0]'(by omega))) = true := by
  intro W hW i
  induction i with
  | zero => intro h; exact ⟨rfl, fun j hj => absurd hj (by omega)⟩
  | succ i ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := hW.get i h
    refine ⟨by rw [iterate_succ_apply', h1, h4], fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h2 j hj
    · rw [h1]; exact h3

/-- the faces in `K` are walks from their first dart -/
def FaceOK (C : Conf) (K Q : ℕ) : Prop := ∃ rep : ℕ → ℕ, ∀ y, has K y = true → y < C.m ∧ has Q (C.face y) = true ∧
  rep (C.face y) < C.m ∧ (∃ i, (C.fC)^[i] (rep (C.face y)) = y ∧ ∀ j < i, C.inner ((C.fC)^[j] (rep (C.face y))) = true) ∧
  (C.k ≤ C.face y → (C.fC)^[C.flen (C.face y)] y = y)

theorem faces_ok (S : C.Spec) : ∀ {l : List ℕ} {K Q K' : ℕ}, FaceOK C K Q → (fnOf C).faces l K Q = some K' →
    ∃ Q', FaceOK C K' Q'
  | [], K, Q, K', I, h => by simp only [Fn.faces, Option.some.injEq] at h; subst h; exact ⟨Q, I⟩
  | r :: l, K, Q, K', I, h => by
    simp only [Fn.faces, fnOf_F, fnOf_k, fnOf_m, fnOf_len] at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · exact faces_ok S I h
    set ring := Nat.blt (C.face r) C.k with hring
    set s := (bif ring then (fnOf C).back C.m r else r) with hs
    set W := (fnOf C).run s C.m s with hWd
    rw [Bool.cond_eq_ite] at h
    split at h
    swap; · cases h
    rename_i hc
    split at h
    · cases h
    rename_i K1 hput
    refine faces_ok S ?_ h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hcl, hQ⟩, hsr⟩, hlen⟩ := hc
    obtain ⟨nd, hWlt, hK⟩ := put_ok hput
    obtain ⟨hst, hhead⟩ := run_steps (C := C) s C.m s
    rw [← hWd] at hst hhead
    obtain ⟨h0, hlast⟩ := closes_last hcl
    have hW0 : W[0] = s := hhead _ (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]; rfl)
    have hsW : s ∈ W := hW0 ▸ List.getElem_mem h0
    have hfc : ∀ y ∈ W, C.face y = C.face r := fun y hy => by
      rw [hst.face S (fun y hy => (hWlt y hy).1) y hy s hsW, hsr]
    obtain ⟨rep, hrep⟩ := I
    refine ⟨fun P => if P = C.face r then s else rep P, fun y hy => ?_⟩
    rw [hK] at hy
    rcases hy with hy | hy
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hrep y hy
      have hne : C.face y ≠ C.face r := fun e => by rw [e, hQ] at a2; cases a2
      simp only [ite_eq_right hne]
      exact ⟨a1, (has_or _ _ _).mpr (Or.inl a2), a3, a4, a5⟩
    · simp only [hfc y hy, ite_true]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      obtain ⟨b1, b2⟩ := hst.iter i hi
      rw [hW0] at b1 b2
      refine ⟨(hWlt _ hy).1, (has_or _ _ _).mpr (Or.inr rfl), (hWlt s hsW).1, ⟨i, b1, b2⟩, fun hk => ?_⟩
      have hf : ring = false := by
        cases hr : ring
        · rfl
        · rw [hring, Nat.blt_eq] at hr; omega
      rw [hf] at hlast hlen
      simp only [Bool.false_eq_true, ite_false, false_or] at hlast hlen
      obtain ⟨c1, -⟩ := hst.iter (W.length - 1) (by omega)
      have hcyc : (C.fC)^[W.length] s = s := by
        rw [show W.length = (W.length - 1) + 1 by omega, iterate_succ_apply', ← hW0, c1, hW0]; exact hlast.2
      rw [← b1, ← hlen, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, hcyc]

theorem mat_ok {l : List ℕ} {b : ℕ} (h : has ((fnOf C).mat l) b = true) :
    ∃ y ∈ l, C.inner y = true ∧ b = 64 * C.face y + C.face (C.eC y) := by
  induction l with
  | nil => exact absurd h (not_has_zero b)
  | cons y l ih =>
    simp only [Fn.mat, fnOf_inner, fnOf_F, fnOf_e] at h
    cases hin : C.inner y with
    | false => rw [hin, Bool.cond_false] at h; obtain ⟨x, hx, h'⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ hx, h'⟩
    | true =>
      rw [hin, Bool.cond_true, has_or] at h
      rcases h with h | h
      · obtain ⟨x, hx, h'⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ hx, h'⟩
      · exact ⟨y, by simp, hin, h⟩

theorem mat_mem {l : List ℕ} {y : ℕ} (hy : y ∈ l) (hin : C.inner y = true) :
    has ((fnOf C).mat l) (64 * C.face y + C.face (C.eC y)) = true := by
  induction l with
  | nil => cases hy
  | cons x l ih =>
    simp only [Fn.mat, fnOf_inner, fnOf_F, fnOf_e]
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hin, Bool.cond_true, has_or]; exact Or.inr rfl
    · cases C.inner x
      · exact ih hy
      · rw [Bool.cond_true, has_or]; exact Or.inl (ih hy)

theorem has_row {M P b : ℕ} : has (row M P) b = true ↔ b < 64 ∧ has M (64 * P + b) = true := by
  rw [has_eq, has_eq]
  show ((M >>> (64 * P)) &&& (2 ^ 64 - 1)).testBit b = true ↔ _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  tauto

theorem few_ok : ∀ {j x : ℕ}, few j x = true → ∀ l : List ℕ, l.Nodup → (∀ b ∈ l, has x b = true) → l.length ≤ j := by
  have zero : ∀ {x : ℕ}, Nat.beq x 0 = true → ∀ l : List ℕ, (∀ b ∈ l, has x b = true) → l.length = 0 := by
    intro x h l hl
    rw [Nat.beq_eq] at h; subst h
    cases l with
    | nil => rfl
    | cons a l => exact absurd (hl a (by simp)) (not_has_zero a)
  intro j
  induction j with
  | zero => intro x h l _ hl; exact (zero h l hl).le
  | succ j ih =>
    intro x h l nd hl
    simp only [few, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [zero h l hl]; omega
    · have := ih h (l.erase (Nat.log2 x)) (nd.erase _) (fun b hb => by
        have hb' := (nd.mem_erase_iff.mp hb)
        rw [has_eq]
        show (x ^^^ (1 <<< Nat.log2 x)).testBit b = true
        rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, ← has_eq, hl b hb'.2]
        have : Nat.log2 x ≠ b := fun e => hb'.1 e.symm
        simp [this])
      have h2 := List.length_erase_add_one (a := Nat.log2 x) (l := l)
      by_cases hm : Nat.log2 x ∈ l
      · have := h2 hm; omega
      · rw [List.erase_of_not_mem hm] at this; omega

/-- a kernel path of at most `t` darts from face `P` to face `Q` -/
def Path (C : Conf) (P Q t : ℕ) : Prop :=
  ∃ u r, r ≤ t ∧ PathOK C u r ∧ 0 < r ∧ C.face (u 0) = P ∧ C.face (C.eC (u (r - 1))) = Q

theorem path_step {P Q R t y : ℕ} (h : Path C P Q t) (hy : y < C.m) (hk : C.k ≤ Q) (h1 : C.face y = Q)
    (h2 : C.face (C.eC y) = R) : Path C P R (t + 1) := by
  obtain ⟨u, r, hr, hu, h0, hP, hQ⟩ := h
  refine ⟨fun j => if j < r then u j else y, r + 1, by omega, ⟨fun j hj => ?_, fun j hj => ?_⟩, by omega, by simp [h0, hP], ?_⟩
  · by_cases hj' : j < r
    · simp only [hj', ite_true]; exact hu.1 j hj'
    · simp only [hj', ite_false]; exact ⟨hy, h1 ▸ hk⟩
  · have a : j < r := by omega
    by_cases hj' : j + 1 < r
    · simp only [a, hj', ite_true]; exact hu.2 j hj'
    · simp only [a, hj', ite_true, ite_false]; rw [h1, ← hQ, show r - 1 = j by omega]
  · simp [h2]

theorem grow_ok {M P t : ℕ} (hM : ∀ Q b, has (row M Q) b = true → ∃ y < C.m, C.face y = Q ∧ C.face (C.eC y) = b) {R : ℕ}
    (hR : ∀ b, has R b = true → Path C P b t) : ∀ {l : List ℕ}, (∀ Q ∈ l, C.k ≤ Q) →
    ∀ b, has (grow M R l) b = true → Path C P b (t + 1) := by
  intro l
  induction l with
  | nil => intro _ b hb; obtain ⟨u, r, h1, h2⟩ := hR b hb; exact ⟨u, r, by omega, h2⟩
  | cons Q l ih =>
    intro hl b hb
    have ih' := ih (fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ))
    simp only [grow] at hb
    cases hq : has R Q with
    | false => rw [hq] at hb; exact ih' b hb
    | true =>
      rw [hq, Bool.cond_true, has_eq] at hb
      have hb' : (grow M R l ||| row M Q).testBit b = true := hb
      rw [Nat.testBit_or, Bool.or_eq_true, ← has_eq, ← has_eq] at hb'
      rcases hb' with hb' | hb'
      · exact ih' b hb'
      · obtain ⟨y, hy, h1, h2⟩ := hM Q b hb'
        exact path_step (hR Q hq) hy (hl Q (by simp)) h1 h2

theorem reach_ok {M P nF : ℕ} (hM : ∀ Q b, has (row M Q) b = true → ∃ y < C.m, C.face y = Q ∧ C.face (C.eC y) = b)
    {kl : List ℕ} (hkl : ∀ Q ∈ kl, C.k ≤ Q) : ∀ {t s R : ℕ}, (∀ b, has R b = true → Path C P b s) →
    reach M nF P kl t R = true → ∀ b < nF, b ≠ P → Path C P b (s + t) := by
  have base : ∀ {s R : ℕ}, (∀ b, has R b = true → Path C P b s) →
      Nat.beq (Nat.succ (Nat.lor R (Nat.shiftLeft 1 P))) (Nat.shiftLeft 1 nF) = true → ∀ b < nF, b ≠ P → Path C P b s := by
    intro s R hR h b hb hne
    have := succ_full (Nat.beq_eq ▸ h) hb
    rw [has_or] at this
    exact hR b (this.resolve_right hne)
  intro t
  induction t with
  | zero => intro s R hR h; exact base hR h
  | succ t ih =>
    intro s R hR h b hb hne
    simp only [reach, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨u, r, h1, h2⟩ := base hR h b hb hne
      exact ⟨u, r, by omega, h2⟩
    · have := ih (grow_ok hM hR hkl) h b hb hne
      rwa [show s + 1 + t = s + (t + 1) by omega] at this

theorem thin_ok (S : C.Spec) (h : thin (fnOf C) C.nF = true) : Thin C := by
  simp only [thin, Bool.and_eq_true, List.all_eq_true, List.mem_range, fnOf_m, fnOf_k, Nat.ble_eq] at h
  obtain ⟨⟨⟨hD, h64⟩, hF⟩, hR, hP⟩ := h
  have hD' := fun y hy => hD y hy
  simp only [Fn.dartOK, fnOf_n, fnOf_F, fnOf_k, fnOf_inner, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq,
    Bool.not_eq_true'] at hD'
  have cub : ∀ y < C.m, C.nC (C.nC (C.nC y)) = y := fun y hy => (hD' y hy).1.1.1
  split at hF
  · cases hF
  rename_i K hK
  obtain ⟨Q, rep, hrep⟩ := faces_ok S ⟨fun _ => 0, fun y hy => absurd hy (not_has_zero y)⟩ hK
  have full : ∀ y < C.m, has K y = true := fun y hy => succ_full (Nat.beq_eq ▸ hF) hy
  have hflt : ∀ y < C.m, C.face y < 64 := fun y hy => lt_of_lt_of_le (S.face_lt y hy) h64
  set M := (fnOf C).mat (List.range C.m) with hM
  have hrow : ∀ Q b, has (row M Q) b = true → ∃ y < C.m, C.face y = Q ∧ C.face (C.eC y) = b := by
    intro Q b hb
    obtain ⟨hb64, hb⟩ := has_row.mp hb
    obtain ⟨y, hy, hin, e⟩ := mat_ok hb
    have hy := List.mem_range.mp hy
    have := hflt _ (S.eC_lt y hy)
    exact ⟨y, hy, by omega, by omega⟩
  refine ⟨cub, fun y hy e => ?_, ⟨rep, fun y hy => ?_⟩, fun y hy => ?_, ?_, fun y hy => ?_, ?_, fun y hy hin => ?_⟩
  · have := (hD' y hy).1.1.2
    rw [e, Nat.beq_refl] at this; cases this
  · obtain ⟨-, -, a, b, -⟩ := hrep y (full y hy); exact ⟨a, b⟩
  · exact (hrep y (full y hy)).2.2.2.2
  · intro Q hQ l nd hl
    refine le_trans (le_of_eq ?_) (few_ok (hR Q hQ) (l.map (fun P => P - C.k)) ?_ ?_)
    · simp
    · refine nd.map_on fun a ha b hb e => ?_
      obtain ⟨_, _, h1, h2, _⟩ := hl a ha
      obtain ⟨_, _, h1', h2', _⟩ := hl b hb
      omega
    · intro b hb
      obtain ⟨P, hPl, rfl⟩ := List.mem_map.mp hb
      obtain ⟨y, hy, h1, h2, h3⟩ := hl P hPl
      have hin : C.inner y = true := inner_of_k S hy (by omega)
      have hz := mat_mem (List.mem_range.mpr (S.eC_lt y hy)) (inner_eC S hy hin)
      rw [S.ee y hy, h3, h1] at hz
      rw [has_eq]
      show (row M Q >>> C.k).testBit (P - C.k) = true
      rw [Nat.testBit_shiftRight, show C.k + (P - C.k) = P by omega, ← has_eq, has_row]
      exact ⟨by rw [← h1]; exact hflt y hy, hz⟩
  · rcases (hD' y hy).1.2 with (h | h) | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
  · intro a ha b hb hka hne
    have h1 := S.face_lt a ha
    have hkl : ∀ Q ∈ List.range' C.k (C.nF - C.k), C.k ≤ Q := fun Q hQ => (List.mem_range'_1.mp hQ).1
    have := reach_ok (P := C.face a) hrow hkl (s := 1) (fun b hb => by
      obtain ⟨y, hy, e1, e2⟩ := hrow _ b hb
      exact ⟨fun _ => y, 1, le_refl _, ⟨fun j _ => ⟨hy, by rw [e1]; exact hka⟩, fun j hj => absurd hj (by omega)⟩, by omega,
        e1, e2⟩) (hP (C.face a) (List.mem_range'_1.mpr ⟨hka, by omega⟩)) (C.face b) (S.face_lt b hb) (Ne.symm hne)
    exact this
  · rcases (hD' y hy).2 with h | h
    · rw [hin] at h; cases h
    · exact h
end FCT.Near
