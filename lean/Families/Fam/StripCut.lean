module

public import Fam.StripSparse

@[expose] public section

/-! # A checked contraction is legal in every member (`Piece.csparse`) -/

namespace Fam.Piece

open FCT.Dred (Conf)
open FCT FCT.Dred.Conf

variable {P : Piece} {X : Cut} (hP : P.Ok) {n : ℕ} (hn : 1 ≤ n)

theorem lab_sep {c s : ℕ} (hc : P.Code c) (h1 : c ≠ 1) (h2 : c ≠ P.l + 5) (h3 : c ≠ P.l + 6) (h4 : c ≠ P.l + 8) (hs : s ≤ n) (ha : P.a ≤ 1) :
    P.lab n c ≠ P.p0 n + s ∧ P.lab n c ≠ P.a + s := by
  unfold Code at hc; unfold lab p0 k; split_ifs <;> omega

theorem lab_ker {c : ℕ} (hc : P.Code c) (h : P.ker c = true) : P.k n ≤ P.lab n c := by
  have h := of_decide_eq_true h
  unfold Code at hc; unfold lab p0 k; split_ifs <;> omega

include hP hn

theorem a_ne : P.a1 ≠ P.a5 ∧ P.a1 ≠ P.a0 ∧ P.a1 ≠ P.a6 ∧ P.a5 ≠ P.a0 ∧ P.a5 ≠ P.a6 ∧ P.a0 ≠ P.a6 := by
  have := hn
  have h1 := hP.e_a1; have h5 := hP.e_a5; have h0 := hP.e_a0; have h6 := hP.e_a6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> have := congrArg P.e0 e <;> omega

/-- the face across an edge of the piece -/
theorem other {q : ℕ} (hq : q < P.B) : P.fS n (P.eS n q) = P.lab n (P.o0 q) ∧ P.Code (P.o0 q) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := a_ne hP hn
  have h1 := hP.e_a1; have h5 := hP.e_a5; have h0 := hP.e_a0; have h6 := hP.e_a6
  rcases base_cases hP hn hq with ⟨h, h2, -⟩ | ⟨rfl, -, h2⟩ | ⟨rfl, -, h2⟩ | ⟨rfl, -, h2⟩ | ⟨rfl, -, h2⟩
  · rw [h2, fS_b n h, o0, ite_eq_left h]; exact ⟨rfl, hP.code _ h⟩
  · rw [h2, fS_u n (by decide), o0, ite_eq_right (by omega), ite_eq_left rfl, lab_p0]
    exact ⟨rfl, by unfold Code; omega⟩
  · rw [h2, fS_u n (by decide), o0, ite_eq_right (by omega), ite_eq_right n1.symm, ite_eq_left rfl, lab_r1]
    exact ⟨rfl, by unfold Code; omega⟩
  · rw [h2, fS_u n (by decide), o0, ite_eq_right (by omega), ite_eq_right n2.symm, ite_eq_right n4.symm, ite_eq_left rfl, lab_hub]
    exact ⟨rfl, by unfold Code; omega⟩
  · rw [h2, fS_u n (by decide), o0, ite_eq_right (by omega), ite_eq_right n3.symm, ite_eq_right n5.symm, ite_eq_right n6.symm, lab_pn]
    exact ⟨by simp only [unitF]; omega, by unfold Code; omega⟩

theorem lk_b {p y : ℕ} (hp : p < P.B) (hk : P.ker (P.f0 p) = true) (hy : y < P.B + 9 * n) (h : P.lab n (P.o0 p) = P.fS n y) :
    (P.conf n).Lk p y := by
  have hm : p < P.B + 9 * n := by omega
  refine ⟨hm, ?_, hy, ?_⟩
  · rw [conf_k, face_eq hm, fS_b n hp]; exact lab_ker (hP.code p hp) hk
  · rw [eC_eq hm, face_eq (edge_cases hP hn hm).1, face_eq hy, (other hP hn hp).1, h]

theorem fC_off {w z : ℕ} (hw : w < P.B) (hz : z < P.B) (h : P.off w z = true) : (P.conf n).fC w ≠ z := by
  have h := of_decide_eq_true h
  rw [fC_eq hP hn (by omega)]
  rcases base_cases hP hn hw with ⟨h1, h2, -⟩ | ⟨-, -, h2⟩ | ⟨-, -, h2⟩ | ⟨-, -, h2⟩ | ⟨-, -, h2⟩
  · rw [h2]; exact h.resolve_left (by omega)
  all_goals rw [h2, niS_u hP]; unfold u; omega

omit hn in
theorem nS_lt {y : ℕ} (h : y < P.B) : nS y < P.B := by have := hP.B3; unfold nS; split_ifs <;> omega

theorem nC_b {y : ℕ} (h : y < P.B) : (P.conf n).nC y = nS y := by have := hn; exact nC_eq (by omega)

variable (hX : OkX P X)
include hX

/-- a contracted dart with its rank -/
def Rk (P : Piece) (X : Cut) (n y r : ℕ) : Prop := (∃ s i, Leg X n s ∧ i < 4 ∧ y = P.leg n s i ∧ r + i = 4) ∨ (y, r) ∈ X.xs

omit hP hn hX in
theorem rk_of {y : ℕ} (h : P.In X n y) : ∃ r, P.Rk X n y r := by
  rcases h with ⟨s, i, h1, h2, h3⟩ | ⟨r, h⟩
  · exact ⟨4 - i, .inl ⟨s, i, h1, h2, h3, by omega⟩⟩
  · exact ⟨r, .inr h⟩

theorem xs_facts {y r : ℕ} (h : (y, r) ∈ X.xs) : y < P.B ∧ P.eS n y = P.e0 y ∧ P.e0 y ≠ y ∧ P.fS n y = P.lab n (P.f0 y) ∧
    P.fS n (P.e0 y) = P.lab n (P.o0 y) ∧ (∀ s ≤ n, P.lab n (P.f0 y) ≠ P.p0 n + s ∧ P.lab n (P.f0 y) ≠ P.a + s) ∧
    ∀ s ≤ n, P.lab n (P.o0 y) ≠ P.p0 n + s ∧ P.lab n (P.o0 y) ≠ P.a + s := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, -⟩, ⟨r', a8⟩, -⟩ := hX.xs y r h
  obtain ⟨⟨-, -, -, b4, b5, b6, b7, -⟩, -⟩ := hX.xs _ _ a8
  have ho : P.o0 y = P.f0 (P.e0 y) := ite_eq_left a2
  refine ⟨a1, e_in a1 a2, a3, fS_b n a1, by rw [fS_b n a2, ho], fun s hs => lab_sep (hP.code y a1) a4 a5 a6 a7 hs hP.a_le, fun s hs => ?_⟩
  rw [ho]; exact lab_sep (hP.code _ a2) b4 b5 b6 b7 hs hP.a_le

theorem rk_lt {y r : ℕ} (h : P.Rk X n y r) : y < P.B + 9 * n ∧ P.eS n y ≠ y ∧ 1 ≤ r ∧ r ≤ 4 := by
  rcases h with ⟨s, i, h1, h2, rfl, h3⟩ | h
  · obtain ⟨a1, a2, a3, a4⟩ := leg_facts hP hn h1.2.1 h2
    exact ⟨a1, a4, by omega, by omega⟩
  · obtain ⟨a1, a2, a3, -⟩ := xs_facts hP hn hX h
    obtain ⟨⟨-, -, -, -, -, -, -, b1, b2, -⟩, -⟩ := hX.xs y r h
    exact ⟨by omega, by rw [a2]; exact a3, b1, b2⟩

/-- **The rank goes down along every way through contracted edges.** -/
theorem rk_step {y z r r' : ℕ} (hy : P.Rk X n y r) (hz : P.Rk X n z r') (h : P.fS n (P.eS n y) = P.fS n z) (hne : z ≠ P.eS n y) : r' < r := by
  have ha := hP.a_le
  have hub : ∀ {c}, P.Code c → P.lab n c = P.k n → c = P.l + 9 := fun hc e =>
    lab_inj ha hn hc ⟨by omega, by omega, by omega⟩ (e.trans lab_hub.symm)
  rcases hy with ⟨s, i, h1, h2, rfl, h3⟩ | hy <;> rcases hz with ⟨s', i', k1, k2, rfl, k3⟩ | hz
  · obtain ⟨a1, a2, a3, a4⟩ := leg_facts hP hn h1.2.1 h2
    obtain ⟨-, a5, -⟩ := leg_facts hP hn h1.2.1 (show 3 - i < 4 by omega)
    obtain ⟨b1, b2, b3, b4⟩ := leg_facts hP hn k1.2.1 k2
    rw [a3] at h hne
    rw [a5, b2] at h
    have hs := h1.2.1; have hs' := k1.2.1
    by_cases hss : s = s'
    · subst hss
      have : i' ≠ 3 - i := by rintro rfl; exact hne rfl
      interval_cases i <;> interval_cases i' <;> simp only [legF, k, p0, Nat.sub_zero, Nat.reduceSub] at h this <;> omega
    · interval_cases i <;> interval_cases i' <;> simp only [legF, k, p0, Nat.sub_zero, Nat.reduceSub] at h <;> omega
  · obtain ⟨-, -, a3, -⟩ := leg_facts hP hn h1.2.1 h2
    obtain ⟨-, a5, -⟩ := leg_facts hP hn h1.2.1 (show 3 - i < 4 by omega)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := xs_facts hP hn hX hz
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, c1, -⟩, -⟩ := hX.xs _ _ hz
    rw [a3, a5, b4] at h
    have := b6 s h1.2.1
    interval_cases i <;> simp only [legF, Nat.sub_zero, Nat.reduceSub] at h
    · exact absurd h.symm this.1
    · have := c1 (hub (hP.code _ b1) h.symm); omega
    · exact absurd h.symm this.1
    · exact absurd h.symm this.2
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := xs_facts hP hn hX hy
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, c1⟩, -⟩ := hX.xs _ _ hy
    obtain ⟨-, a2, -, -⟩ := leg_facts hP hn k1.2.1 k2
    rw [b2, b5, a2] at h
    have := b7 s' k1.2.1
    interval_cases i' <;> simp only [legF] at h
    · exact absurd h this.2
    · exact absurd h this.1
    · have := c1 (hub (other hP hn b1).2 h); omega
    · exact absurd h this.1
  · obtain ⟨b1, b2, b3, b4, b5, -⟩ := xs_facts hP hn hX hy
    obtain ⟨c1, -, -, c4, -⟩ := xs_facts hP hn hX hz
    rw [b2, b5, c4] at h
    rw [b2] at hne
    exact (hX.xs _ _ hy).2.2.1 z r' hz (lab_inj ha hn (other hP hn b1).2 (hP.code _ c1) h).symm hne

theorem in_edge {y : ℕ} (h : P.In X n y) : P.In X n (P.eS n y) := by
  rcases h with ⟨s, i, h1, h2, rfl⟩ | ⟨r, h⟩
  · exact .inl ⟨s, 3 - i, h1, by omega, (leg_facts hP hn h1.2.1 h2).2.2.1⟩
  · obtain ⟨-, ⟨r', h'⟩, -⟩ := hX.xs _ _ h
    exact .inr ⟨r', by rw [(xs_facts hP hn hX h).2.1]; exact h'⟩

/-- contracted darts of the piece are in the list -/
theorem in_xL {y : ℕ} (h : P.In X n y) (hy : y < P.B) : ∃ r, (y, r) ∈ P.xL X := by
  have no : ∀ {t j}, y ≠ P.u t j := by intro t j; unfold u; omega
  rcases h with ⟨s, i, h1, h2, h3⟩ | ⟨r, h⟩
  · unfold xL
    interval_cases i <;> simp only [leg] at h3 <;> split_ifs at h3 with h
    · exact ⟨4, by simp [h3]⟩
    · exact absurd h3 no
    · exact ⟨3, by simp [h3]⟩
    · exact absurd h3 no
    · have : X.s = 0 := by have := h1.1; omega
      exact ⟨2, by simp [h3, this]⟩
    · exact absurd h3 no
    · have : X.s = 0 := by have := h1.1; omega
      exact ⟨1, by simp [h3, this]⟩
    · exact absurd h3 no
  · exact ⟨r, by simp [xL, h]⟩

theorem in_node {y : ℕ} (h : P.In X n y) (hy : y < P.B + 9 * n) : ¬ P.In X n (nS y) := by
  intro h'
  by_cases hb : y < P.B
  · obtain ⟨r, h1⟩ := in_xL hP hn hX h hb
    obtain ⟨r', h2⟩ := in_xL hP hn hX h' (nS_lt hP hb)
    exact hX.node _ h1 _ h2 rfl
  have key : ∀ {y}, P.In X n y → ¬ y < P.B → ∃ s, Leg X n s ∧ (s ≠ n ∧ (y = P.u s 5 ∨ y = P.u s 1) ∨ s ≠ 0 ∧ (y = P.u (s - 1) 0 ∨ y = P.u (s - 1) 6)) := by
    intro y h hb
    have a0 := hP.a0_lt; have a1 := hP.a1_lt; have a5 := hP.a5_lt; have a6 := hP.a6_lt
    rcases h with ⟨s, i, h1, h2, h3⟩ | ⟨r, h⟩
    · refine ⟨s, h1, ?_⟩
      interval_cases i <;> simp only [leg] at h3 <;> split_ifs at h3 <;> first | omega | simp_all
    · exact absurd (xs_facts hP hn hX h).1 hb
  have hB := hP.B3
  obtain ⟨s, h1, h2⟩ := key h hb
  obtain ⟨s', h3, h4⟩ := key h' (by unfold nS; split_ifs <;> omega)
  have h5 := h1.2.2; have h6 := h3.2.2
  rcases h2 with ⟨-, rfl | rfl⟩ | ⟨h0, rfl | rfl⟩ <;> rw [nS_u hP] at h4 <;>
    simp only [show nS 5 = 3 from rfl, show nS 1 = 2 from rfl, show nS 0 = 1 from rfl, show nS 6 = 7 from rfl, u] at h4 <;> omega

/-! ### Short ways to the hub -/

theorem way_leg {s i : ℕ} (hs : s ≤ n) (hi : i < 4) : ∃ j ≤ 2, (P.conf n).Way (P.k n) (P.leg n s i) j := by
  have F : ∀ i < 4, P.leg n s i < P.B + 9 * n ∧ (P.conf n).face (P.leg n s i) = P.legF n s i ∧
      (P.conf n).face ((P.conf n).eC (P.leg n s i)) = P.legF n s (3 - i) := fun i hi => by
    obtain ⟨a1, a2, a3, -⟩ := leg_facts hP hn hs hi
    obtain ⟨b1, b2, -⟩ := leg_facts hP hn hs (show 3 - i < 4 by omega)
    rw [face_eq a1, eC_eq a1, a3, face_eq b1]; exact ⟨a1, a2, b2⟩
  have hk : P.k n ≤ P.p0 n + s := by unfold k p0; omega
  have L2 : ∀ {y}, y < P.B + 9 * n → (P.conf n).face y = P.p0 n + s → (P.conf n).Lk (P.leg n s 2) y := fun h1 h2 =>
    ⟨(F 2 (by omega)).1, by rw [conf_k, (F 2 (by omega)).2.1]; exact le_rfl, h1, by rw [(F 2 (by omega)).2.2, h2]; rfl⟩
  interval_cases i
  · refine ⟨2, le_rfl, .two (L2 (F 3 (by omega)).1 (F 3 (by omega)).2.1) ⟨(F 3 (by omega)).1, ?_, (F 0 (by omega)).1, ?_⟩ (F 2 (by omega)).2.1⟩
    · rw [conf_k, (F 3 (by omega)).2.1]; exact hk
    · rw [(F 3 (by omega)).2.2, (F 0 (by omega)).2.1]
  · exact ⟨1, by omega, .one (L2 (F 1 (by omega)).1 (F 1 (by omega)).2.1) (F 2 (by omega)).2.1⟩
  · exact ⟨0, by omega, .zero (F 2 (by omega)).2.1⟩
  · exact ⟨1, by omega, .one (L2 (F 3 (by omega)).1 (F 3 (by omega)).2.1) (F 2 (by omega)).2.1⟩

omit hX in
theorem way_far {y : ℕ} (hy : y < P.B) (h : P.far (P.f0 y) < 3) : (P.conf n).Way (P.k n) y (P.far (P.f0 y)) := by
  have hm : ∀ {y}, y < P.B → y < P.B + 9 * n := fun h => by omega
  have fc : ∀ {y}, y < P.B → (P.conf n).face y = P.lab n (P.f0 y) := fun h => by rw [face_eq (hm h), fS_b n h]
  have kh : P.ker (P.l + 9) = true := by simp [ker]
  unfold far at h ⊢
  split_ifs at h ⊢ with h0 h1 h2
  · exact .zero (by rw [fc hy, h0, lab_hub])
  · simp only [way1, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨q, hq, e1, e2⟩ := h1
    exact .one (lk_b hP hn hq (by rw [e1]; exact kh) (hm hy) (by rw [e2, fS_b n hy])) (by rw [fc hq, e1, lab_hub])
  · simp only [way2, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨q, hq, ⟨e1, e2⟩, r, hr, e3, e4⟩ := h2
    exact .two (lk_b hP hn hq (by rw [e1]; exact kh) (hm hr) (by rw [fS_b n hr, e3]))
      (lk_b hP hn hr (by rw [e3]; exact e2) (hm hy) (by rw [e4, fS_b n hy])) (by rw [fc hq, e1, lab_hub])
  · omega

omit hP hn hX in
theorem lab_ring {c : ℕ} (h : c ≤ P.l + 5) (ha : P.a ≤ 1) : P.lab n c < P.k n := by
  unfold lab p0 k; split_ifs <;> omega

omit hX in
theorem side_x {q : ℕ} (hq : q < P.B) (h : P.sideX q = true) {p : ℕ} (hp : p < P.B + 9 * n)
    (kp : P.k n ≤ (P.conf n).face ((P.conf n).eC p)) (e : (P.conf n).fC (nS q) = (P.conf n).nC ((P.conf n).eC p)) : False := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  have w := nS_lt hP hq
  have hx := (edge_cases hP hn hp).1
  rw [fC_eq hP hn (by omega), e_in w h1, eC_eq hp, nC_eq hx] at e
  have hB := hP.B3
  have e' : P.eS n p = nS (P.e0 (nS q)) := by
    generalize P.eS n p = x at e; generalize P.e0 (nS q) = z at e
    unfold niS nS at *; split_ifs at * <;> omega
  rw [eC_eq hp, face_eq hx, e', fS_b n (nS_lt hP h1)] at kp
  exact absurd kp (not_le.2 (lab_ring h2 hP.a_le))

omit hX in
theorem side_y {q : ℕ} (hq : P.e0 q < P.B) (h : P.sideY q = true) {p : ℕ} (hp : p < P.B + 9 * n)
    (kp : P.k n ≤ (P.conf n).face ((P.conf n).eC p)) (e : (P.conf n).fC ((P.conf n).nC p) = nS (P.e0 q)) : False := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  have S := spec hP hn
  have w := nS_lt hP (nS_lt hP hq)
  have hy : (P.conf n).nC p < P.B + 9 * n := S.nC_lt _ hp
  rw [fC_eq hP hn hy] at e
  have e1 : P.eS n ((P.conf n).nC p) = nS (nS (P.e0 q)) := by
    generalize P.eS n _ = x at e ⊢; generalize P.e0 q = z at e ⊢
    unfold niS nS at *; split_ifs at * <;> omega
  have e2 := S.ee _ hy
  rw [eC_eq hy, eC_eq (edge_cases hP hn hy).1, e1, e_in w h1] at e2
  rw [nC_eq hp] at e2
  have e3 : p = niS (P.e0 (nS (nS (P.e0 q)))) := by
    generalize P.e0 (nS (nS (P.e0 q))) = x at e2 ⊢
    unfold niS nS at *; split_ifs at * <;> omega
  have hb : p < P.B := by have := hP.B3; rw [e3]; revert h1; generalize P.e0 (nS (nS (P.e0 q))) = x; intro h1; unfold niS; split_ifs <;> omega
  rw [← e3] at h2
  rw [eC_eq hp, face_eq (edge_cases hP hn hp).1, (other hP hn hb).1] at kp
  exact absurd kp (not_le.2 (lab_ring h2 hP.a_le))

omit hX in
theorem way_three {y : ℕ} (hy : y < P.B) (h : P.way3 (P.f0 y) = true) : (P.conf n).Way (P.k n) y 3 := by
  have hm : ∀ {y}, y < P.B → y < P.B + 9 * n := fun h => by omega
  have fc : ∀ {y}, y < P.B → (P.conf n).face y = P.lab n (P.f0 y) := fun h => by rw [face_eq (hm h), fS_b n h]
  have kh : P.ker (P.l + 9) = true := by simp [ker]
  have ec : ∀ {y}, y < P.B → P.e0 y < P.B → (P.conf n).eC y = P.e0 y := fun h h' => by rw [eC_eq (hm h), e_in h h']
  simp only [way3, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨q, hq, ⟨⟨e1, e2⟩, e3⟩, r, hr, ⟨⟨e4, e5⟩, e6⟩, s, hs, ⟨⟨⟨e7, e8⟩, e9⟩, e10⟩, e11⟩ := h
  refine .three (lk_b hP hn hq (by rw [e1]; exact kh) (hm hr) (by rw [fS_b n hr, e4]))
      (lk_b hP hn hr (by rw [e4]; exact e2) (hm hs) (by rw [fS_b n hs, e7]))
      (lk_b hP hn hs (by rw [e7]; exact e5) (hm hy) (by rw [e8, fS_b n hy])) (by rw [fc hq, e1, lab_hub]) ?_ ?_
  · rintro p hp kp ⟨h0, h1, h2⟩
    rw [conf_k] at kp
    rw [nC_b hP hn hr] at h1 h2; rw [nC_b hP hn hq] at h0 h1; rw [nC_b hP hn hs] at h2
    rcases e10 with (e | e) | e
    · exact fC_off hP hn (nS_lt hP hr) (nS_lt hP hq) e h1
    · exact fC_off hP hn (nS_lt hP hs) (nS_lt hP hr) e h2
    · exact side_x hP hn hq e hp kp h0
  · rintro p hp kp ⟨h0, h1, h2⟩
    rw [conf_k] at kp
    rw [ec hq e3, nC_b hP hn e3] at h0
    rw [ec hq e3, ec hr e6, nC_b hP hn e3, nC_b hP hn e6] at h1
    rw [ec hr e6, ec hs e9, nC_b hP hn e6, nC_b hP hn e9] at h2
    rcases e11 with (e | e) | e
    · exact fC_off hP hn (nS_lt hP e3) (nS_lt hP e6) e h1
    · exact fC_off hP hn (nS_lt hP e6) (nS_lt hP e9) e h2
    · exact side_y hP hn e3 e hp kp h0

omit hX in
theorem near_sep {y z : ℕ} (hy : y < P.B) (hz : z < P.B) (h : P.nearB (P.f0 y) (P.f0 z) = true) :
    (P.conf n).Sep y z ∨ (P.conf n).Sep z y := by
  have hm : ∀ {y}, y < P.B → y < P.B + 9 * n := fun h => by omega
  have fc : ∀ {y}, y < P.B → (P.conf n).face y = P.lab n (P.f0 y) := fun h => by rw [face_eq (hm h), fS_b n h]
  simp only [nearB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨p, hp, ⟨e1, e2⟩, h⟩ := h
  have L := lk_b hP hn hp e2 (hm hy) (by rw [e1, fS_b n hy])
  rcases h with h | ⟨q, hq, e3, h⟩
  · exact .inr (.adj L (hm hz) (by rw [fc hz, fc hp, h]))
  have kq : P.ker (P.f0 q) = true := by rw [e3]; exact e2
  rcases h with h | ⟨e4, r, hr, e5, h⟩
  · exact .inl (.one L (lk_b hP hn hq kq (hm hz) (by rw [h, fS_b n hz])) (by rw [fc hp, fc hq, e3]))
  have Q := lk_b hP hn hq kq (hm hr) (by rw [fS_b n hr, e5])
  have kr : P.ker (P.f0 r) = true := by rw [e5]; exact e4
  rcases h with h | ⟨e6, s, hs, e7, e8⟩
  · exact .inl (.two L Q (lk_b hP hn hr kr (hm hz) (by rw [h, fS_b n hz])) (by rw [fc hp, fc hq, e3]))
  · exact .inl (.three L Q (lk_b hP hn hr kr (hm hs) (by rw [fS_b n hs, e7])) (lk_b hP hn hs (by rw [e7]; exact e6) (hm hz) (by rw [e8, fS_b n hz]))
      (by rw [fc hp, fc hq, e3]))

theorem in_sep {y z : ℕ} (hy : P.In X n y) (hz : P.In X n z) (hne : (P.conf n).face y ≠ (P.conf n).face z) :
    (P.conf n).Sep y z ∨ (P.conf n).Sep z y := by
  have S := spec hP hn
  have way : ∀ {y}, P.In X n y → y < P.B + 9 * n ∧ ((∃ j ≤ 2, (P.conf n).Way (P.k n) y j) ∨
      (P.conf n).Way (P.k n) y 3 ∧ ∃ r, (y, r) ∈ X.xs ∧ ¬ P.far (P.f0 y) < 3) := by
    rintro y (⟨s, i, h1, h2, rfl⟩ | ⟨r, h⟩)
    · exact ⟨(leg_facts hP hn h1.2.1 h2).1, .inl (way_leg hP hn hX h1.2.1 h2)⟩
    · have hb := (xs_facts hP hn hX h).1
      refine ⟨by omega, ?_⟩
      by_cases hf : P.far (P.f0 y) < 3
      · exact .inl ⟨_, by omega, way_far hP hn hb hf⟩
      · exact .inr ⟨way_three hP hn hb ((hX.xs _ _ h).2.2.2.resolve_left hf).1, r, h, hf⟩
  obtain ⟨ly, wy⟩ := way hy
  obtain ⟨lz, wz⟩ := way hz
  have go : ∀ {i j}, (P.conf n).Way (P.k n) y i → (P.conf n).Way (P.k n) z j → i + j ≤ 5 → (P.conf n).Sep y z ∨ (P.conf n).Sep z y := by
    intro i j h1 h2 h
    rcases Nat.le_total i j with h3 | h3
    · exact .inl (h1.sep S ly h2 h h3 hne)
    · exact .inr (h2.sep S lz h1 (by omega) h3 hne.symm)
  rcases wy with ⟨i, hi, h1⟩ | ⟨h1, r, hr, hf⟩ <;> rcases wz with ⟨j, hj, h2⟩ | ⟨h2, r', hr', hf'⟩
  · exact go h1 h2 (by omega)
  · exact go h1 h2 (by omega)
  · exact go h1 h2 (by omega)
  · have by' := (xs_facts hP hn hX hr).1
    have bz := (xs_facts hP hn hX hr').1
    rcases ((hX.xs _ _ hr).2.2.2.resolve_left hf).2 z r' hr' with h | h | h
    · exact absurd h hf'
    · exact absurd (by rw [face_eq ly, face_eq lz, fS_b n by', fS_b n bz, h]) hne
    · exact near_sep hP hn by' bz h

/-! ### Ways of four contracted edges -/

theorem in_apex (hpar : n % 2 = X.s % 2) {u : ℕ → ℕ} (h : ∀ i < 4, P.Rk X n (u i) (4 - i))
    (hs : ∀ i, i + 1 < 4 → P.fS n (P.eS n (u i)) = P.fS n (u (i + 1)) ∧ u (i + 1) ≠ P.eS n (u i)) :
    ¬ (((P.conf n).inner ((P.conf n).nC (u 1)) = true → (P.conf n).fC ((P.conf n).nC (u 1)) = (P.conf n).nC (u 0)) ∧
      ((P.conf n).inner ((P.conf n).nC (u 2)) = true → (P.conf n).fC ((P.conf n).nC (u 2)) = (P.conf n).nC (u 1)) ∧
      ((P.conf n).inner ((P.conf n).nC (u 3)) = true → (P.conf n).fC ((P.conf n).nC (u 3)) = (P.conf n).nC (u 2)) ∧
      ((P.conf n).inner ((P.conf n).nC (u 0)) = true → (P.conf n).inner ((P.conf n).fC ((P.conf n).nC (u 0))) = true →
        (P.conf n).fC ((P.conf n).fC ((P.conf n).nC (u 0))) = (P.conf n).nC (u 3))) := by
  have ha := hP.a_le
  have k0 := h 0 (by omega); have k1 := h 1 (by omega); have k2 := h 2 (by omega); have k3 := h 3 (by omega)
  have s0 := hs 0 (by omega); have s1 := hs 1 (by omega); have s2 := hs 2 (by omega)
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.zero_add, Nat.reduceAdd] at k0 k1 k2 k3 s0 s1 s2
  clear h hs
  generalize u 0 = u0 at *; generalize u 1 = u1 at *; generalize u 2 = u2 at *; generalize u 3 = u3 at *
  have hm : ∀ {y}, y < P.B → y < P.B + 9 * n := fun h => by omega
  -- a leg on the way in or out fixes its neighbors
  have toLeg : ∀ {y r s i}, P.Rk X n y r → s ≤ n → i < 4 → i ≠ 2 → P.fS n (P.eS n y) = P.fS n (P.leg n s i) →
      ∃ j, j < 4 ∧ r + j = 4 ∧ y = P.leg n s j := by
    intro y r s i hy hs hi hi2 e
    have fi := (leg_facts hP hn hs hi).2.1
    rcases hy with ⟨t, j, h1, h2, rfl, h3⟩ | hy
    · obtain ⟨-, -, a3, -⟩ := leg_facts hP hn h1.2.1 h2
      rw [a3, (leg_facts hP hn h1.2.1 (show 3 - j < 4 by omega)).2.1, fi] at e
      refine ⟨j, h2, h3, ?_⟩
      have : t = s := by
        have := h1.2.1
        interval_cases j <;> interval_cases i <;> simp only [legF, k, p0, Nat.sub_zero, Nat.reduceSub] at e <;> first | omega | contradiction
      rw [this]
    · obtain ⟨-, b2, -, -, b5, -, b7⟩ := xs_facts hP hn hX hy
      rw [b2, b5, fi] at e
      have := b7 s hs
      interval_cases i <;> simp only [legF] at e <;> first | exact absurd e this.1 | exact absurd e this.2 | contradiction
  have fromLeg : ∀ {s i z r}, s ≤ n → i < 4 → i ≠ 1 → (z, r) ∈ X.xs → P.fS n (P.eS n (P.leg n s i)) ≠ P.fS n z := by
    intro s i z r hs hi hi1 hz e
    obtain ⟨-, -, a3, -⟩ := leg_facts hP hn hs hi
    obtain ⟨-, -, -, b4, -, b6, -⟩ := xs_facts hP hn hX hz
    rw [a3, (leg_facts hP hn hs (show 3 - i < 4 by omega)).2.1, b4] at e
    have := b6 s hs
    interval_cases i <;> simp only [legF, Nat.sub_zero, Nat.reduceSub] at e <;> first | exact absurd e.symm this.1 | exact absurd e.symm this.2 | contradiction
  have a0 := hP.a0_lt; have a1 := hP.a1_lt; have a5 := hP.a5_lt; have a6 := hP.a6_lt
  rintro ⟨A1, A2, A3, A4⟩
  rcases k3 with ⟨s, i, h1, h2, rfl, h3⟩ | k3
  · -- the way ends on a leg
    obtain rfl : i = 3 := by omega
    obtain ⟨j, j1, j2, rfl⟩ := toLeg k2 h1.2.1 h2 (by omega) s2.1
    obtain rfl : j = 2 := by omega
    by_cases h0 : s = 0
    · subst h0
      have hs0 : X.s = 0 := by have := h1.1; omega
      obtain ⟨c1, c2⟩ := hX.start hs0
      have e3 : P.leg n 0 3 = P.a5 := rfl
      have e2 : P.leg n 0 2 = P.a1 := rfl
      rw [e3, e2, nC_b hP hn a5, nC_b hP hn a1] at A3
      have hw := nS_lt hP a5
      refine fC_off hP hn hw (nS_lt hP a1) c2 (A3 ((inner_iff hP hn (hm hw)).2 fun e => ?_))
      rcases base_cases hP hn hw with ⟨-, e', -⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩
      · exact c1 (e'.symm.trans e)
      all_goals rw [e'] at e; unfold Piece.u at e; omega
    · have hsn := h1.2.1
      have e3 : P.leg n s 3 = P.u (s - 1) 6 := ite_eq_right h0
      have e2 : P.leg n s 2 = P.u (s - 1) 0 := ite_eq_right h0
      rw [e3, e2, nC_eq (u_lt (by omega) (by decide)), nC_eq (u_lt (by omega) (by decide)), nS_u hP, nS_u hP] at A3
      obtain ⟨q1, q2⟩ := step_u hP hn (t := s - 1) (j := 7) (t' := s - 1) (j' := 3) (by omega) (by omega) rfl
      have := A3 q1
      rw [show nS 6 = 7 from rfl, q2] at this
      exact absurd this (by simp only [niS, nS, Piece.u]; norm_num)
  -- the last two edges lie in the piece
  rcases k2 with ⟨s, i, h1, h2, rfl, h3⟩ | k2
  · obtain rfl : i = 2 := by omega
    exact absurd s2.1 (fromLeg h1.2.1 h2 (by omega) k3)
  have b3 := (xs_facts hP hn hX k3).1
  have b2 := (xs_facts hP hn hX k2).1
  have fin : ∀ {v0 v1}, u0 = v0 → u1 = v1 → (v0 = P.a6 ∨ ∃ r, (v0, r) ∈ X.xs) → (v1 = P.a0 ∨ ∃ r, (v1, r) ∈ X.xs) → False := by
    rintro v0 v1 rfl rfl m0 m1
    have mem : ∀ {v}, (v = P.a6 ∨ v = P.a0 ∨ ∃ r, (v, r) ∈ X.xs) → v ∈ P.a6 :: P.a0 :: X.xs.map (·.1) := by
      rintro v (rfl | rfl | ⟨r, h⟩)
      · simp
      · simp
      · simp only [List.mem_cons, List.mem_map]; exact .inr (.inr ⟨_, h, rfl⟩)
    have b0 : u0 < P.B := by rcases m0 with rfl | ⟨r, h⟩; exacts [a6, (xs_facts hP hn hX h).1]
    have b1 : u1 < P.B := by rcases m1 with rfl | ⟨r, h⟩; exacts [a0, (xs_facts hP hn hX h).1]
    have nx : ∀ {u v}, u < P.B → v < P.B → P.fS n (P.eS n u) = P.fS n v ∧ v ≠ P.eS n u →
        decide (P.o0 u = P.f0 v ∧ v ≠ P.e0 u) = true := by
      intro u v hu hv ⟨e1, e2⟩
      obtain ⟨o1, o2⟩ := other hP hn hu
      rw [o1, fS_b n hv] at e1
      refine decide_eq_true ⟨lab_inj ha hn o2 (hP.code v hv) e1, fun e => e2 ?_⟩
      rw [e, e_in hu (e ▸ hv)]
    have hap := hX.apex
    simp only [apexB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hap
    have t := hap u0 (mem (m0.elim .inl fun h => .inr (.inr h))) u1 (mem (.inr m1))
    have t := (t.resolve_left (by rw [nx b0 b1 s0]; simp)) u2 (mem (.inr (.inr ⟨_, k2⟩)))
    have t := (t.resolve_left (by rw [nx b1 b2 s1]; simp)) u3 (mem (.inr (.inr ⟨_, k3⟩)))
    have t := t.resolve_left (by rw [nx b2 b3 s2]; simp)
    have ein : ∀ {w}, w < P.B → P.e0 w ≠ w → (P.conf n).inner w = true := by
      intro w hw c1
      refine (inner_iff hP hn (hm hw)).2 fun e => ?_
      rcases base_cases hP hn hw with ⟨-, e', -⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩
      · exact c1 (e'.symm.trans e)
      all_goals rw [e'] at e; unfold Piece.u at e; omega
    have viol : ∀ {u v}, u < P.B → v < P.B → decide (P.e0 (nS v) ≠ nS v) = true ∧ P.off (nS v) (nS u) = true →
        ¬ ((P.conf n).inner ((P.conf n).nC v) = true → (P.conf n).fC ((P.conf n).nC v) = (P.conf n).nC u) := by
      intro u v hu hv ⟨c1, c2⟩ A
      rw [nC_b hP hn hv, nC_b hP hn hu] at A
      exact fC_off hP hn (nS_lt hP hv) (nS_lt hP hu) c2 (A (ein (nS_lt hP hv) (of_decide_eq_true c1)))
    simp only [Bool.and_eq_true] at t
    rcases t with ((t | t) | t) | ⟨⟨t1, t2⟩, t3⟩
    · exact viol b0 b1 t A1
    · exact viol b1 b2 t A2
    · exact viol b2 b3 t A3
    · obtain ⟨t1, t1'⟩ := of_decide_eq_true t1
      have t2 := of_decide_eq_true t2
      have w0 := nS_lt hP b0
      have w1 := ni_lt hP hn t1
      have e1 : (P.conf n).fC (nS u0) = niS (P.e0 (nS u0)) := by rw [fC_eq hP hn (hm w0), e_in w0 t1]
      rw [nC_b hP hn b0, nC_b hP hn b3, e1] at A4
      exact fC_off hP hn w1 (nS_lt hP b3) t3 (A4 (ein w0 t1') (ein w1 t2))
  rcases k1 with ⟨s, i, h1, h2, rfl, h3⟩ | k1
  · obtain rfl : i = 1 := by omega
    obtain ⟨j, j1, j2, rfl⟩ := toLeg k0 h1.2.1 h2 (by omega) s0.1
    obtain rfl : j = 0 := by omega
    by_cases hsn : s = n
    · subst hsn
      exact fin (v0 := P.a6) (v1 := P.a0) (ite_eq_left rfl) (ite_eq_left rfl) (.inl rfl) (.inl rfl)
    · have := h1.2.1; have := h1.2.2
      have e0 : P.leg n s 0 = P.u s 5 := ite_eq_right hsn
      rw [e0, nC_eq (u_lt (by omega) (by decide)), nC_b hP hn b3, nS_u hP] at A4
      obtain ⟨q1, q2⟩ := step_u hP hn (t := s) (j := 3) (t' := s) (j' := 7) (by omega) (by omega) rfl
      obtain ⟨q4, q3⟩ := step_u hP hn (t := s) (j := 6) (t' := s + 1) (j' := 5) (by omega) (by omega) (ite_eq_right (by omega))
      rw [show nS 5 = 3 from rfl, q2, show niS 7 = 6 from rfl, q3] at A4
      have := A4 q1 q4
      have := nS_lt hP b3
      simp only [show niS 5 = 4 from rfl, Piece.u] at *
      omega
  · rcases k0 with ⟨s, i, h1, h2, rfl, h3⟩ | k0
    · obtain rfl : i = 0 := by omega
      exact absurd s0.1 (fromLeg h1.2.1 h2 (by omega) k1)
    · exact fin rfl rfl (.inr ⟨_, k0⟩) (.inr ⟨_, k1⟩)

/-- **The contraction is legal in every member of the right parity.** -/
theorem csparse (hpar : n % 2 = X.s % 2) : (P.conf n).CSparse (P.In X n) := by
  have lt : ∀ {y}, P.In X n y → y < P.B + 9 * n ∧ P.eS n y ≠ y := fun h =>
    let ⟨_, h⟩ := rk_of h; ⟨(rk_lt hP hn hX h).1, (rk_lt hP hn hX h).2.1⟩
  have stp : ∀ {r u}, (P.conf n).XWalk (P.In X n) r u → ∀ i, i + 1 < r →
      P.fS n (P.eS n (u i)) = P.fS n (u (i + 1)) ∧ u (i + 1) ≠ P.eS n (u i) := by
    intro r u w i hi
    obtain ⟨h1, h2⟩ := w.2 i hi
    have l1 := (lt (w.1 i (by omega))).1
    have l2 := (lt (w.1 (i + 1) hi)).1
    rw [eC_eq l1, face_eq (edge_cases hP hn l1).1, face_eq l2] at h1
    rw [eC_eq l1] at h2
    exact ⟨h1, h2⟩
  refine ⟨fun y hy => ⟨(lt hy).1, (inner_iff hP hn (lt hy).1).2 (lt hy).2⟩, fun y hy => ?_, fun y hy => ?_, fun y z hy hz => in_sep hP hn hX hy hz,
    fun u w => ?_, fun u w => ?_⟩
  · rw [eC_eq (lt hy).1]; exact in_edge hP hn hX hy
  · rw [nC_eq (lt hy).1]; exact in_node hP hn hX hy (lt hy).1
  · choose! r hr using fun i (hi : i < 5) => rk_of (w.1 i hi)
    have d : ∀ i, i + 1 < 5 → r (i + 1) < r i := fun i hi =>
      rk_step hP hn hX (hr i (by omega)) (hr (i + 1) hi) (stp w i hi).1 (stp w i hi).2
    have := (rk_lt hP hn hX (hr 0 (by omega))).2.2.2
    have := d 0 (by omega); have := d 1 (by omega); have := d 2 (by omega); have := d 3 (by omega)
    have := (rk_lt hP hn hX (hr 4 (by omega))).2.2.1
    simp only [Nat.zero_add, Nat.reduceAdd] at *
    omega
  · choose! r hr using fun i (hi : i < 4) => rk_of (w.1 i hi)
    have d : ∀ i, i + 1 < 4 → r (i + 1) < r i := fun i hi =>
      rk_step hP hn hX (hr i (by omega)) (hr (i + 1) hi) (stp w i hi).1 (stp w i hi).2
    have e0 := (rk_lt hP hn hX (hr 0 (by omega))).2.2.2
    have d0 := d 0 (by omega); have d1 := d 1 (by omega); have d2 := d 2 (by omega)
    have e3 := (rk_lt hP hn hX (hr 3 (by omega))).2.2.1
    simp only [Nat.zero_add, Nat.reduceAdd] at d0 d1 d2
    refine in_apex hP hn hX hpar (fun i hi => ?_) (stp w)
    have : r i = 4 - i := by interval_cases i <;> omega
    exact this ▸ hr i hi

end Fam.Piece
