module

public import Fam.Strip

@[expose] public section

/-!
# Every member of a family is a configuration

For a piece that passes `ok`, the member `conf n` is a valid configuration for every `n ≥ 1` (`Piece.valid`), and all darts on
one face are joined by steps along that face (`Piece.conn`).
-/

namespace FCT.Dred.Conf

variable (C : Conf)

theorem valid_of_spec (S : C.Spec) (h : ∀ y < C.m, C.ni (C.nC y) = y) : C.valid = true := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨fun y hy => ⟨⟨⟨⟨⟨⟨⟨⟨S.nC_lt y hy, S.ni_lt y hy⟩, S.n_ni y hy⟩, h y hy⟩, S.eC_lt y hy⟩, S.ee y hy⟩, ?_⟩, S.face_lt y hy⟩, ?_⟩,
    S.k_le⟩, S.k_pos⟩, fun i hi => ⟨⟨⟨S.ring_lt i hi, S.ring_cut i hi⟩, S.ring_face i hi⟩, S.ring_walk i hi⟩⟩, fun i hi j hj => ?_⟩, S.ex_inner⟩
  · cases hi : C.inner y
    · exact .inl rfl
    · exact .inr (S.face_f y hy hi)
  · cases hi : C.inner y
    · exact .inr (S.cut_ring y hy hi)
    · exact .inl rfl
  · by_cases e : C.ring i = C.ring j
    · exact .inr (S.ring_inj i hi j hj e)
    · exact .inl e

/-- `j` steps along a face across inner edges -/
def Along : ℕ → ℕ → ℕ → Prop
  | 0, y, z => y = z
  | j + 1, y, z => C.inner y = true ∧ Along j (C.fC y) z

variable {C}

theorem Along.walk : ∀ {j f y z : ℕ}, C.Along j y z → C.inner z = false → j ≤ f → C.walk f y = z
  | 0, 0, _, _, h, _, _ => h
  | 0, f + 1, y, z, h, hz, _ => by have h : y = z := h; subst h; simp [Conf.walk, hz]
  | j + 1, 0, _, _, _, _, hf => absurd hf (by omega)
  | j + 1, f + 1, y, z, h, hz, hf => by simp only [Conf.walk, h.1, ite_true]; exact h.2.walk hz (by omega)

/-- joined by steps along a face -/
abbrev Joined (C : Conf) : ℕ → ℕ → Prop := Relation.EqvGen fun a b => a < C.m ∧ C.inner a = true ∧ b = C.fC a

theorem Along.joined (S : ∀ y < C.m, C.fC y < C.m) : ∀ {j y z : ℕ}, C.Along j y z → y < C.m → C.Joined y z
  | 0, _, _, h, _ => h ▸ .refl _
  | _ + 1, y, _, h, hy => .trans _ _ _ (.rel _ _ ⟨hy, h.1, rfl⟩) (h.2.joined S (S y hy))

end FCT.Dred.Conf

namespace Fam.Piece

open FCT.Dred (Conf)
open FCT FCT.Dred.Conf

variable {P : Piece} (hP : P.Ok) {n : ℕ} (hn : 1 ≤ n)
include hP hn

theorem e_a1 : P.eS n P.a1 = P.u 0 1 := by rw [eS_b n hP.a1_lt, hP.e_a1]; unfold dec u; split_ifs <;> omega
theorem e_a5 : P.eS n P.a5 = P.u 0 5 := by rw [eS_b n hP.a5_lt, hP.e_a5]; unfold dec u; split_ifs <;> omega
theorem e_a0 : P.eS n P.a0 = P.u (n - 1) 0 := by rw [eS_b n hP.a0_lt, hP.e_a0]; unfold dec u; split_ifs <;> omega
theorem e_a6 : P.eS n P.a6 = P.u (n - 1) 6 := by rw [eS_b n hP.a6_lt, hP.e_a6]; unfold dec u; split_ifs <;> omega

omit hP hn in
theorem e_in {y : ℕ} (hy : y < P.B) (h : P.e0 y < P.B) : P.eS n y = P.e0 y := by
  rw [eS_b n hy]; unfold dec; split_ifs <;> omega

omit hP hn in
theorem u_lt {t j : ℕ} (ht : t < n) (hj : j < 9) : P.u t j < P.B + 9 * n := by unfold u; omega

omit hP hn in
theorem u_ge {t j : ℕ} : P.B ≤ P.u t j := by unfold u; omega

/-- the four ways to leave the piece -/
theorem base_cases {y : ℕ} (hy : y < P.B) :
    (P.e0 y < P.B ∧ P.eS n y = P.e0 y ∧ P.e0 (P.e0 y) = y ∧
      ((P.e0 y = y ∧ P.f0 y ≠ 1 ∧ P.f0 y ≤ P.l + 5 ∧ P.r0 (P.f0 y) = y) ∨ (P.e0 y ≠ y ∧ P.f0 (niS (P.e0 y)) = P.f0 y))) ∨
    (y = P.a1 ∧ P.f0 y = P.l + 9 ∧ P.eS n y = P.u 0 1) ∨ (y = P.a5 ∧ P.f0 y = P.l + 8 ∧ P.eS n y = P.u 0 5) ∨
    (y = P.a0 ∧ P.f0 y = P.l + 6 ∧ P.eS n y = P.u (n - 1) 0) ∨ (y = P.a6 ∧ P.f0 y = 1 ∧ P.eS n y = P.u (n - 1) 6) := by
  rcases hP.edge y hy with ⟨h1, h2, h3⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact .inl ⟨h1, e_in hy h1, h2, h3⟩
  · exact .inr (.inl ⟨h1, h2, h1 ▸ e_a1 hP hn⟩)
  · exact .inr (.inr (.inl ⟨h1, h2, h1 ▸ e_a5 hP hn⟩))
  · exact .inr (.inr (.inr (.inl ⟨h1, h2, h1 ▸ e_a0 hP hn⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h1, h2, h1 ▸ e_a6 hP hn⟩)))

omit hP hn in
theorem lab_hub : P.lab n (P.l + 9) = P.k n := by unfold lab; split_ifs <;> omega
omit hP hn in
theorem lab_p0 : P.lab n (P.l + 8) = P.p0 n := by unfold lab; split_ifs <;> omega
omit hP hn in
theorem lab_pn : P.lab n (P.l + 6) = P.p0 n + n := by unfold lab; split_ifs <;> omega
omit hP hn in
theorem lab_r1 : P.lab n (P.l + 5) = P.a := by unfold lab; split_ifs <;> omega
omit hP hn in
theorem lab_rn : P.lab n 1 = P.a + n := ite_eq_left rfl

theorem ni_lt {y : ℕ} (h : y < P.B) : niS y < P.B := by have := hn; exact niS_lt hP.B3 h

/-- the other end of a run edge -/
theorem unit_cases {t j : ℕ} (ht : t < n) (hj : j < 9) :
    P.eS n (P.u t j) < P.B + 9 * n ∧ P.eS n (P.eS n (P.u t j)) = P.u t j ∧
      (j ≠ 8 → P.fS n (niS (P.eS n (P.u t j))) = P.unitF n t j) ∧ (P.eS n (P.u t j) = P.u t j ↔ j = 8) := by
  have a0 := hP.a0_lt; have a1 := hP.a1_lt; have a5 := hP.a5_lt; have a6 := hP.a6_lt
  rw [eS_u n hj]
  interval_cases j <;> simp only [unitE]
  · split_ifs with h
    · obtain rfl : t = n - 1 := by omega
      refine ⟨by omega, e_a0 hP hn, fun _ => ?_, iff_of_false (by unfold u; omega) (by decide)⟩
      rw [fS_b n (ni_lt hP hn a0), hP.n0, lab_hub]; rfl
    · refine ⟨u_lt (by omega) (by omega), ?_, fun _ => ?_, iff_of_false (by simp only [u]; omega) (by decide)⟩
      · rw [eS_u n (by omega)]; simp [unitE]
      · rw [niS_u hP, fS_u n (by decide)]; simp [niS, unitF]
  · split_ifs with h
    · subst h
      refine ⟨by omega, e_a1 hP hn, fun _ => ?_, by unfold u; omega⟩
      rw [fS_b n (ni_lt hP hn a1), hP.n1, lab_p0]; rfl
    · refine ⟨u_lt (by omega) (by omega), ?_, fun _ => ?_, by simp only [u]; omega⟩
      · rw [eS_u n (by omega)]; simp only [unitE]; split_ifs <;> first | omega | (congr 1; omega)
      · rw [niS_u hP, fS_u n (by decide)]; simp only [niS, unitF]; norm_num; omega
  · refine ⟨u_lt ht (by omega), by rw [eS_u n (by omega)]; rfl, fun _ => ?_, by simp only [u]; omega⟩
    rw [niS_u hP, fS_u n (by decide)]; rfl
  · refine ⟨u_lt ht (by omega), by rw [eS_u n (by omega)]; rfl, fun _ => ?_, by simp only [u]; omega⟩
    rw [niS_u hP, fS_u n (by decide)]; rfl
  · refine ⟨u_lt ht (by omega), by rw [eS_u n (by omega)]; rfl, fun _ => ?_, by simp only [u]; omega⟩
    rw [niS_u hP, fS_u n (by decide)]; rfl
  · split_ifs with h
    · subst h
      refine ⟨by omega, e_a5 hP hn, fun _ => ?_, by unfold u; omega⟩
      rw [fS_b n (ni_lt hP hn a5), hP.r1, (hP.ring _ (by omega) le_rfl).2.2, lab_r1]; rfl
    · refine ⟨u_lt (by omega) (by omega), ?_, fun _ => ?_, by simp only [u]; omega⟩
      · rw [eS_u n (by omega)]; simp only [unitE]; split_ifs <;> first | omega | (congr 1; omega)
      · rw [niS_u hP, fS_u n (by decide)]; simp only [niS, unitF]; norm_num; omega
  · split_ifs with h
    · obtain rfl : t = n - 1 := by omega
      refine ⟨by omega, e_a6 hP hn, fun _ => ?_, by unfold u; omega⟩
      rw [fS_b n (ni_lt hP hn a6), hP.n6, lab_pn]; simp only [unitF]; omega
    · refine ⟨u_lt (by omega) (by omega), ?_, fun _ => ?_, by simp only [u]; omega⟩
      · rw [eS_u n (by omega)]; simp [unitE]
      · rw [niS_u hP, fS_u n (by decide)]; simp only [niS, unitF]; norm_num; omega
  · refine ⟨u_lt ht (by omega), by rw [eS_u n (by omega)]; rfl, fun _ => ?_, by simp only [u]; omega⟩
    rw [niS_u hP, fS_u n (by decide)]; rfl
  · exact ⟨u_lt ht (by omega), by rw [eS_u n (by omega)]; rfl, fun h => absurd rfl h, by simp⟩

/-- the other end of an edge of the piece -/
theorem base_edge {y : ℕ} (hy : y < P.B) :
    P.eS n y < P.B + 9 * n ∧ P.eS n (P.eS n y) = y ∧ (P.eS n y ≠ y → P.fS n (niS (P.eS n y)) = P.lab n (P.f0 y)) := by
  have hu : ∀ {t j}, t < n → j < 9 → P.u t j < P.B + 9 * n := u_lt
  rcases base_cases hP hn hy with ⟨h1, h2, h3, h4⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · rw [h2, e_in h1 (by rw [h3]; exact hy)]
    refine ⟨by omega, h3, fun h => ?_⟩
    rcases h4 with ⟨h, -⟩ | ⟨-, h4⟩
    · contradiction
    · rw [fS_b n (ni_lt hP hn h1), h4]
  all_goals rw [h2, h1, niS_u hP, eS_u n (by decide), fS_u n (by decide)]
  · exact ⟨hu (by omega) (by decide), by simp [unitE], fun _ => by rw [lab_hub]; rfl⟩
  · exact ⟨hu (by omega) (by decide), by simp [unitE], fun _ => by rw [lab_p0]; rfl⟩
  · exact ⟨hu (by omega) (by decide), by simp only [unitE]; rw [ite_eq_left (by omega)], fun _ => by
      rw [lab_pn]; simp only [niS, unitF]; norm_num; omega⟩
  · exact ⟨hu (by omega) (by decide), by simp only [unitE]; rw [ite_eq_left (by omega)], fun _ => by
      rw [lab_rn]; simp only [niS, unitF]; norm_num; omega⟩

theorem edge_cases {y : ℕ} (hy : y < P.B + 9 * n) :
    P.eS n y < P.B + 9 * n ∧ P.eS n (P.eS n y) = y ∧ (P.eS n y ≠ y → P.fS n (niS (P.eS n y)) = P.fS n y) := by
  rcases cases_dart n hy with hb | ⟨t, ht, j, hj, rfl⟩
  · rw [fS_b n hb]; exact base_edge hP hn hb
  · obtain ⟨h1, h2, h3, h4⟩ := unit_cases hP hn ht hj
    rw [fS_u n hj]; exact ⟨h1, h2, fun h => h3 fun e => h (h4.2 e)⟩

theorem inner_iff {y : ℕ} (hy : y < P.B + 9 * n) : (P.conf n).inner y = true ↔ P.eS n y ≠ y := by
  have := hn; have := hP.a_le; simp [Conf.inner, eC_eq hy]

theorem inner_f {y : ℕ} (hy : y < P.B + 9 * n) : (P.conf n).inner y = false ↔ P.eS n y = y := by
  have := hn; have := hP.a_le; simp [Conf.inner, eC_eq hy]

theorem fC_eq {y : ℕ} (hy : y < P.B + 9 * n) : (P.conf n).fC y = niS (P.eS n y) := by
  rw [Conf.fC, eC_eq hy, ni_eq (edge_cases hP hn hy).1]

theorem m3 : (P.B + 9 * n) % 3 = 0 := by have := hP.B3; have := hn; omega

theorem fC_lt : ∀ y < (P.conf n).m, (P.conf n).fC y < (P.conf n).m := fun y hy => by
  rw [fC_eq hP hn hy]; exact niS_lt (m3 hP hn) (edge_cases hP hn hy).1

theorem step_in {y : ℕ} (hy : y < P.B) (h : P.e0 y < P.B) (h' : P.e0 y ≠ y) :
    (P.conf n).inner y = true ∧ (P.conf n).fC y = niS (P.e0 y) := by
  have hm : y < P.B + 9 * n := by omega
  rw [inner_iff hP hn hm, fC_eq hP hn hm, e_in hy h]; exact ⟨h', rfl⟩

/-- one step along a face from a run dart -/
theorem step_u {t j t' j' : ℕ} (ht : t < n) (hj : j < 8) (h : P.unitE n t j = P.u t' j') :
    (P.conf n).inner (P.u t j) = true ∧ (P.conf n).fC (P.u t j) = P.u t' (niS j') := by
  have hm := u_lt (P := P) ht (show j < 9 by omega)
  have hu := unit_cases hP hn ht (show j < 9 by omega)
  rw [inner_iff hP hn hm, fC_eq hP hn hm]
  refine ⟨fun e => by have := hu.2.2.2.1 e; omega, ?_⟩
  rw [eS_u n (by omega), h, niS_u hP]

theorem step_e {y z : ℕ} (hm : y < P.B + 9 * n) (h : P.eS n y = z) (hz : z ≠ y) :
    (P.conf n).inner y = true ∧ (P.conf n).fC y = niS z := by
  rw [inner_iff hP hn hm, fC_eq hP hn hm, h]; exact ⟨hz, rfl⟩

theorem go_along : ∀ f z, z < P.B → ∃ j ≤ f, (P.conf n).Along j z (P.go f z) ∧ P.go f z < P.B
  | 0, z, h => ⟨0, le_rfl, rfl, h⟩
  | f + 1, z, h => by
    unfold go
    split_ifs with hc
    · obtain ⟨j, hj, h1, h2⟩ := go_along f (niS (P.e0 z)) (ni_lt hP hn hc.1)
      obtain ⟨s1, s2⟩ := step_in hP hn h hc.1 hc.2
      exact ⟨j + 1, by omega, ⟨s1, s2 ▸ h1⟩, h2⟩
    · exact ⟨0, by omega, rfl, h⟩

theorem hits_along (r : ℕ) : ∀ f z, z < P.B → P.hits r f z = true → ∃ j, (P.conf n).Along j z r
  | 0, z, _, h => ⟨0, show z = r from of_decide_eq_true h⟩
  | f + 1, z, hz, h => by
    simp only [hits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨hc, h⟩
    · exact ⟨0, rfl⟩
    · obtain ⟨j, hj⟩ := hits_along r f _ (ni_lt hP hn hc.1) h
      obtain ⟨s1, s2⟩ := step_in hP hn hz hc.1 hc.2
      exact ⟨j + 1, s1, s2 ▸ hj⟩

/-- **Every member is a valid configuration.** -/
theorem spec : (P.conf n).Spec := by
  have ha := hP.a_le
  have hB := hP.a0_lt
  have hk : ∀ c, 2 ≤ c → c ≤ P.l + 5 → P.r0 c < P.B + 9 * n ∧ P.eS n (P.r0 c) = P.r0 c ∧ P.fS n (P.r0 c) = P.lab n c := by
    intro c h1 h2
    obtain ⟨r1, r2, r3⟩ := hP.ring c h1 h2
    exact ⟨by omega, by rw [e_in r1 (by rw [r2]; exact r1), r2], by rw [fS_b n r1, r3]⟩
  have hu : ∀ t < n, P.u t 8 < P.B + 9 * n ∧ P.eS n (P.u t 8) = P.u t 8 ∧ P.fS n (P.u t 8) = P.a + t + 1 := fun t ht =>
    ⟨u_lt ht (by decide), eS_u n (by decide), fS_u n (by decide)⟩
  have hr : ∀ i < P.k n, P.rS n i < P.B + 9 * n ∧ P.eS n (P.rS n i) = P.rS n i ∧ P.fS n (P.rS n i) = i := by
    intro i hi
    unfold k at hi
    unfold rS
    split_ifs with h1 h2 h3
    · obtain ⟨a1, a2, a3⟩ := hk (P.l + 4) (by omega) (by omega)
      refine ⟨a1, a2, a3.trans ?_⟩
      unfold lab; split_ifs <;> omega
    · obtain ⟨a1, a2, a3⟩ := hk (P.l + 5) (by omega) (by omega)
      exact ⟨a1, a2, a3.trans (by rw [lab_r1]; exact h2.symm)⟩
    · obtain ⟨a1, a2, a3⟩ := hu (i - P.a - 1) (by omega)
      exact ⟨a1, a2, a3.trans (by omega)⟩
    · obtain ⟨a1, a2, a3⟩ := hk (i + 1 - P.a - n) (by omega) (by omega)
      refine ⟨a1, a2, a3.trans ?_⟩
      unfold lab; split_ifs <;> omega
  have walk : ∀ {y z j}, (P.conf n).Along j y z → z < P.B + 9 * n → P.eS n z = z → j ≤ P.B + 1 → (P.conf n).walk (P.conf n).m y = z :=
    fun h h1 h2 h3 => h.walk ((inner_f hP hn h1).2 h2) (by rw [conf_m]; omega)
  have rw3 : ∀ c, 2 ≤ c → c ≤ P.l + 4 → (P.conf n).walk (P.conf n).m (niS (P.r0 (c + 1))) = P.r0 c := by
    intro c h1 h2
    obtain ⟨j, h3, h4, -⟩ := go_along hP hn P.B (niS (P.r0 (c + 1))) (ni_lt hP hn (hP.ring _ (by omega) (by omega)).1)
    rw [hP.goc c h1 h2] at h4
    obtain ⟨a1, a2, -⟩ := hk c h1 (by omega)
    exact walk h4 a1 a2 (by omega)
  constructor
  case nC_lt => intro y hy; rw [nC_eq hy]; have := m3 hP hn; rw [conf_m] at *; unfold nS; split_ifs <;> omega
  case ni_lt => intro y hy; rw [ni_eq hy]; exact niS_lt (m3 hP hn) hy
  case n_ni =>
    intro y hy
    rw [ni_eq hy, nC_eq (niS_lt (m3 hP hn) hy)]; unfold nS niS; split_ifs <;> omega
  case eC_lt => intro y hy; rw [eC_eq hy]; exact (edge_cases hP hn hy).1
  case ee =>
    intro y hy
    obtain ⟨h1, h2, -⟩ := edge_cases hP hn hy
    rw [eC_eq hy, eC_eq h1, h2]
  case face_f =>
    intro y hy hi
    obtain ⟨h1, -, h3⟩ := edge_cases hP hn hy
    rw [fC_eq hP hn hy, face_eq (niS_lt (m3 hP hn) h1), face_eq hy]
    exact h3 ((inner_iff hP hn hy).1 hi)
  case face_lt =>
    intro y hy
    rw [face_eq hy, conf_nF]
    rcases cases_dart n hy with hb | ⟨t, ht, j, hj, rfl⟩
    · rw [fS_b n hb]; exact lab_lt ha (hP.code y hb)
    · rw [fS_u n hj]; interval_cases j <;> simp only [unitF, k, p0] <;> omega
  case cut_ring =>
    intro y hy hi
    have hi := (inner_f hP hn hy).1 hi
    rw [conf_k]
    suffices h : ∃ i < P.k n, P.rS n i = y from let ⟨i, h1, h2⟩ := h; ⟨i, h1, by rw [ring_eq h1, h2]⟩
    rcases cases_dart n hy with hb | ⟨t, ht, j, hj, rfl⟩
    · have hu' : ∀ t j, P.u t j ≠ y := fun t j => by unfold u; omega
      rcases base_cases hP hn hb with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h2⟩ | ⟨-, -, h2⟩ | ⟨-, -, h2⟩ | ⟨-, -, h2⟩
      · rcases h4 with ⟨-, h4, h5, h6⟩ | ⟨h4, -⟩
        · have := (hP.code y hb).1
          refine ⟨P.lab n (P.f0 y), ?_, ?_⟩
          · unfold lab k; split_ifs <;> omega
          · rw [← h6]
            have : P.f0 (P.r0 (P.f0 y)) = P.f0 y := by rw [h6]
            rw [this]
            generalize P.f0 y = c at *
            unfold lab rS
            split_ifs <;> first | omega | (congr 1; omega)
        · exact absurd (h2.symm.trans hi) h4
      all_goals exact absurd (h2.symm.trans hi) (hu' _ _)
    · obtain rfl := (unit_cases hP hn ht hj).2.2.2.1 hi
      refine ⟨P.a + t + 1, by unfold k; omega, ?_⟩
      unfold rS; split_ifs <;> first | omega | (congr 1; omega)
  case k_le => rw [conf_k, conf_nF]; unfold p0 k; omega
  case k_pos => rw [conf_k]; unfold k; omega
  case ring_lt => intro i hi; rw [conf_k] at hi; rw [ring_eq hi]; exact (hr i hi).1
  case ring_cut => intro i hi; rw [conf_k] at hi; rw [ring_eq hi]; exact (inner_f hP hn (hr i hi).1).2 (hr i hi).2.1
  case ring_face => intro i hi; rw [conf_k] at hi; rw [ring_eq hi, face_eq (hr i hi).1]; exact (hr i hi).2.2
  case ring_inj =>
    intro i hi j hj e
    rw [conf_k] at hi hj
    rw [ring_eq hi, ring_eq hj] at e
    rw [← (hr i hi).2.2, ← (hr j hj).2.2, e]
  case ex_inner => exact ⟨P.a1, by rw [conf_m]; have := hP.a1_lt; omega, (inner_iff hP hn (by have := hP.a1_lt; omega)).2 (by
      rw [e_a1 hP hn]; have := hP.a1_lt; unfold u; omega)⟩
  case ring_walk =>
    intro i hi
    rw [conf_k] at hi
    have hi' : (i + 1) % P.k n < P.k n := Nat.mod_lt _ (by omega)
    rw [conf_k, ring_eq hi, ring_eq hi', ni_eq (hr _ hi').1]
    have hkn : P.k n = n + P.l + 4 := rfl
    have hu8 : ∀ t, niS (P.u t 8) = P.u t 7 := fun t => by rw [niS_u hP]; rfl
    by_cases h1 : i < P.a
    · -- before the run
      rw [Nat.mod_eq_of_lt (by omega)]
      rw [show P.rS n (i + 1) = P.r0 (P.l + 4 + 1) by unfold rS; split_ifs <;> first | omega | rfl,
        show P.rS n i = P.r0 (P.l + 4) by unfold rS; split_ifs; rfl]
      exact rw3 _ (by omega) (by omega)
    by_cases h2 : i ≤ P.a + n - 1
    · -- along the run
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show P.a ≤ i by omega)
      rw [Nat.mod_eq_of_lt (by omega), show P.rS n (P.a + t + 1) = P.u t 8 by
        unfold rS; split_ifs <;> first | omega | (congr 1; omega), hu8]
      obtain ⟨s1, s2⟩ := step_u hP hn (t := t) (j := 7) (t' := t) (j' := 3) (by omega) (by omega) rfl
      by_cases h0 : t = 0
      · subst h0
        obtain ⟨s3, s4⟩ := step_e hP hn (u_lt (by omega) (by decide)) (show P.eS n (P.u 0 5) = P.a5 by rw [eS_u n (by decide)]; rfl)
          (by have := hP.a5_lt; unfold u; omega)
        rw [hP.r1] at s4
        have : P.rS n (P.a + 0) = P.r0 (P.l + 5) := by unfold rS; split_ifs <;> first | omega | rfl
        rw [this]
        exact walk (j := 2) ⟨s1, s2 ▸ ⟨s3, s4⟩⟩ (hk _ (by omega) le_rfl).1 (hk _ (by omega) le_rfl).2.1 (by omega)
      · obtain ⟨s3, s4⟩ := step_u hP hn (t := t) (j := 5) (t' := t - 1) (j' := 6) (by omega) (by omega) (by
          simp only [unitE]; rw [ite_eq_right h0])
        have : P.rS n (P.a + t) = P.u (t - 1) 8 := by unfold rS; split_ifs <;> first | omega | (congr 1; omega)
        rw [this]
        exact walk (j := 2) ⟨s1, s2 ▸ ⟨s3, s4⟩⟩ (hu _ (by omega)).1 (hu _ (by omega)).2.1 (by omega)
    by_cases h3 : i = P.a + n
    · -- the end of the run
      subst h3
      have e1 : P.rS n ((P.a + n + 1) % P.k n) = P.r0 2 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        unfold rS; split_ifs <;> first | omega | (congr 1; omega)
      have e2 : P.rS n (P.a + n) = P.u (n - 1) 8 := by unfold rS; split_ifs <;> first | omega | (congr 1; omega)
      rw [e1, e2]
      obtain ⟨j, h4, h5, -⟩ := go_along hP hn P.B (niS (P.r0 2)) (ni_lt hP hn (hP.ring _ (by omega) (by omega)).1)
      rw [hP.go2] at h5
      obtain ⟨s1, s2⟩ := step_e hP hn (by have := hP.a6_lt; omega) (e_a6 hP hn) (by have := hP.a6_lt; unfold u; omega)
      rw [niS_u hP] at s2
      have app : ∀ {j y z w}, (P.conf n).Along j y z → (P.conf n).inner z = true → (P.conf n).fC z = w → (P.conf n).Along (j + 1) y w := by
        intro j
        induction j with
        | zero => rintro y z w h h1 h2; have h : y = z := h; subst h; exact ⟨h1, h2⟩
        | succ j ih => rintro y z w ⟨h, h'⟩ h1 h2; exact ⟨h, ih h' h1 h2⟩
      exact walk (app h5 s1 s2) (hu _ (by omega)).1 (hu _ (by omega)).2.1 (by omega)
    · -- round the piece
      have e2 : P.rS n i = P.r0 (i + 1 - P.a - n) := by unfold rS; split_ifs <;> first | omega | rfl
      have e1 : P.rS n ((i + 1) % P.k n) = P.r0 (i + 1 - P.a - n + 1) := by
        by_cases h4 : i + 1 = P.k n
        · rw [h4, Nat.mod_self]
          unfold rS; split_ifs <;> first | omega | (congr 1; omega)
        · rw [Nat.mod_eq_of_lt (by omega)]
          unfold rS; split_ifs <;> first | omega | (congr 1; omega)
      rw [e1, e2]
      exact rw3 _ (by omega) (by omega)

theorem valid : (P.conf n).valid = true := by
  refine valid_of_spec _ (spec hP hn) fun y hy => ?_
  have := m3 hP hn
  have h : nS y < P.B + 9 * n := by rw [conf_m] at hy; unfold nS; split_ifs <;> omega
  rw [nC_eq hy, ni_eq h]; unfold nS niS; split_ifs <;> omega

/-- `r` is the chosen dart on the face with label `x` -/
def Root (P : Piece) (n x r : ℕ) : Prop :=
  (∃ c, P.Code c ∧ c ≠ 1 ∧ c ≠ P.l + 6 ∧ x = P.lab n c ∧ r = P.rt c) ∨ (∃ t < n, x = P.p0 n + t + 1 ∧ r = P.u t 2) ∨
    ∃ t < n, x = P.a + t + 1 ∧ r = P.u t 8

omit hP in
theorem lab_far {c t : ℕ} (hc : P.Code c) (h1 : c ≠ 1) (h2 : c ≠ P.l + 6) (ht : t < n) (ha : P.a ≤ 1) :
    P.lab n c ≠ P.p0 n + t + 1 ∧ P.lab n c ≠ P.a + t + 1 := by
  unfold Code at hc; unfold lab p0 k; split_ifs <;> omega

theorem root_unique {x r r' : ℕ} (h : P.Root n x r) (h' : P.Root n x r') : r = r' := by
  have ha := hP.a_le
  rcases h with ⟨c, h1, h2, h3, h4, rfl⟩ | ⟨t, ht, h4, rfl⟩ | ⟨t, ht, h4, rfl⟩ <;>
    rcases h' with ⟨c', k1, k2, k3, k4, rfl⟩ | ⟨t', ht', k4, rfl⟩ | ⟨t', ht', k4, rfl⟩
  · rw [lab_inj ha hn h1 k1 (h4.symm.trans k4)]
  · exact absurd (h4.symm.trans k4) (lab_far hn h1 h2 h3 ht' ha).1
  · exact absurd (h4.symm.trans k4) (lab_far hn h1 h2 h3 ht' ha).2
  · exact absurd (k4.symm.trans h4) (lab_far hn k1 k2 k3 ht ha).1
  · rw [show t = t' by omega]
  · unfold p0 at h4; omega
  · exact absurd (k4.symm.trans h4) (lab_far hn k1 k2 k3 ht ha).2
  · unfold p0 at k4; omega
  · rw [show t = t' by omega]

/-- **All darts on one face are joined along the face.** -/
theorem conn : (P.conf n).Conn := by
  have ha := hP.a_le
  have lt := fC_lt hP hn
  have R1 : ∀ {t j t' j'}, t < n → j < 8 → P.unitE n t j = P.u t' j' → (P.conf n).Joined (P.u t j) (P.u t' (niS j')) := by
    intro t j t' j' ht hj h
    obtain ⟨s1, s2⟩ := step_u hP hn ht hj h
    exact .rel _ _ ⟨u_lt ht (by omega), s1, s2.symm⟩
  have R2 : ∀ {y z}, y < P.B + 9 * n → P.eS n y = z → z ≠ y → (P.conf n).Joined y (niS z) := by
    intro y z h1 h2 h3
    obtain ⟨s1, s2⟩ := step_e hP hn h1 h2 h3
    exact .rel _ _ ⟨h1, s1, s2.symm⟩
  have a0 := hP.a0_lt; have a1 := hP.a1_lt; have a5 := hP.a5_lt; have a6 := hP.a6_lt
  have ne : ∀ {y t j}, y < P.B → P.u t j ≠ y := fun h => by unfold u; omega
  -- the hub
  have hub : ∀ t < n, (P.conf n).Joined P.a1 (P.u t 0) := by
    intro t
    induction t with
    | zero => intro _; have := R2 (by omega) (e_a1 hP hn) (ne a1); rwa [niS_u hP] at this
    | succ t ih =>
      intro ht
      refine .trans _ _ _ (ih (by omega)) ?_
      exact R1 (j := 0) (t' := t + 1) (j' := 1) (by omega) (by omega) (by simp only [unitE]; rw [ite_eq_right (by omega)])
  -- the run pentagons
  have pa : ∀ t < n, (P.conf n).Joined (P.u t 2) (P.u t 3) ∧ (P.conf n).Joined (P.u t 2) (P.u t 6) := by
    intro t ht
    have h1 := R1 (j := 2) (t' := t) (j' := 4) ht (by omega) rfl
    have h2 := R1 (j := 3) (t' := t) (j' := 7) ht (by omega) rfl
    exact ⟨h1, .trans _ _ _ h1 h2⟩
  have pb : ∀ t < n, (P.conf n).Joined (P.u t 4) (P.u t 1) := fun t ht => R1 (j := 4) (t' := t) (j' := 2) ht (by omega) rfl
  have pc : ∀ t < n, 0 < t → (P.conf n).Joined (P.u (t - 1) 2) (P.u t 4) := fun t ht h => by
    refine .trans _ _ _ (pa (t - 1) (by omega)).2 ?_
    refine R1 (j := 6) (t' := t) (j' := 5) (by omega) (by omega) ?_
    simp only [unitE]; rw [ite_eq_right (by omega), show t - 1 + 1 = t by omega]
  have p0' : (P.conf n).Joined P.a5 (P.u 0 4) := by
    have := R2 (by omega) (e_a5 hP hn) (ne a5); rwa [niS_u hP] at this
  have pn : (P.conf n).Joined P.a0 (P.u (n - 1) 2) := by
    have := R2 (by omega) (e_a0 hP hn) (ne a0); rwa [niS_u hP] at this
  -- the ring faces along the run
  have ra : ∀ t < n, (P.conf n).Joined (P.u t 7) (P.u t 5) := fun t ht => R1 (j := 7) (t' := t) (j' := 3) ht (by omega) rfl
  have rb : ∀ t < n, 0 < t → (P.conf n).Joined (P.u t 5) (P.u (t - 1) 8) := fun t ht h =>
    R1 (j := 5) (t' := t - 1) (j' := 6) ht (by omega) (by simp only [unitE]; rw [ite_eq_right (by omega)])
  have rc : (P.conf n).Joined (P.u 0 5) (P.r0 (P.l + 5)) := by
    have := R2 (u_lt (t := 0) (j := 5) (by omega) (by decide)) (show P.eS n (P.u 0 5) = P.a5 by rw [eS_u n (by decide)]; rfl) (ne a5).symm
    rwa [hP.r1] at this
  have rd : (P.conf n).Joined P.a6 (P.u (n - 1) 8) := by
    have := R2 (by omega) (e_a6 hP hn) (ne a6); rwa [niS_u hP] at this
  -- every dart is joined to the chosen dart of its face
  have hroot : ∀ y < P.B + 9 * n, ∃ r, P.Root n (P.fS n y) r ∧ (P.conf n).Joined y r := by
    intro y hy
    have piece : ∀ c r, P.Code c → c ≠ 1 → c ≠ P.l + 6 → P.rt c = r → P.Root n (P.lab n c) r :=
      fun c r h1 h2 h3 h4 => .inl ⟨c, h1, h2, h3, rfl, h4.symm⟩
    have pent : ∀ t < n, P.Root n (P.p0 n + t + 1) (P.u t 2) := fun t ht => .inr (.inl ⟨t, ht, rfl, rfl⟩)
    have ring : ∀ t < n, P.Root n (P.a + t + 1) (P.u t 8) := fun t ht => .inr (.inr ⟨t, ht, rfl, rfl⟩)
    rcases cases_dart n hy with hb | ⟨t, ht, j, hj, rfl⟩
    · obtain ⟨j, hj⟩ := hits_along hP hn _ P.B y hb (hP.hit y hb)
      have h1 := hj.joined lt hy
      rw [fS_b n hb]
      have hc := hP.code y hb
      generalize P.f0 y = c at *
      by_cases e1 : c = 1
      · subst e1
        rw [show P.rt 1 = P.a6 by unfold rt; split_ifs <;> first | omega | rfl] at h1
        refine ⟨_, ?_, .trans _ _ _ h1 rd⟩
        have := ring (n - 1) (by omega)
        rwa [lab_rn, show P.a + n = P.a + (n - 1) + 1 by omega]
      by_cases e2 : c = P.l + 6
      · subst e2
        rw [show P.rt (P.l + 6) = P.a0 by unfold rt; split_ifs <;> first | omega | rfl] at h1
        refine ⟨_, ?_, .trans _ _ _ h1 pn⟩
        have := pent (n - 1) (by omega)
        rwa [lab_pn, show P.p0 n + n = P.p0 n + (n - 1) + 1 by omega]
      exact ⟨_, piece c _ hc e1 e2 rfl, h1⟩
    · rw [fS_u n hj]
      have low : ∃ r, P.Root n (P.p0 n + t) r ∧ (P.conf n).Joined (P.u t 4) r := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · refine ⟨P.a5, ?_, .symm _ _ p0'⟩
          rw [Nat.add_zero, ← lab_p0]
          exact piece _ _ ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (by unfold rt; split_ifs <;> first | omega | rfl)
        · refine ⟨_, ?_, .symm _ _ (pc t ht h)⟩
          have := pent (t - 1) (by omega)
          rwa [show P.p0 n + t = P.p0 n + (t - 1) + 1 by omega]
      have low' : ∃ r, P.Root n (P.a + t) r ∧ (P.conf n).Joined (P.u t 5) r := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · refine ⟨_, ?_, rc⟩
          rw [Nat.add_zero, ← lab_r1 (n := n)]
          exact piece _ _ ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (by unfold rt; split_ifs <;> first | omega | rfl)
        · refine ⟨_, ?_, rb t ht h⟩
          have := ring (t - 1) (by omega)
          rwa [show P.a + t = P.a + (t - 1) + 1 by omega]
      have via : ∀ {x y z}, (P.conf n).Joined y z → (∃ r, P.Root n x r ∧ (P.conf n).Joined z r) →
          ∃ r, P.Root n x r ∧ (P.conf n).Joined y r := fun h ⟨r, h1, h2⟩ => ⟨r, h1, .trans _ _ _ h h2⟩
      interval_cases j <;> simp only [unitF]
      · refine ⟨P.a1, ?_, .symm _ _ (hub t ht)⟩
        rw [← lab_hub]
        exact piece _ _ ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (by unfold rt; split_ifs <;> first | omega | rfl)
      · exact via (.symm _ _ (pb t ht)) low
      · exact ⟨_, pent t ht, .refl _⟩
      · exact ⟨_, pent t ht, .symm _ _ (pa t ht).1⟩
      · exact low
      · exact low'
      · exact ⟨_, pent t ht, .symm _ _ (pa t ht).2⟩
      · exact via (ra t ht) low'
      · exact ⟨_, ring t ht, .refl _⟩
  intro y hy z hz h
  rw [face_eq hy, face_eq hz] at h
  obtain ⟨r, h1, h2⟩ := hroot y hy
  obtain ⟨r', h3, h4⟩ := hroot z hz
  rw [← h] at h3
  exact .trans _ _ _ h2 (root_unique hP hn h1 h3 ▸ .symm _ _ h4)

end Fam.Piece
