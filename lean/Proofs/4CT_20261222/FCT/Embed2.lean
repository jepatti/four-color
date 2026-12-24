module

public import FCT.Embed

@[expose] public section

/-!
# Realisations are injective: the shortest bad pair

Continues `FCT.Embed`. `nobad`: no bad pair along a kernel path of length at most 5.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function FCT.Dred

universe u

variable {D : Type u} [DecidableEq D] [Finite D]

/-- The finite fact used in the pentagon case: no ring face of `C` is adjacent to five
different kernel faces. -/
def Ring4 (C : Conf) : Prop := ∀ Q < C.k, ∀ l : List ℕ, l.Nodup →
  (∀ P ∈ l, ∃ y < C.m, C.face y = P ∧ C.k ≤ P ∧ C.face (C.eC y) = Q) → l.length ≤ 4

theorem nodup5 {C : Conf} {u : ℕ → ℕ} (h : ∀ i j, i < j → j < 5 → C.face (u i) ≠ C.face (u j)) :
    [C.face (u 0), C.face (u 1), C.face (u 2), C.face (u 3), C.face (u 4)].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨h 0 1 (by omega) (by omega), h 0 2 (by omega) (by omega), h 0 3 (by omega) (by omega),
    h 0 4 (by omega) (by omega)⟩, ⟨h 1 2 (by omega) (by omega), h 1 3 (by omega) (by omega),
    h 1 4 (by omega) (by omega)⟩, ⟨h 2 3 (by omega) (by omega), h 2 4 (by omega) (by omega)⟩,
    h 3 4 (by omega) (by omega)⟩

/-- Everything the injectivity proof uses, bundled. -/
structure EmbCtx (C : Conf) (G : Map D) (rep : ℕ → ℕ) (φ : ℕ → D) : Prop where
  S : C.Spec
  cub : ∀ y < C.m, C.nC (C.nC (C.nC y)) = y
  npc : ∀ y < C.m, C.face (C.nC y) ≠ C.face y
  hrep : ∀ y < C.m, rep (C.face y) < C.m ∧ ∃ i, (C.fC)^[i] (rep (C.face y)) = y ∧
    ∀ j < i, C.inner ((C.fC)^[j] (rep (C.face y))) = true
  hlen : ∀ y < C.m, C.k ≤ C.face y → (C.fC)^[C.flen (C.face y)] y = y
  hφn : ∀ y < C.m, G.n (φ y) = φ (C.nC y)
  hφe : ∀ y < C.m, C.inner y = true → G.e (φ y) = φ (C.eC y)
  hper : ∀ y < C.m, C.k ≤ C.face y → minimalPeriod G.f (φ y) = C.flen (C.face y)
  hp : G.Plain
  hP : G.Planar
  hb : G.Bridgeless
  hmin : G.MinBelow
  hc : G.Cubic
  hn : G.NoPinch
  hnc : ¬ G.FourColorable

namespace EmbCtx

variable {C : Conf} {G : Map D} {rep : ℕ → ℕ} {φ : ℕ → D} (X : EmbCtx C G rep φ)
include X

theorem inr {y : ℕ} (hy : y < C.m) (hk : C.k ≤ C.face y) : C.inner y = true := inner_of_k X.S hy hk

theorem sameF {y y' : ℕ} (hy : y < C.m) (hy' : y' < C.m) (h : C.face y = C.face y') :
    G.f.SameCycle (φ y) (φ y') := FCT.Map.sameF X.S rep X.hrep φ X.hφn X.hφe X.hp hy hy' h

theorem kinj {y y' : ℕ} (hy : y < C.m) (hy' : y' < C.m) (h : C.face y = C.face y')
    (hk : C.k ≤ C.face y) (he : φ y = φ y') : y = y' :=
  FCT.Map.kinj X.S rep X.hrep X.hlen φ X.hφn X.hφe X.hper X.hp hy hy' h hk he

theorem ksurj {y : ℕ} (hy : y < C.m) (hk : C.k ≤ C.face y) {d : D}
    (h : G.f.SameCycle (φ y) d) : ∃ y' < C.m, C.face y' = C.face y ∧ φ y' = d :=
  FCT.Map.ksurj X.S φ X.hφn X.hφe X.hp hy hk h

theorem phi_f {y : ℕ} (hy : y < C.m) (h : C.inner y = true) : G.f (φ y) = φ (C.fC y) :=
  FCT.Map.phi_f X.S φ X.hφn X.hφe X.hp hy h

theorem phi_ni {y : ℕ} (hy : y < C.m) : G.n.symm (φ y) = φ (C.ni y) :=
  phi_ni' X.S φ X.hφn hy

theorem ni_lt {y : ℕ} (hy : y < C.m) : C.ni y < C.m := X.S.ni_lt y hy
theorem nC_lt {y : ℕ} (hy : y < C.m) : C.nC y < C.m := X.S.nC_lt y hy
theorem eC_lt {y : ℕ} (hy : y < C.m) : C.eC y < C.m := X.S.eC_lt y hy
theorem fC_lt {y : ℕ} (hy : y < C.m) : C.fC y < C.m := fC_lt' X.S hy

theorem face_ni {y : ℕ} (hy : y < C.m) (h : C.inner y = true) :
    C.face (C.ni y) = C.face (C.eC y) := FCT.Map.face_ni X.S hy h

theorem ni_eq {y : ℕ} (hy : y < C.m) : C.ni y = C.nC (C.nC y) := FCT.Map.ni_eq X.S X.cub hy

theorem ni_nC {y : ℕ} (hy : y < C.m) : C.ni (C.nC y) = y := by
  rw [X.ni_eq (X.nC_lt hy)]; exact X.cub y hy

theorem ni_ni {y : ℕ} (hy : y < C.m) : C.ni (C.ni y) = C.nC y := by
  rw [X.ni_eq (X.ni_lt hy), X.ni_eq hy, X.cub _ (X.nC_lt hy)]

theorem nC_fC {y : ℕ} (hy : y < C.m) : C.nC (C.fC y) = C.eC y := X.S.n_ni _ (X.eC_lt hy)

theorem face_fC {y : ℕ} (hy : y < C.m) (h : C.inner y = true) : C.face (C.fC y) = C.face y :=
  X.S.face_f y hy h

theorem face_eC_eC {y : ℕ} (hy : y < C.m) : C.eC (C.eC y) = y := X.S.ee y hy

/-- The predecessor of a kernel dart along its face. -/
theorem pred {y : ℕ} (hy : y < C.m) (hk : C.k ≤ C.face y) :
    ∃ y' < C.m, C.face y' = C.face y ∧ C.fC y' = y ∧ C.eC y' = C.nC y := by
  set L := C.flen (C.face y)
  have hL : 0 < L := List.length_pos_of_mem (a := y) (by simp [hy])
  have h1 := fC_iter_k X.S hy hk (L - 1)
  refine ⟨_, h1.1, h1.2, ?_, ?_⟩
  · rw [← iterate_succ_apply' C.fC, show (L - 1).succ = L by omega]; exact X.hlen y hy hk
  · have hf : C.fC ((C.fC)^[L - 1] y) = y := by
      rw [← iterate_succ_apply' C.fC, show (L - 1).succ = L by omega]; exact X.hlen y hy hk
    have := X.nC_fC h1.1; rw [hf] at this; exact this.symm

theorem e_phi {y : ℕ} (hy : y < C.m) (hk : C.k ≤ C.face y) : G.e (φ y) = φ (C.eC y) :=
  X.hφe y hy (X.inr hy hk)

theorem bad_of {v : ℕ → ℕ} {r' : ℕ} (hv : PathOK C v r') (hr : 0 < r') {a z : ℕ} (ha : a < C.m)
    (hz : z < C.m) (h0 : C.face (v 0) = C.face a) (hend : C.face (C.eC (v (r' - 1))) = C.face z)
    (hne : C.face a ≠ C.face z) (hs : G.f.SameCycle (φ a) (φ z)) : BadAt C G φ v r' := by
  have hv0 := (hv.1 0 hr).1
  have hve := X.eC_lt (hv.1 (r' - 1) (by omega)).1
  refine ⟨hv, hr, by rw [h0, hend]; exact hne, ?_⟩
  exact ((X.sameF hv0 ha h0).trans hs).trans (X.sameF hz hve hend.symm)

theorem bad_one (u : ℕ → ℕ) : ¬ BadAt C G φ u 1 := by
  rintro ⟨hu, -, -, hs⟩
  obtain ⟨h0, hk0⟩ := hu.1 0 (by omega)
  simp only [show 1 - 1 = 0 from rfl] at hs
  rw [← X.e_phi h0 hk0] at hs
  exact X.hb _ hs

theorem bad_two (u : ℕ → ℕ) : ¬ BadAt C G φ u 2 := by
  rintro ⟨hu, -, hne, hs⟩
  obtain ⟨h0, hk0⟩ := hu.1 0 (by omega)
  obtain ⟨h1, hk1⟩ := hu.1 1 (by omega)
  have hf01 : C.face (C.eC (u 0)) = C.face (u 1) := by simpa using hu.2 0 (by omega)
  simp only [show 2 - 1 = 1 from rfl] at hne hs
  have he0 := X.eC_lt h0
  have hk' : C.k ≤ C.face (C.eC (u 0)) := hf01 ▸ hk1
  have d12 : G.f.SameCycle (φ (C.eC (u 0))) (φ (u 1)) := X.sameF he0 h1 hf01
  have e1 : G.e (φ (C.eC (u 0))) = φ (u 0) := by rw [X.e_phi he0 hk', X.face_eC_eC h0]
  have e2 : G.e (φ (u 1)) = φ (C.eC (u 1)) := X.e_phi h1 hk1
  have := one_edge X.hp X.hP X.hb X.hmin X.hc X.hn X.hnc d12 (by rw [e1, e2]; exact hs)
  have := X.kinj he0 h1 hf01 hk' this
  apply hne; rw [← this, X.face_eC_eC h0]

section Ind

variable {u : ℕ → ℕ} {r : ℕ} (hB : BadAt C G φ u r)
  (hIH : ∀ r' < r, ∀ v, ¬ BadAt C G φ v r')
include hB hIH

theorem loopfree {i j : ℕ} (hij : i < j) (hj : j < r) : C.face (u i) ≠ C.face (u j) := by
  intro hf
  obtain ⟨hu, hr, hne, hs⟩ := hB
  have h0 := (hu.1 0 hr).1
  have hl := (hu.1 (r - 1) (by omega)).1
  apply hIH (r - (j - i)) (by omega) _
  refine X.bad_of (hu.cut hij hj hf) (by omega) h0 (X.eC_lt hl) ?_ ?_ hne hs
  · split_ifs with h
    · rfl
    · rw [show 0 + (j - i) = j by omega, ← hf, show i = 0 by omega]
  · rw [ite_eq_right (by omega), show r - (j - i) - 1 + (j - i) = r - 1 by omega]

theorem fdist {i j : ℕ} (hi : i < r) (hj : j < r) (hij : i ≠ j) :
    ¬ G.f.SameCycle (φ (u i)) (φ (u j)) := by
  intro hs
  obtain ⟨hu, hr, hne, hs'⟩ := hB
  rcases lt_or_gt_of_ne hij with h | h
  · have hfij := X.loopfree ⟨hu, hr, hne, hs'⟩ hIH h hj
    apply hIH (j - i) (by omega) _
    refine X.bad_of (hu.sub h.le hj.le) (by omega) (hu.1 i hi).1 (hu.1 j hj).1 rfl ?_ hfij hs
    rw [show i + (j - i - 1) = j - 1 by omega]
    have := hu.2 (j - 1) (by omega); rwa [show j - 1 + 1 = j by omega] at this
  · have hfij := X.loopfree ⟨hu, hr, hne, hs'⟩ hIH h hi
    apply hIH (i - j) (by omega) _
    refine X.bad_of (hu.sub h.le hi.le) (by omega) (hu.1 j hj).1 (hu.1 i hi).1 rfl ?_ hfij hs.symm
    rw [show j + (i - j - 1) = i - 1 by omega]
    have := hu.2 (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this

theorem ringF {i j : ℕ} (hi : i < r) (hj : j < r) (hs : G.f.SameCycle (φ (u i)) (φ (u j))) :
    i = j := by
  by_contra h; exact X.fdist hB hIH hi hj h hs

theorem ringR {i : ℕ} (hi : i < r) :
    G.f.SameCycle (G.e (φ (u i))) (φ (u ((i + 1) % r))) := by
  obtain ⟨hu, hr, hne, hs⟩ := hB
  obtain ⟨h1, hk1⟩ := hu.1 i hi
  rw [X.e_phi h1 hk1]
  by_cases h : i + 1 < r
  · rw [Nat.mod_eq_of_lt h]
    exact X.sameF (X.eC_lt h1) (hu.1 _ h).1 (hu.2 i h)
  · have : i = r - 1 := by omega
    subst this
    rw [show r - 1 + 1 = r by omega, Nat.mod_self]
    exact hs.symm

theorem ringX (hr3 : 3 ≤ r) {i j : ℕ} (hi : i < r) (hj : j < r)
    (h : φ (u i) = φ (u j) ∨ φ (u i) = G.e (φ (u j))) : i = j := by
  rcases h with h | h
  · exact X.ringF hB hIH hi hj (by rw [h])
  · have h1 : i = (j + 1) % r := X.ringF hB hIH hi (Nat.mod_lt _ (by omega))
      (by rw [h]; exact X.ringR hB hIH hj)
    have h2 : G.e (φ (u ((j + 1) % r))) = φ (u j) := by rw [← h1, h, (X.hp _).1]
    have h3 := X.ringR hB hIH (Nat.mod_lt (j + 1) (show 0 < r by omega))
    rw [h2] at h3
    have h4 := X.ringF hB hIH hj (Nat.mod_lt _ (by omega)) h3
    exfalso
    rcases Nat.lt_or_ge (j + 1) r with h5 | h5
    · rw [Nat.mod_eq_of_lt h5] at h4
      rcases Nat.lt_or_ge (j + 1 + 1) r with h6 | h6
      · rw [Nat.mod_eq_of_lt h6] at h4; omega
      · rw [Nat.mod_eq_sub_mod h6, Nat.mod_eq_of_lt (by omega)] at h4; omega
    · have : j + 1 = r := by omega
      rw [this, Nat.mod_self] at h4
      rw [Nat.mod_eq_of_lt (show 0 + 1 < r by omega)] at h4; omega

/-- A chord between non-consecutive ring faces gives a shorter bad pair. -/
theorem chord_kill {p q : ℕ} (hpq : p + 1 < q) (hq : q < r) (hn0 : ¬ (p = 0 ∧ q = r - 1))
    (hadj : RAdj G (fun i => φ (u i)) p q) : False := by
  obtain ⟨d, h1, h2⟩ := hadj.symm X.hp
  obtain ⟨hu, hr, hne, hs⟩ := hB
  obtain ⟨hq', hkq⟩ := hu.1 q hq
  obtain ⟨hp', hkp⟩ := hu.1 p (by omega)
  obtain ⟨y, hy, hfy, rfl⟩ := X.ksurj hq' hkq h1
  have hky : C.k ≤ C.face y := hfy ▸ hkq
  rw [X.e_phi hy hky] at h2
  by_cases hQ : C.face (C.eC y) = C.face (u p)
  · -- shortcut: jump from `u p` to `u q` along `e y`
    have hv := hu.jump (v := C.eC y) (by omega : p < q) hq (X.eC_lt hy) hQ
      (by rw [X.face_eC_eC hy, hfy])
    apply hIH (p + 1 + (r - q)) (by omega) _
    refine X.bad_of hv (by omega) (hu.1 0 hr).1 (X.eC_lt (hu.1 (r - 1) (by omega)).1) ?_ ?_ hne hs
    · split_ifs with h3 h4
      · rfl
      · rw [hQ, show p = 0 by omega]
      · omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show p + 1 + (r - q) - 1 - p - 1 + q = r - 1 by omega]
  · have hv := hu.snoc (p := p) (q := q) (by omega) hq hy hfy
    apply hIH (q - p + 1) (by omega) _
    refine X.bad_of hv (by omega) hp' (X.eC_lt hy) ?_ ?_ (Ne.symm hQ) h2
    · rw [ite_eq_left (by omega), Nat.add_zero]
    · rw [ite_eq_right (by omega)]

end Ind

theorem two_path {a b : ℕ} (ha : a < C.m) (hak : C.k ≤ C.face a) (hb : b < C.m)
    (hbk : C.k ≤ C.face b) (hab : C.face (C.eC a) = C.face b) {a' z : ℕ} (ha' : a' < C.m)
    (hz : z < C.m) (h0 : C.face a = C.face a') (hend : C.face (C.eC b) = C.face z)
    (hne : C.face a' ≠ C.face z) (hs : G.f.SameCycle (φ a') (φ z)) :
    BadAt C G φ (fun t => if t = 0 then a else b) 2 :=
  X.bad_of (PathOK.two ha hak hb hbk hab) (by omega) ha' hz (by simpa using h0) (by simpa using hend)
    hne hs

theorem node_rot {y w : D} (hw : w = y ∨ w = G.n y ∨ w = G.n.symm y) {a : D}
    (h : G.f.SameCycle a y ∨ G.f.SameCycle a (G.n y) ∨ G.f.SameCycle a (G.n.symm y)) :
    G.f.SameCycle a w ∨ G.f.SameCycle a (G.n w) ∨ G.f.SameCycle a (G.n.symm w) := by
  have n2 : ∀ z, G.n (G.n z) = G.n.symm z := nn_eq X.hc
  have i2 : ∀ z, G.n.symm (G.n.symm z) = G.n z := ninv2 X.hc
  rcases hw with rfl | rfl | rfl
  · exact h
  · rw [n2, Equiv.symm_apply_apply]; tauto
  · rw [Equiv.apply_symm_apply, i2]; tauto

theorem bad_three (u : ℕ → ℕ) (hIH : ∀ r' < 3, ∀ v, ¬ BadAt C G φ v r') : ¬ BadAt C G φ u 3 := by
  intro hB
  have hF := fun i j (hi : i < 3) (hj : j < 3) h => X.ringF hB hIH (i := i) (j := j) hi hj h
  obtain ⟨y, hy⟩ := tri_node (x := fun i => φ (u i)) X.hp X.hP X.hb X.hmin X.hc X.hn X.hnc
    (fun i j hi hj h => X.ringX hB hIH le_rfl hi hj h) hF (fun i hi => X.ringR hB hIH hi)
  have hR1 := X.ringR hB hIH (i := 1) (by omega)
  obtain ⟨hu, hr, hne, hs⟩ := hB
  obtain ⟨h0, hk0⟩ := hu.1 0 (by omega)
  obtain ⟨h1, hk1⟩ := hu.1 1 (by omega)
  obtain ⟨h2, hk2⟩ := hu.1 2 (by omega)
  have f01 : C.face (C.eC (u 0)) = C.face (u 1) := by simpa using hu.2 0 (by omega)
  have f12 : C.face (C.eC (u 1)) = C.face (u 2) := by simpa using hu.2 1 (by omega)
  simp only [show 3 - 1 = 2 from rfl] at hne hs
  -- the dart of the node on the face of `u 1`
  obtain ⟨w, hw1, hwy⟩ : ∃ w, G.f.SameCycle (φ (u 1)) w ∧ (w = y ∨ w = G.n y ∨ w = G.n.symm y) := by
    rcases hy 1 (by omega) with h | h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h, Or.inr (Or.inr rfl)⟩
  have hyw : ∀ j < 3, G.f.SameCycle (φ (u j)) w ∨ G.f.SameCycle (φ (u j)) (G.n w) ∨
      G.f.SameCycle (φ (u j)) (G.n.symm w) := fun j hj => X.node_rot hwy (hy j hj)
  obtain ⟨v, hv, hfv, rfl⟩ := X.ksurj h1 hk1 hw1
  have hkv : C.k ≤ C.face v := hfv ▸ hk1
  rw [X.hφn v hv, X.phi_ni hv] at hyw
  obtain ⟨v', hv', hfv', -, hev'⟩ := X.pred hv hkv
  have hkv' : C.k ≤ C.face v' := hfv' ▸ hkv
  have n0 : ¬ G.f.SameCycle (φ (u 0)) (φ v) := fun h =>
    absurd (hF 0 1 (by omega) (by omega) (h.trans hw1.symm)) (by omega)
  have n2 : ¬ G.f.SameCycle (φ (u 2)) (φ v) := fun h =>
    absurd (hF 2 1 (by omega) (by omega) (h.trans hw1.symm)) (by omega)
  have hnv := X.nC_lt hv
  have hiv := X.ni_lt hv
  have he1 := X.eC_lt h1
  have hk1' : C.k ≤ C.face (C.eC (u 1)) := f12 ▸ hk2
  have hs1 : G.f.SameCycle (φ (C.eC (u 1))) (φ (u 2)) := X.sameF he1 h2 f12
  have hfni : C.face (C.ni v) = C.face (C.eC v) := X.face_ni hv (X.inr hv hkv)
  rcases hyw 0 (by omega) with a0 | a0 | a0
  · exact n0 a0
  all_goals rcases hyw 2 (by omega) with a2 | a2 | a2
  all_goals first
    | exact n2 a2
    | exact absurd (hF 0 2 (by omega) (by omega) (a0.trans a2.symm)) (by omega)
    | skip
  · -- case A: `u 0` at `n v`, `u 2` at `n⁻¹ v`
    have q0 : C.face (C.nC v) = C.face (u 0) := by
      by_contra hq
      apply hIH 2 (by omega) _
      exact X.two_path h0 hk0 hv' hkv' (by rw [f01, hfv', hfv]) h0 hnv rfl (by rw [hev'])
        (Ne.symm hq) a0
    have q2 : C.face (C.ni v) = C.face (u 2) := by
      by_contra hq
      apply hIH 2 (by omega) _
      refine X.two_path he1 hk1' hv hkv (by rw [X.face_eC_eC h1, hfv]) he1 hiv rfl hfni.symm
        (by rw [f12]; exact Ne.symm hq) (hs1.trans a2)
    have hkiv : C.k ≤ C.face (C.ni v) := q2 ▸ hk2
    have hz0 := X.eC_lt hiv
    have fz0 : C.face (C.eC (C.ni v)) = C.face (u 0) := by
      rw [← X.face_ni hiv (X.inr hiv hkiv), X.ni_ni hv, q0]
    apply hIH 2 (by omega) _
    exact X.two_path hz0 (fz0 ▸ hk0) h2 hk2 (by rw [X.face_eC_eC hiv, q2]) h0 (X.eC_lt h2) fz0 rfl
      hne hs
  · -- case B: `u 0` at `n⁻¹ v`, `u 2` at `n v`
    have q0 : C.face (C.ni v) = C.face (u 0) := by
      by_contra hq
      apply hIH 2 (by omega) _
      exact X.two_path h0 hk0 hv hkv (by rw [f01, hfv]) h0 (X.eC_lt hv) rfl rfl
        (by rw [← hfni]; exact Ne.symm hq) (a0.trans (X.sameF hiv (X.eC_lt hv) hfni))
    have q2 : C.face (C.nC v) = C.face (u 2) := by
      by_contra hq
      apply hIH 2 (by omega) _
      refine X.two_path he1 hk1' hv' hkv' (by rw [X.face_eC_eC h1, hfv', hfv]) he1 hnv rfl
        (by rw [hev']) (by rw [f12]; exact Ne.symm hq) (hs1.trans a2)
    have hkiv : C.k ≤ C.face (C.ni v) := q0 ▸ hk0
    apply hIH 2 (by omega) _
    exact X.two_path hiv hkiv h2 hk2 (by rw [← X.face_ni hiv (X.inr hiv hkiv), X.ni_ni hv, q2])
      h0 (X.eC_lt h2) q0 rfl hne hs

theorem bad_four (u : ℕ → ℕ) (hIH : ∀ r' < 4, ∀ v, ¬ BadAt C G φ v r') : ¬ BadAt C G φ u 4 := by
  intro hB
  rcases quad_chord (x := fun i => φ (u i)) X.hp X.hP X.hb X.hmin X.hc X.hn X.hnc
    (fun i j hi hj h => X.ringX hB hIH (by omega) hi hj h) (fun i j hi hj h => X.ringF hB hIH hi hj h)
    (fun i hi => X.ringR hB hIH hi) with h | h
  · exact X.chord_kill hB hIH (p := 0) (q := 2) (by omega) (by omega) (by omega) h
  · exact X.chord_kill hB hIH (p := 1) (q := 3) (by omega) (by omega) (by omega) h

theorem e_finv (z : D) : G.e (G.f.symm z) = G.n z := by
  have h : G.f (G.e (G.n z)) = z := by rw [f_e']; simp
  conv_lhs => rw [← h]
  rw [Equiv.symm_apply_apply, (X.hp _).1]

theorem sc_finv (z : D) : G.f.SameCycle (G.f.symm z) z := by
  have := sc_f (G := G) (G.f.symm z); rwa [Equiv.apply_symm_apply] at this

theorem sc_e_ninv (z : D) : G.f.SameCycle (G.e (G.n.symm z)) (G.n z) := by
  have := sc_f (G := G) (G.e (G.n.symm z)); rwa [f_e', ninv2 X.hc] at this

theorem bad_five (u : ℕ → ℕ) (hIH : ∀ r' < 5, ∀ v, ¬ BadAt C G φ v r') (h4 : Ring4 C) :
    ¬ BadAt C G φ u 5 := by
  intro hB
  have lf : ∀ i j, i < j → j < 5 → C.face (u i) ≠ C.face (u j) :=
    fun i j hij hj => X.loopfree hB hIH hij hj
  rcases pent_ring (x := fun i => φ (u i)) X.hp X.hP X.hb X.hmin X.hc X.hn X.hnc
    (fun i j hi hj h => X.ringX hB hIH (by omega) hi hj h) (fun i j hi hj h => X.ringF hB hIH hi hj h)
    (fun i hi => X.ringR hB hIH hi) with hch | ⟨w, -, hw⟩ | ⟨w, -, hw⟩
  · rcases hch with h | h | h | h | h
    · exact X.chord_kill hB hIH (p := 0) (q := 2) (by omega) (by omega) (by omega) h
    · exact X.chord_kill hB hIH (p := 0) (q := 3) (by omega) (by omega) (by omega) h
    · exact X.chord_kill hB hIH (p := 1) (q := 3) (by omega) (by omega) (by omega) h
    · exact X.chord_kill hB hIH (p := 1) (q := 4) (by omega) (by omega) (by omega) h
    · exact X.chord_kill hB hIH (p := 2) (q := 4) (by omega) (by omega) (by omega) h
  all_goals obtain ⟨hu, hr, hne, hs⟩ := hB
  all_goals simp only [show 5 - 1 = 4 from rfl] at hne hs
  all_goals have hl : ∀ i < 5, u i < C.m := fun i hi => (hu.1 i hi).1
  all_goals have hk : ∀ i < 5, C.k ≤ C.face (u i) := fun i hi => (hu.1 i hi).2
  all_goals have fe : ∀ i < 4, C.face (C.eC (u i)) = C.face (u (i + 1)) := fun i hi => hu.2 i (by omega)
  · -- the side of `K`: one face `w` at every node `n (u i)`
    have key : ∀ i < 4, C.face (C.nC (u (i + 1))) = C.face (C.nC (u i)) := by
      intro i hi
      have hui := hl i (by omega); have hui1 := hl (i + 1) (by omega)
      have hki1 := hk (i + 1) (by omega)
      have hin := X.inr hui (hk i (by omega))
      set a := C.ni (u i)
      have ha : a < C.m := X.ni_lt hui
      have hfa : C.face a = C.face (u (i + 1)) := by rw [X.face_ni hui hin, fe i hi]
      have hka : C.k ≤ C.face a := hfa ▸ hki1
      have d12 : G.f.SameCycle (φ a) (G.f.symm (φ (u (i + 1)))) :=
        (X.sameF ha hui1 hfa).trans (X.sc_finv _).symm
      have ed : G.f.SameCycle (G.e (φ a)) (G.e (G.f.symm (φ (u (i + 1))))) := by
        rw [X.e_finv, ← X.phi_ni hui]
        exact ((X.sc_e_ninv _).trans (hw i (by omega)).symm).trans (hw (i + 1) (by omega))
      have heq := one_edge X.hp X.hP X.hb X.hmin X.hc X.hn X.hnc d12 ed
      have hf : φ (C.fC a) = φ (u (i + 1)) := by
        rw [← X.phi_f ha (X.inr ha hka), heq, Equiv.apply_symm_apply]
      have hfc := X.kinj (X.fC_lt ha) hui1 (by rw [X.face_fC ha (X.inr ha hka), hfa])
        (by rw [X.face_fC ha (X.inr ha hka)]; exact hka) hf
      rw [← hfc, X.nC_fC ha, ← X.face_ni ha (X.inr ha hka), X.ni_ni hui]
    have hQ : ∀ i < 5, C.face (C.nC (u i)) = C.face (C.nC (u 0)) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih => rw [key i (by omega), ih (by omega)]
    -- the darts before `u i` on their faces reach `Q`
    have pr : ∀ i < 5, ∃ y < C.m, C.face y = C.face (u i) ∧ C.k ≤ C.face (u i) ∧
        C.face (C.eC y) = C.face (C.nC (u 0)) := by
      intro i hi
      obtain ⟨y, hy, hfy, -, hey⟩ := X.pred (hl i hi) (hk i hi)
      exact ⟨y, hy, hfy, hk i hi, by rw [hey, hQ i hi]⟩
    by_cases hQk : C.k ≤ C.face (C.nC (u 0))
    · obtain ⟨p0, hp0, hfp0, -, hep0⟩ := pr 0 (by omega)
      have hn4 := X.nC_lt (hl 4 (by omega))
      have hkq4 : C.k ≤ C.face (C.nC (u 4)) := by rw [hQ 4 (by omega)]; exact hQk
      obtain ⟨t, ht, hft, -, het⟩ := X.pred hn4 hkq4
      have hin4 := X.inr (hl 4 (by omega)) (hk 4 (by omega))
      apply hIH 2 (by omega) _
      refine X.two_path hp0 (hfp0 ▸ hk 0 (by omega)) ht (hft ▸ hkq4)
        (by rw [hep0, hft, hQ 4 (by omega)]) (hl 0 (by omega)) (X.eC_lt (hl 4 (by omega))) hfp0 ?_
        hne hs
      rw [het, ← X.ni_eq (hl 4 (by omega)), X.face_ni (hl 4 (by omega)) hin4]
    · have := h4 (C.face (C.nC (u 0))) (by omega) _ (nodup5 lf) (by
        intro P hP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl | rfl
        · exact pr 0 (by omega)
        · exact pr 1 (by omega)
        · exact pr 2 (by omega)
        · exact pr 3 (by omega)
        · exact pr 4 (by omega))
      simp at this
  · -- the side of `Kᶜ`: one face `w` at every node `n (e (u i))`
    have key : ∀ i < 4, C.face (C.nC (C.eC (u (i + 1)))) = C.face (C.nC (C.eC (u i))) := by
      intro i hi
      have hui := hl i (by omega); have hui1 := hl (i + 1) (by omega)
      have hki1 := hk (i + 1) (by omega)
      have hin := X.inr hui (hk i (by omega))
      have hin1 := X.inr hui1 hki1
      set b := C.eC (u i)
      have hb : b < C.m := X.eC_lt hui
      have hfb : C.face b = C.face (u (i + 1)) := fe i hi
      have hkb : C.k ≤ C.face b := hfb ▸ hki1
      have hf1 := X.fC_lt hui1
      have hff1 := X.face_fC hui1 hin1
      have hin1' := X.inr hf1 (hff1 ▸ hki1)
      have d12 : G.f.SameCycle (G.f.symm (φ b)) (G.f (φ (u (i + 1)))) :=
        ((X.sc_finv _).trans (X.sameF hb hui1 hfb)).trans (sc_f _)
      have ed : G.f.SameCycle (G.e (G.f.symm (φ b))) (G.e (G.f (φ (u (i + 1))))) := by
        rw [X.e_finv, G.f_eq_n_inv_e X.hp, ← X.hφe _ hui hin]
        refine ((hw i (by omega)).symm.trans (hw (i + 1) (by omega))).trans (X.sc_e_ninv _).symm
      have heq := one_edge X.hp X.hP X.hb X.hmin X.hc X.hn X.hnc d12 ed
      have hf : φ b = φ (C.fC (C.fC (u (i + 1)))) := by
        rw [← X.phi_f hf1 hin1', ← X.phi_f hui1 hin1, ← heq, Equiv.apply_symm_apply]
      have hbb := X.kinj hb (X.fC_lt hf1)
        (by rw [X.face_fC hf1 hin1', hff1, hfb]) hkb hf
      rw [hbb, X.nC_fC hf1, ← X.face_ni hf1 hin1', X.ni_eq hf1, ← X.nC_fC hui1]
    have hQ : ∀ i < 5, C.face (C.nC (C.eC (u i))) = C.face (C.nC (C.eC (u 0))) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih => rw [key i (by omega), ih (by omega)]
    have pr : ∀ i < 5, ∃ y < C.m, C.face y = C.face (u i) ∧ C.k ≤ C.face (u i) ∧
        C.face (C.eC y) = C.face (C.nC (C.eC (u 0))) := by
      intro i hi
      have hui := hl i hi
      have hin := X.inr hui (hk i hi)
      have hb := X.eC_lt hui
      have hinb := inner_eC X.S hui hin
      have ha := X.ni_lt hb
      have hfa : C.face (C.ni (C.eC (u i))) = C.face (u i) := by
        rw [X.face_ni hb hinb, X.face_eC_eC hui]
      refine ⟨_, ha, hfa, hk i hi, ?_⟩
      rw [← X.face_ni ha (X.inr ha (hfa ▸ hk i hi)), X.ni_ni hb, hQ i hi]
    by_cases hQk : C.k ≤ C.face (C.nC (C.eC (u 0)))
    · obtain ⟨a0, ha0, hfa0, -, hea0⟩ := pr 0 (by omega)
      have hb4 := X.eC_lt (hl 4 (by omega))
      have hn4 := X.nC_lt hb4
      have hkq4 : C.k ≤ C.face (C.nC (C.eC (u 4))) := by rw [hQ 4 (by omega)]; exact hQk
      apply hIH 2 (by omega) _
      refine X.two_path ha0 (hfa0 ▸ hk 0 (by omega)) hn4 hkq4
        (by rw [hea0, hQ 4 (by omega)]) (hl 0 (by omega)) hb4 hfa0 ?_ hne hs
      rw [← X.face_ni hn4 (X.inr hn4 hkq4), X.ni_nC hb4]
    · have := h4 (C.face (C.nC (C.eC (u 0)))) (by omega) _ (nodup5 lf) (by
        intro P hP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl | rfl
        · exact pr 0 (by omega)
        · exact pr 1 (by omega)
        · exact pr 2 (by omega)
        · exact pr 3 (by omega)
        · exact pr 4 (by omega))
      simp at this

/-- **No bad pair** along kernel paths of length at most five. -/
theorem nobad (h4 : Ring4 C) : ∀ r ≤ 5, ∀ u, ¬ BadAt C G φ u r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr u hB
    have hIH : ∀ r' < r, ∀ v, ¬ BadAt C G φ v r' := fun r' h v => ih r' h (by omega) v
    rcases Nat.lt_or_ge r 6 with h | h
    · interval_cases r
      · exact absurd hB.2.1 (by omega)
      · exact X.bad_one u hB
      · exact X.bad_two u hB
      · exact X.bad_three u hIH hB
      · exact X.bad_four u hIH hB
      · exact X.bad_five u hIH h4 hB
    · omega

theorem iter_n {y : ℕ} (hy : y < C.m) (i : ℕ) :
    (C.nC)^[i] y < C.m ∧ φ ((C.nC)^[i] y) = (⇑G.n)^[i] (φ y) := by
  induction i with
  | zero => exact ⟨hy, rfl⟩
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih.2, X.hφn _ ih.1]
    exact ⟨X.nC_lt ih.1, rfl⟩

/-- **Realisations are injective**, given a kernel face at every node of `C` and short kernel
paths between every kernel face and every other face. -/
theorem inj (h4 : Ring4 C)
    (hkn : ∀ y < C.m, ∃ j < 3, C.k ≤ C.face ((C.nC)^[j] y))
    (hdist : ∀ a < C.m, ∀ b < C.m, C.k ≤ C.face a → C.face a ≠ C.face b →
      ∃ u r, r ≤ 5 ∧ PathOK C u r ∧ 0 < r ∧ C.face (u 0) = C.face a ∧
        C.face (C.eC (u (r - 1))) = C.face b) :
    ∀ y < C.m, ∀ y' < C.m, φ y = φ y' → y = y' := by
  intro y hy y' hy' he
  obtain ⟨j, hj, hkj⟩ := hkn y hy
  obtain ⟨j', hj', hkj'⟩ := hkn y' hy'
  obtain ⟨ha, hφa⟩ := X.iter_n hy j
  obtain ⟨hb, hφb⟩ := X.iter_n hy' j'
  set a := (C.nC)^[j] y
  set b := (C.nC)^[j'] y'
  have n3 : ∀ z, (⇑G.n)^[3] z = z := fun z => X.hc z
  have hya : φ y = (⇑G.n)^[3 - j] (φ a) := by
    rw [hφa, ← iterate_add_apply, show 3 - j + j = 3 by omega, n3]
  obtain ⟨hc', hφc⟩ := X.iter_n ha (j' + (3 - j))
  set c := (C.nC)^[j' + (3 - j)] a
  have hbc : φ c = φ b := by
    rw [hφc, hφb, ← he, hya, ← iterate_add_apply, iterate_add_apply]
  by_cases hf : C.face c = C.face b
  · have hcb := X.kinj hc' hb hf (hf ▸ hkj') hbc
    have c3 : ∀ z < C.m, (C.nC)^[3] z = z := fun z hz => X.cub z hz
    have e1 : (C.nC)^[j'] y' = (C.nC)^[j'] y := by
      show b = _
      rw [← hcb]
      show (C.nC)^[j' + (3 - j)] ((C.nC)^[j] y) = _
      rw [← iterate_add_apply, show j' + (3 - j) + j = j' + 3 by omega, iterate_add_apply, c3 y hy]
    have := congrArg (C.nC)^[3 - j'] e1
    rw [← iterate_add_apply, ← iterate_add_apply, show 3 - j' + j' = 3 by omega, c3 y hy,
      c3 y' hy'] at this
    exact this.symm
  · obtain ⟨u, r, hr5, hu, hr, h0, hend⟩ := hdist b hb c hc' hkj' (Ne.symm hf)
    exfalso; apply X.nobad h4 r hr5 u
    exact X.bad_of hu hr hb hc' h0 hend (Ne.symm hf) (by rw [hbc])

/-- A realisation in a minimal counterexample is an occurrence. -/
def occ (h4 : Ring4 C)
    (hkn : ∀ y < C.m, ∃ j < 3, C.k ≤ C.face ((C.nC)^[j] y))
    (hdist : ∀ a < C.m, ∀ b < C.m, C.k ≤ C.face a → C.face a ≠ C.face b →
      ∃ u r, r ≤ 5 ∧ PathOK C u r ∧ 0 < r ∧ C.face (u 0) = C.face a ∧
        C.face (C.eC (u (r - 1))) = C.face b) : Occ C G where
  φ := φ
  inj := X.inj h4 hkn hdist
  hn := X.hφn
  he := X.hφe

end EmbCtx

end FCT.Map
