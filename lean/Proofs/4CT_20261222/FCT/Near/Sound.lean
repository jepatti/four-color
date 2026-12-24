module

public import FCT.Near.Visit
public import FCT.Rules

@[expose] public section

/-!
# A configuration found by `dev` occurs in the map

`dev_occ`: at a hub whose letters are those returned by `dev`, a minimal counterexample contains the configuration.
-/
namespace FCT.Near
open FCT.Dred FCT.Map Function

variable {C : Conf} {D : Type} [Finite D] {G : Map D}

/-! ### Doors of the hub atlas -/

theorem stdA_par {n p : ℕ} (h : p < 1 + 5 * n) : get (stdA n).par p = stdPar n p := by
  simp [Dred.get, stdA, List.getD_eq_getElem?_getD, h]

theorem stdA_poff {n p : ℕ} (h : p < 1 + 5 * n) : zget (stdA n).poff p = stdOff n p := by
  simp [zget, stdA, List.getD_eq_getElem?_getD, h]

theorem door_std {n p : ℕ} (z : D) (h : p + 1 < 1 + 5 * n) (hl : stdPar n (p + 1) < p + 1) :
    door G z (stdA n) (p + 1) = G.e ((G.f ^ stdOff n (p + 1)) (door G z (stdA n) (stdPar n (p + 1)))) := by
  rw [door_succ G z (stdA n) (by rw [stdA_par h]; exact hl), stdA_par h, stdA_poff h]

theorem door_spoke {n i : ℕ} (z : D) (h : i < n) : door G z (stdA n) (1 + i) = G.e ((⇑G.f)^[i] z) := by
  rw [show 1 + i = i + 1 by omega, door_std (n := n) (p := i) z (by omega) (by simp only [stdPar]; split_ifs <;> omega)]
  have h1 : stdPar n (i + 1) = 0 := by simp only [stdPar]; split_ifs <;> omega
  have h2 : stdOff n (i + 1) = (i : ℤ) := by
    unfold stdOff; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp
  simp only [h1, h2, zpow_natCast, Equiv.Perm.iterate_eq_pow]; simp [door]

theorem door_hat {n i : ℕ} (z : D) (h : i < n) :
    door G z (stdA n) (n + 1 + i) = G.e ((⇑G.f)^[2] (G.e ((⇑G.f)^[(i + 1) % n] z))) := by
  have hm : (i + 1) % n < n := Nat.mod_lt _ (by omega)
  have h1 : stdPar n (n + i + 1) = 1 + (i + 1) % n := by
    simp only [stdPar]; rw [show n + i + 1 - n = i + 1 by omega]; split_ifs <;> omega
  have h2 : stdOff n (n + i + 1) = ((2 : ℕ) : ℤ) := by
    unfold stdOff; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  rw [show n + 1 + i = n + i + 1 by omega, door_std (n := n) (p := n + i) z (by omega) (by rw [h1]; omega), h1, h2, door_spoke z hm]
  simp only [zpow_natCast, Equiv.Perm.iterate_eq_pow]

theorem door_fan {n i t : ℕ} (z : D) (h : i < n) (ht : t < 3) :
    door G z (stdA n) (2 * n + 1 + 3 * i + t) = G.e ((⇑G.f)^[3 + t] (G.e ((⇑G.f)^[i] z))) := by
  have h1 : stdPar n (2 * n + 3 * i + t + 1) = 1 + i := by simp only [stdPar]; split_ifs <;> omega
  have h2 : stdOff n (2 * n + 3 * i + t + 1) = ((3 + t : ℕ) : ℤ) := by
    unfold stdOff; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show (2 * n + 3 * i + t + 1 - 1 - 2 * n) % 3 = t by omega]; push_cast; ring
  rw [show 2 * n + 1 + 3 * i + t = 2 * n + 3 * i + t + 1 by omega, door_std (n := n) (p := 2 * n + 3 * i + t) z (by omega) (by rw [h1]; omega), h1, h2,
    door_spoke z h]
  simp only [zpow_natCast, Equiv.Perm.iterate_eq_pow]

/-- at offset `d - 2` of a spoke of degree `d` lies the next hat -/
theorem hat_alias (hp : G.Plain) (hc : G.Cubic) (a : D) {o : ℕ} (ho : minimalPeriod G.f (G.e a) = o + 2) :
    minimalPeriod G.f (G.e ((⇑G.f)^[o] (G.e a))) = minimalPeriod G.f (G.e ((⇑G.f)^[2] (G.e (G.f a)))) := by
  classical
  have hf : ∀ x, G.f x = G.n.symm (G.e x) := G.f_eq_n_inv_e hp
  have he : ∀ x, G.e (G.e x) = x := fun x => (hp x).1
  have h3 : ∀ x, G.n.symm (G.n.symm x) = G.n x := fun x => by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]; exact (hc x).symm
  set b := (⇑G.f)^[o] (G.e a) with hb
  have h2 : G.f (G.f b) = G.e a := by
    have := isPeriodicPt_minimalPeriod (⇑G.f) (G.e a)
    rw [ho] at this
    rw [hb, ← iterate_succ_apply' (⇑G.f), ← iterate_succ_apply' (⇑G.f)]; exact this
  have hinv : ∀ x y, G.f x = y → x = G.e (G.n y) := fun x y h => by
    rw [← h, hf, Equiv.apply_symm_apply, he]
  have hb' : b = G.e (G.n (G.e (G.n (G.e a)))) := by rw [hinv _ _ (hinv _ _ h2)]
  have key : G.f (G.e ((⇑G.f)^[2] (G.e (G.f a)))) = G.e b := by
    show G.f (G.e (G.f (G.f (G.e (G.f a))))) = _
    rw [hf (G.e (G.f a)), he, hf a, h3, hf (G.n (G.e a)), hf (G.e _), he, h3, hb', he]
  have := Fintype.ofFinite D
  rw [← key]; exact FCT.Map.per_iter _ _ 1

/-! ### The spokes -/

variable [DecidableEq D]

theorem adv_ok {z : D} {st : Fn.St} {φ : ℕ → D} (I : Inv C G z st φ) : ∀ {o y q}, has st.K y = true →
    (fnOf C).adv o y = some q → has st.K q = true ∧ C.inner q = true ∧ φ q = (⇑G.f)^[o] (φ y)
  | 0, y, q, hy, h => by
    simp only [Fn.adv, fnOf_inner] at h
    cases hin : C.inner y with
    | false => rw [hin] at h; cases h
    | true => rw [hin] at h; cases h; exact ⟨hy, hin, rfl⟩
  | o + 1, y, q, hy, h => by
    simp only [Fn.adv, fnOf_inner, fnOf_f] at h
    cases hin : C.inner y with
    | false => rw [hin] at h; cases h
    | true =>
      rw [hin] at h
      obtain ⟨h1, h2⟩ := I.step y hy hin
      obtain ⟨a, b, c⟩ := adv_ok I h1 h
      exact ⟨a, b, by rw [c, ← h2]; rfl⟩

theorem spokes_mono {c : Fn} : ∀ {t y p st st'}, c.spokes t y p st = some st' → ∀ x ∈ st.P, x ∈ st'.P
  | 0, _, _, _, _, h => by simp only [Fn.spokes, Option.some.injEq] at h; subst h; exact fun x hx => hx
  | t + 1, y, p, st, st', h => by
    simp only [Fn.spokes] at h
    split at h
    · cases h
    · rename_i s1 h1
      rw [Bool.cond_eq_ite] at h
      split at h
      · intro x hx; exact spokes_mono h x (by exact visit_mono h1 x hx)
      · cases h

/-- the letters of a list hold at the hub -/
def Holds (G : Map D) (n : ℕ) (z : D) (P : List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ P, minimalPeriod G.f (door G z (stdA n) c.1) = c.2

theorem spokes_ok (S : C.Spec) (hp : G.Plain) {n : ℕ} {z : D} : ∀ {t i y : ℕ} {st st' : Fn.St} {φ : ℕ → D},
    Inv C G z st φ → has st.K y = true → φ y = (⇑G.f)^[i] z → st.S.length = i → i + t ≤ n →
    (fnOf C).spokes t y (i + 1) st = some st' → Holds G n z st'.P → ∃ φ', Inv C G z st' φ' ∧ st'.S.length = i + t
  | 0, i, y, st, st', φ, I, _, _, hS, _, h, _ => by
    simp only [Fn.spokes, Option.some.injEq] at h; subst h; exact ⟨φ, I, hS⟩
  | t + 1, i, y, st, st', φ, I, hy, hφ, hS, hn, h, H => by
    simp only [Fn.spokes, fnOf_e, fnOf_inner, fnOf_f] at h
    split at h
    · cases h
    rename_i s1 h1
    cases hin : C.inner y with
    | false => rw [hin] at h; cases h
    | true =>
    rw [hin, Bool.cond_true] at h
    have hmono := spokes_mono h
    obtain ⟨φ', h2, I', h4, h5, h6, h7, h8⟩ := visit_ok S hp I hy hin h1 (fun d hd _ => by
      have := H _ (hmono _ hd)
      rw [show i + 1 = 1 + i by omega, door_spoke (n := n) (i := i) z (by omega)] at this
      rw [hφ]; exact this)
    obtain ⟨s2, s3⟩ := I'.step y (h4 y hy) hin
    rw [show i + (t + 1) = i + 1 + t by omega]
    refine spokes_ok S hp (t := t) (i := i + 1) (φ := φ') (y := C.fC y) (n := n)
      (st := { K := s1.K, E := s1.E, P := s1.P, S := s1.S ++ [C.eC y] }) ⟨I'.lt, I'.step, I'.per, I'.edge, ?_⟩ s2 ?_ ?_
      (by omega) h H
    · intro j d hd
      rw [h7] at hd
      rcases Nat.lt_or_ge j st.S.length with hj | hj
      · rw [List.getElem?_append_left hj, ← h7] at hd
        exact I'.spoke j d hd
      · rw [List.getElem?_append_right hj] at hd
        have h0 : j - st.S.length = 0 := by
          by_contra hh
          rw [List.getElem?_eq_none (by simp; omega)] at hd; cases hd
        rw [h0] at hd
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
        subst hd
        refine ⟨h5, ?_⟩
        rw [h6, hφ, show j = i by omega]
    · rw [← s3, h2 y hy, hφ]; exact (iterate_succ_apply' _ _ _).symm
    · simp [h7, hS]

/-! ### Hats and fans -/

/-- an entry of `secondL` names the right door -/
def EntOK (n : ℕ) (x : ℕ × ℕ × ℕ) : Prop := x.2.1 < n ∧ (x.1 = 0 ∨
  ∀ (D : Type) [Finite D] (G : Map D) (z : D), door G z (stdA n) x.1 = G.e ((⇑G.f)^[x.2.2] (G.e ((⇑G.f)^[x.2.1] z))))

theorem secondL_ok (n : ℕ) : ∀ x ∈ Fn.secondL n, EntOK n x := by
  intro x hx
  simp only [Fn.secondL, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl | rfl | rfl | rfl | rfl⟩
  · exact ⟨Nat.mod_lt _ (by omega), Or.inr fun D _ G z => door_hat z hi⟩
  · exact ⟨hi, Or.inr fun D _ G z => door_fan (t := 0) z hi (by omega)⟩
  · refine ⟨hi, Or.inr fun D _ G z => ?_⟩
    have := door_fan (G := G) (t := 1) z hi (by omega)
    rw [show 2 * n + 1 + 3 * i + 1 = 2 * n + 2 + 3 * i by omega] at this; exact this
  · refine ⟨hi, Or.inr fun D _ G z => ?_⟩
    have := door_fan (G := G) (t := 2) z hi (by omega)
    rw [show 2 * n + 1 + 3 * i + 2 = 2 * n + 3 + 3 * i by omega] at this; exact this
  all_goals exact ⟨hi, Or.inl rfl⟩

theorem second_mono {c : Fn} {n : ℕ} {st st' : Fn.St} {p j o : ℕ} (h : c.second n st p j o = some st') :
    ∀ x ∈ st.P, x ∈ st'.P := by
  simp only [Fn.second] at h
  split at h
  · cases h; exact fun x hx => hx
  · split at h
    · cases h; exact fun x hx => hx
    · rw [Bool.cond_eq_ite] at h
      split at h
      · cases h; exact fun x hx => hx
      · exact visit_mono h

theorem seconds_mono {c : Fn} {n : ℕ} : ∀ {l st st'}, c.seconds n l st = some st' → ∀ x ∈ st.P, x ∈ st'.P
  | [], _, _, h => by simp only [Fn.seconds, Option.some.injEq] at h; subst h; exact fun x hx => hx
  | (p, j, o) :: l, st, st', h => by
    simp only [Fn.seconds] at h
    split at h
    · cases h
    · rename_i s1 h1
      exact fun x hx => seconds_mono h x (second_mono h1 x hx)

/-- the first `s` steps around the hub, taken modulo `n`, are steps -/
def Around (G : Map D) (n s : ℕ) (z : D) : Prop := ∀ j < s, (⇑G.f)^[(j + 1) % n] z = G.f ((⇑G.f)^[j] z)

theorem second_ok (S : C.Spec) (hp : G.Plain) (hc : G.Cubic) {n s : ℕ} {z : D} (hz : Around G n s z)
    {p j o : ℕ} (hE : EntOK n (p, j, o)) {st st' : Fn.St} {φ : ℕ → D} (I : Inv C G z st φ) (hs : st.S.length ≤ s)
    (h : (fnOf C).second n st p j o = some st') (H : Holds G n z st'.P) : ∃ φ', Inv C G z st' φ' ∧ st'.S = st.S := by
  obtain ⟨hj, hd⟩ := hE
  simp only [Fn.second, fnOf_e, fnOf_F, fnOf_k, fnOf_len] at h
  split at h
  · cases h; exact ⟨φ, I, rfl⟩
  rename_i d hSd
  split at h
  · cases h; exact ⟨φ, I, rfl⟩
  rename_i q hq
  obtain ⟨hdK, hφd⟩ := I.spoke j d hSd
  obtain ⟨a1, a2, a3⟩ := adv_ok I hdK hq
  rw [Bool.cond_eq_ite] at h
  split at h
  · cases h; exact ⟨φ, I, rfl⟩
  rename_i hno
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hno
  obtain ⟨φ', -, I', -, -, -, hS', -⟩ := visit_ok S hp I a1 a2 h (fun e he _ => by
    have h1 := H _ he
    rw [a3, hφd]
    simp only at h1
    cases ha : (Nat.beq (o + 2) (C.flen (C.face d)) && Nat.ble C.k (C.face d)) with
    | true =>
      rw [ha, Bool.cond_true, door_hat z hj] at h1
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at ha
      have h2 := I.per d hdK ha.2
      rw [← ha.1, hφd] at h2
      rw [hat_alias hp hc _ h2, ← h1]
      have hjs : j < st.S.length := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hSd; cases hSd
      rw [hz j (by omega)]
    | false =>
      rw [ha, Bool.cond_false] at h1
      rcases hd with h0 | hd
      · simp only at h0; have := hno.2; rw [ha, Bool.cond_false, h0] at this; cases this
      · rw [← h1]; exact (congrArg (minimalPeriod G.f) (hd D G z)).symm)
  exact ⟨φ', I', hS'⟩

theorem seconds_ok (S : C.Spec) (hp : G.Plain) (hc : G.Cubic) {n s : ℕ} {z : D} (hz : Around G n s z) :
    ∀ {l : List (ℕ × ℕ × ℕ)} {st st' : Fn.St} {φ : ℕ → D}, (∀ x ∈ l, EntOK n x) → Inv C G z st φ → st.S.length ≤ s →
      (fnOf C).seconds n l st = some st' → Holds G n z st'.P → ∃ φ', Inv C G z st' φ'
  | [], _, _, φ, _, I, _, h, _ => by simp only [Fn.seconds, Option.some.injEq] at h; subst h; exact ⟨φ, I⟩
  | (p, j, o) :: l, st, st', φ, hE, I, hs, h, H => by
    simp only [Fn.seconds] at h
    split at h
    · cases h
    · rename_i s1 h1
      obtain ⟨φ1, I1, hS1⟩ := second_ok S hp hc hz (hE _ (by simp)) I hs h1 (fun x hx => H x (seconds_mono h x hx))
      exact seconds_ok S hp hc hz (fun x hx => hE x (List.mem_cons_of_mem _ hx)) I1 (hS1 ▸ hs) h H

/-! ### The ring faces left over -/

theorem rest_mono {c : Fn} : ∀ {l st st'}, c.rest l st = some st' → ∀ x ∈ st.P, x ∈ st'.P
  | [], _, _, h => by simp only [Fn.rest, Option.some.injEq] at h; subst h; exact fun x hx => hx
  | r :: l, st, st', h => by
    simp only [Fn.rest] at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · split at h
      · cases h
      · rename_i s1 h1
        exact fun x hx => rest_mono h x (visit_mono h1 x hx)
    · exact rest_mono h

theorem rest_ok (S : C.Spec) (hp : G.Plain) {z : D} : ∀ {l : List ℕ} {st st' : Fn.St} {φ : ℕ → D}, (∀ r ∈ l, r < C.m) →
    Inv C G z st φ → (fnOf C).rest l st = some st' → ∃ φ', Inv C G z st' φ'
  | [], _, _, φ, _, I, h => by simp only [Fn.rest, Option.some.injEq] at h; subst h; exact ⟨φ, I⟩
  | r :: l, st, st', φ, hl, I, h => by
    have hrm := hl r (by simp)
    simp only [Fn.rest, fnOf_e, fnOf_F, fnOf_k, fnOf_inner] at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
      split at h
      · cases h
      · rename_i s1 h1
        have hee : C.eC (C.eC r) = r := S.ee r hrm
        rw [← hee] at h1
        rw [hee] at h1
        obtain ⟨φ', -, I', -⟩ := visit_ok (q := C.eC r) (p := 0) S hp I hcond.2 (inner_eC S hrm hcond.1.2)
          (by rw [hee]; exact h1) (fun d _ hk => by rw [hee] at hk; have := hcond.1.1.1; omega)
        exact rest_ok S hp (fun x hx => hl x (List.mem_cons_of_mem _ hx)) I' h
    · exact rest_ok S hp (fun x hx => hl x (List.mem_cons_of_mem _ hx)) I h

/-! ### The last edges -/

/-- what a configuration must satisfy to be found injectively; `FCT/Near/Emb.lean` computes it -/
structure Thin (C : Conf) : Prop where
  cub : ∀ y < C.m, C.nC (C.nC (C.nC y)) = y
  npc : ∀ y < C.m, C.face (C.nC y) ≠ C.face y
  hrep : ∃ rep : ℕ → ℕ, ∀ y < C.m, rep (C.face y) < C.m ∧ ∃ i, (C.fC)^[i] (rep (C.face y)) = y ∧
    ∀ j < i, C.inner ((C.fC)^[j] (rep (C.face y))) = true
  hlen : ∀ y < C.m, C.k ≤ C.face y → (C.fC)^[C.flen (C.face y)] y = y
  ring4 : Ring4 C
  hkn : ∀ y < C.m, ∃ j < 3, C.k ≤ C.face ((C.nC)^[j] y)
  hdist : ∀ a < C.m, ∀ b < C.m, C.k ≤ C.face a → C.face a ≠ C.face b →
    ∃ u r, r ≤ 5 ∧ PathOK C u r ∧ 0 < r ∧ C.face (u 0) = C.face a ∧ C.face (C.eC (u (r - 1))) = C.face b
  cut : ∀ y < C.m, C.inner y = false → C.inner (C.nC y) = true ∧ C.inner (C.nC (C.nC y)) = true

variable {φ : ℕ → D}

/-- a known edge gives a step around the node -/
theorem nstep (S : C.Spec) (hp : G.Plain) (hf : ∀ y < C.m, C.inner y = true → G.f (φ y) = φ (C.fC y)) {y : ℕ} (hy : y < C.m)
    (hin : C.inner (C.nC y) = true) (he : G.e (φ (C.nC y)) = φ (C.eC (C.nC y))) (cub : ∀ y < C.m, C.nC (C.nC (C.nC y)) = y) : G.n (φ y) = φ (C.nC y) := by
  have hw := S.nC_lt y hy
  have h1 := hf _ (S.eC_lt _ hw) (inner_eC S hw hin)
  have h2 : C.fC (C.eC (C.nC y)) = y := by
    show C.ni (C.eC (C.eC (C.nC y))) = y
    rw [S.ee _ hw]; rw [ni_eq S cub hw, cub y hy]
  rw [h2, ← he, G.f_eq_n_inv_e hp, (hp _).1] at h1
  rw [← h1, Equiv.apply_symm_apply]

/-- the third edge at a node -/
theorem third (S : C.Spec) (hp : G.Plain) (hc : G.Cubic) (T : Thin C)
    (hf : ∀ y < C.m, C.inner y = true → G.f (φ y) = φ (C.fC y)) {z : ℕ} (hz : z < C.m)
    (h1 : C.inner (C.nC z) = true ∧ G.e (φ (C.nC z)) = φ (C.eC (C.nC z)))
    (h2 : C.inner (C.nC (C.nC z)) = true ∧ G.e (φ (C.nC (C.nC z))) = φ (C.eC (C.nC (C.nC z)))) :
    G.n (φ (C.nC (C.nC z))) = φ z := by
  have a1 := nstep S hp hf hz h1.1 h1.2 T.cub
  have a2 := nstep S hp hf (S.nC_lt z hz) h2.1 h2.2 T.cub
  rw [← a2, ← a1]; exact hc _

theorem closeE_ok (S : C.Spec) (hp : G.Plain) (hc : G.Cubic) (T : Thin C)
    (hf : ∀ y < C.m, C.inner y = true → G.f (φ y) = φ (C.fC y)) : ∀ {l : List ℕ} {E : ℕ}, (∀ y ∈ l, y < C.m) →
    (∀ y, has E y = true → C.inner y = true ∧ G.e (φ y) = φ (C.eC y)) →
    ∀ y, has ((fnOf C).closeE l E) y = true → C.inner y = true ∧ G.e (φ y) = φ (C.eC y)
  | [], E, _, hE => by simpa only [Fn.closeE] using hE
  | z :: l, E, hl, hE => by
    simp only [Fn.closeE, fnOf_inner, fnOf_n, fnOf_e]
    refine closeE_ok S hp hc T hf (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ?_
    cases h : (C.inner z && has E (C.nC z) && has E (C.nC (C.nC z))) with
    | false => exact hE
    | true =>
      simp only [Bool.and_eq_true] at h
      have hz := hl z (by simp)
      have hin := h.1.1
      have a := third S hp hc T hf hz (hE _ h.1.2) (hE _ h.2)
      have hez := S.eC_lt z hz
      have key : G.e (φ z) = φ (C.eC z) := by
        apply G.f.injective
        rw [hf _ hez (inner_eC S hz hin), G.f_eq_n_inv_e hp, (hp _).1, Equiv.symm_apply_eq]
        have : C.fC (C.eC z) = C.nC (C.nC z) := by
          show C.ni (C.eC (C.eC z)) = _
          rw [S.ee z hz]; exact ni_eq S T.cub hz
        rw [this]; exact a.symm
      intro y hy
      rw [Bool.cond_true, has_or2] at hy
      rcases hy with hy | rfl | rfl
      · exact hE y hy
      · exact ⟨hin, key⟩
      · refine ⟨inner_eC S hz hin, ?_⟩
        rw [S.ee z hz, ← key]; exact (hp _).1

theorem closeAll_ok (S : C.Spec) (hp : G.Plain) (hc : G.Cubic) (T : Thin C)
    (hf : ∀ y < C.m, C.inner y = true → G.f (φ y) = φ (C.fC y)) {l : List ℕ} (hl : ∀ y ∈ l, y < C.m) : ∀ {t E : ℕ},
    (∀ y, has E y = true → C.inner y = true ∧ G.e (φ y) = φ (C.eC y)) → (fnOf C).closeAll l t E = true →
    ∀ y ∈ l, C.inner y = true → G.e (φ y) = φ (C.eC y)
  | 0, _, _, h => by cases h
  | t + 1, E, hE, h => by
    simp only [Fn.closeAll, fnOf_inner, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · intro y hy hin
      rcases h y hy with h' | h'
      · rw [hin] at h'; cases h'
      · exact (hE y h').2
    · exact closeAll_ok S hp hc T hf hl (closeE_ok S hp hc T hf hl hE) h

theorem succ_full {K m : ℕ} (h : Nat.succ K = Nat.shiftLeft 1 m) {y : ℕ} (hy : y < m) : has K y = true := by
  have h' : K = 2 ^ m - 1 := by
    have : Nat.shiftLeft 1 m = 2 ^ m := by show 1 <<< m = _; rw [Nat.one_shiftLeft]
    rw [this] at h; omega
  rw [has_eq, h', Nat.testBit_two_pow_sub_one]; simpa using hy

/-- a hub with the letters of `dev` has the configuration around it. Either the degree of the hub is `n`, or the hub is
not in the configuration and the configuration touches less than `n` of its spokes -/
theorem dev_around (S : C.Spec) (T : Thin C) (hG : Good G) {n h : ℕ} {z : D}
    (hz : minimalPeriod G.f z = n ∨ C.face h < C.k ∧ ((fnOf C).run h C.m h).length ≤ n) {P : List (ℕ × ℕ)}
    (hd : (fnOf C).dev n h = some P) (H : Holds G n z P) : Nonempty (Occ C G) := by
  have hp := hG.hp
  have hc := hG.hc
  simp only [Fn.dev, fnOf_F, fnOf_k, fnOf_m, fnOf_len] at hd
  set ring := Nat.blt (C.face h) C.k with hring
  set W := (fnOf C).run h C.m h with hW
  set t := (bif ring then Nat.pred W.length else n) with ht
  rw [Bool.cond_eq_ite] at hd
  split at hd
  swap; · cases hd
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hcond
  obtain ⟨⟨hcl, htn⟩, hker⟩ := hcond
  split at hd
  · cases hd
  rename_i K hput
  split at hd
  · cases hd
  rename_i s1 h1
  split at hd
  · cases hd
  rename_i s2 h2
  split at hd
  · cases hd
  rename_i s3 h3
  rw [Bool.cond_eq_ite] at hd
  split at hd
  swap; · cases hd
  rename_i hfin
  simp only [Bool.and_eq_true, Nat.beq_eq] at hfin
  cases hd
  obtain ⟨nd, hWlt, hK⟩ := put_ok hput
  obtain ⟨hst, hhead⟩ := run_steps (C := C) h C.m h
  rw [← hW] at hst hhead
  obtain ⟨h0, hlast⟩ := closes_last hcl
  have hW0 : W[0] = h := hhead _ (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]; rfl)
  have hhW : h ∈ W := hW0 ▸ List.getElem_mem h0
  have hfc : ∀ y ∈ W, C.face y = C.face h := fun y hy => hst.face S (fun y hy => (hWlt y hy).1) y hy h hhW
  have hrb : ring = true ↔ C.face h < C.k := by rw [hring, Nat.blt_eq]
  let φ0 : ℕ → D := fun y => (⇑G.f)^[W.idxOf y] z
  obtain ⟨n1, n2⟩ := face_new S (b := z) (φ := φ0) (ring := ring) hst nd (fun y hy => (hWlt y hy).1)
    ⟨h0, by rw [hW0]; exact hlast⟩ (fun y hy => by rw [hfc y hy, hrb])
    (fun hf => by
      rcases hker with hk | hk
      · rw [hf] at hk; cases hk
      · have hz' : minimalPeriod G.f z = n := by
          rcases hz with hz | hz
          · exact hz
          · rw [hrb.mpr hz.1] at hf; cases hf
        exact ⟨by rw [hz', hk.1], fun y hy => by rw [hfc y hy, hk.1, hk.2]⟩) (fun y _ => rfl)
  have hK' : ∀ y, has K y = true ↔ y ∈ W := fun y => by rw [hK]; simp [not_has_zero]
  have I0 : Inv C G z { K := K, E := 0, P := [], S := [] } φ0 :=
    { lt := fun y hy => (hWlt y ((hK' y).mp hy)).1
      step := fun y hy hin => ⟨(hK' _).mpr (n1 y ((hK' y).mp hy) hin).1, (n1 y ((hK' y).mp hy) hin).2⟩
      per := fun y hy hk => n2 y ((hK' y).mp hy) hk
      edge := fun y hy => absurd hy (not_has_zero y)
      spoke := fun j d hd => by simp at hd }
  have m2 := seconds_mono h2
  have m3 := rest_mono h3
  have hw : Around G n t z := by
    intro j hj
    rcases hz with hz | hz
    · rw [← iterate_succ_apply' (⇑G.f), ← hz, iterate_mod_minimalPeriod_eq]
    · rw [hrb.mpr hz.1, Bool.cond_true] at ht
      have : W.length ≤ n := hz.2
      rw [Nat.mod_eq_of_lt (by rw [Nat.pred_eq_sub_one] at ht; omega), iterate_succ_apply']
  obtain ⟨φ1, I1, hS1⟩ := spokes_ok S hp (i := 0) (t := t) (n := n) I0 ((hK' h).mpr hhW)
    (by show (⇑G.f)^[W.idxOf h] z = z
        have : W.idxOf h = 0 := by
          have := nd.idxOf_getElem 0 h0
          rwa [hW0] at this
        rw [this]; rfl) rfl (by omega) h1 (fun x hx => H x (m3 x (m2 x hx)))
  obtain ⟨φ2, I2⟩ := seconds_ok S hp hc hw (secondL_ok n) I1 (by omega) h2 (fun x hx => H x (m3 x hx))
  obtain ⟨φ, I⟩ := rest_ok S hp (fun r hr => List.mem_range.mp hr) I2 h3
  have full : ∀ y < C.m, has s3.K y = true := fun y hy => succ_full hfin.1 hy
  have hf : ∀ y < C.m, C.inner y = true → G.f (φ y) = φ (C.fC y) := fun y hy hin => (I.step y (full y hy) hin).2
  have he : ∀ y < C.m, C.inner y = true → G.e (φ y) = φ (C.eC y) := fun y hy =>
    closeAll_ok S hp hc T hf (fun r hr => List.mem_range.mp hr)
      (fun y hy => ⟨(I.edge y hy).1, (I.edge y hy).2.2.2⟩) hfin.2 y (List.mem_range.mpr hy)
  have hn : ∀ y < C.m, G.n (φ y) = φ (C.nC y) := by
    intro y hy
    have hw := S.nC_lt y hy
    cases hin : C.inner (C.nC y) with
    | true => exact nstep S hp hf hy hin (he _ hw hin) T.cub
    | false =>
      obtain ⟨c1, c2⟩ := T.cut _ hw hin
      have w1 := S.nC_lt _ hw
      have := third S hp hc T hf hw ⟨c1, he _ w1 c1⟩ ⟨c2, he _ (S.nC_lt _ w1) c2⟩
      rwa [T.cub y hy] at this
  obtain ⟨rep, hrep⟩ := T.hrep
  have X : EmbCtx C G rep φ :=
    { S := S, cub := T.cub, npc := T.npc, hrep := hrep, hlen := T.hlen, hφn := hn, hφe := he,
      hper := fun y hy hk => I.per y (full y hy) hk, hp := hG.hp, hP := hG.hP, hb := hG.hb, hmin := hG.hmin,
      hc := hG.hc, hn := hG.hn, hnc := hG.hnc }
  exact ⟨X.occ T.ring4 T.hkn T.hdist⟩

/-- **A hub of degree `n` with the letters of `dev` has the configuration around it.** -/
theorem dev_occ (S : C.Spec) (T : Thin C) (hG : Good G) {n h : ℕ} {z : D} (hz : minimalPeriod G.f z = n) {P : List (ℕ × ℕ)}
    (hd : (fnOf C).dev n h = some P) (H : Holds G n z P) : Nonempty (Occ C G) := dev_around S T hG (Or.inl hz) hd H
end FCT.Near
