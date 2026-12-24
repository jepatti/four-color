module

public import FCT.Near.Place
public import FCT.SmallFaces

@[expose] public section

/-!
# Mirror images of placements

In the mirror of a map the spokes of a hub run the other way round: spoke `i` of the mirror is spoke `n - 1 - i`. `mir n P` rewrites letters read in the mirror as
letters of the map; a fan needs the degree of its spoke, which must be among the letters.
-/
namespace FCT.Near
open FCT.Dred FCT.Map FCT.Cap FCT.LD Function

/-- the degree a list asks for at a letter -/
def look (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | c :: l => bif Nat.beq c.1 p then c.2 else look p l

/-- the letter of the map at the place of letter `p` of the mirror; `0` if there is none -/
def mirP (n : ℕ) (P : List (ℕ × ℕ)) (p : ℕ) : ℕ :=
  bif Nat.beq p 0 then 0 else
  bif Nat.ble p n then 1 + (n - 1 - (p - 1)) else
  bif Nat.ble p (2 * n) then n + 1 + (n - 1 - (p - n) % n) else
    let i := (p - 1 - 2 * n) / 3
    let k := (p - 1 - 2 * n) % 3 + 3
    let j := n - 1 - i
    let d := look (1 + i) P
    bif Nat.beq d (k + 2) then n + 1 + (j + n - 1) % n else
    bif Nat.blt (k + 2) d && Nat.ble d (k + 5) then 2 * n + 1 + 3 * j + (d - k - 3) else 0

def mir (n : ℕ) (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := P.map (fun c => (mirP n P c.1, c.2))

variable {D : Type} [Finite D] {G : Map D}

theorem per_inv (f : Equiv.Perm D) (x : D) : minimalPeriod (⇑f⁻¹) x = minimalPeriod (⇑f) x := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro n
  rw [IsPeriodicPt, IsPeriodicPt, IsFixedPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow, inv_pow,
    Equiv.Perm.inv_eq_iff_eq]
  exact eq_comm

/-- going back `k` steps is going on `d - k` steps -/
theorem inv_iter (f : Equiv.Perm D) {x : D} {d k : ℕ} (h : minimalPeriod f x = d) (hk : k ≤ d) :
    (⇑f⁻¹)^[k] x = (⇑f)^[d - k] x := by
  have h1 : (⇑f)^[d] x = x := by rw [← h]; exact isPeriodicPt_minimalPeriod _ _
  rw [Equiv.Perm.iterate_eq_pow, inv_pow, Equiv.Perm.inv_eq_iff_eq, ← Equiv.Perm.iterate_eq_pow, ← iterate_add_apply,
    show k + (d - k) = d by omega, h1]

/-- the hat next to a spoke, read backwards -/
theorem hat_back (hp : G.Plain) (hc : G.Cubic) {n i : ℕ} {z : D} (hz : minimalPeriod G.f z = n ∨ i + 1 < n) (hi : i < n) {d : ℕ}
    {o : ℕ} (hd : minimalPeriod G.f (G.e ((⇑G.f)^[i] z)) = d) (ho : o + 2 = d) :
    minimalPeriod G.f (G.e ((⇑G.f)^[o] (G.e ((⇑G.f)^[i] z)))) = minimalPeriod G.f (door G z (stdA n) (n + 1 + i)) := by
  rw [hat_alias hp hc _ (by rw [hd, ho]), door_hat z hi]
  have h3 : (⇑G.f)^[(i + 1) % n] z = G.f ((⇑G.f)^[i] z) := by
    rw [← iterate_succ_apply' (⇑G.f)]
    rcases hz with hz | hz
    · rw [← hz, iterate_mod_minimalPeriod_eq]
    · rw [Nat.mod_eq_of_lt hz]
  rw [h3]

theorem look_mem {p d : ℕ} : ∀ {P : List (ℕ × ℕ)}, look p P = d → 0 < d → (p, d) ∈ P
  | [], h, h0 => by simp only [look] at h; omega
  | c :: l, h, h0 => by
    simp only [look] at h
    cases hc : Nat.beq c.1 p with
    | true => rw [hc, Bool.cond_true] at h; rw [Nat.beq_eq] at hc; rw [← hc, ← h]; simp
    | false => rw [hc, Bool.cond_false] at h; exact List.mem_cons_of_mem _ (look_mem h h0)

/-- going back from the last step -/
theorem back_iter (f : Equiv.Perm D) (x : D) {a b : ℕ} (h : b ≤ a) : (⇑f⁻¹)^[b] ((⇑f)^[a] x) = (⇑f)^[a - b] x := by
  rw [Equiv.Perm.iterate_eq_pow, inv_pow, Equiv.Perm.inv_eq_iff_eq, ← Equiv.Perm.iterate_eq_pow, ← iterate_add_apply,
    show b + (a - b) = a by omega]

/-- `mir n P` around `z` gives `P` in the mirror, around the last spoke. If the degree of the hub is not `n`, the hat
between the last and the first spoke must not occur -/
theorem mir_holds (hp : G.Plain) (hc : G.Cubic) {n : ℕ} {z : D} {P : List (ℕ × ℕ)}
    (hz : minimalPeriod G.f z = n ∨ ∀ c ∈ P, c.1 ≠ 2 * n) (h2 : ∀ x, 2 ≤ minimalPeriod G.f x)
    (hP : okP n P = true) (h0 : (mir n P).all (fun c => !Nat.beq c.1 0) = true) (H : Holds G n z (mir n P)) :
    Holds G.mirror n ((⇑G.f)^[n - 1] z) P := by
  have hperm : ∀ x, minimalPeriod G.mirror.f x = minimalPeriod G.f x := fun x => per_inv G.f x
  simp only [okP, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hP
  obtain ⟨hP, hn⟩ := hP
  have H' : ∀ c ∈ P, minimalPeriod G.f (door G z (stdA n) (mirP n P c.1)) = c.2 := fun c hcP =>
    H (mirP n P c.1, c.2) (List.mem_map.mpr ⟨c, hcP, rfl⟩)
  have H0 : ∀ c ∈ P, mirP n P c.1 ≠ 0 := fun c hcP => by
    simp only [List.all_eq_true] at h0
    have := h0 (mirP n P c.1, c.2) (List.mem_map.mpr ⟨c, hcP, rfl⟩)
    intro e; simp only [e] at this; cases this
  set z' := (⇑G.f)^[n - 1] z with hz'
  have sp : ∀ i < n, G.mirror.e ((⇑G.mirror.f)^[i] z') = G.e ((⇑G.f)^[n - 1 - i] z) := fun i hi => by
    show G.e ((⇑G.f⁻¹)^[i] _) = _
    rw [hz', back_iter G.f z (by omega)]
  rintro ⟨p, d⟩ hcP
  have h1 := H' _ hcP
  have h3 := H0 _ hcP
  have hlt := (hP _ hcP).1
  have hw : minimalPeriod G.f z = n ∨ p ≠ 2 * n := hz.imp id (fun h => h _ hcP)
  simp only at h1 h3 hlt ⊢
  rw [hperm]
  unfold mirP at h1 h3
  have hp0 : p ≠ 0 := by rintro rfl; exact h3 rfl
  rw [show Nat.beq p 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hp0, Bool.cond_false] at h1 h3
  by_cases hpn : p ≤ n
  · rw [Nat.ble_eq.mpr hpn, Bool.cond_true, door_spoke z (by omega)] at h1
    have := door_spoke (G := G.mirror) z' (show p - 1 < n by omega)
    rw [show 1 + (p - 1) = p by omega, sp _ (by omega)] at this
    rw [this]; exact h1
  rw [show Nat.ble p n = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact hpn, Bool.cond_false] at h1 h3
  by_cases hpn2 : p ≤ 2 * n
  · rw [Nat.ble_eq.mpr hpn2, Bool.cond_true] at h1
    have hm : (p - n) % n < n := Nat.mod_lt _ hn
    have hd := door_hat (G := G.mirror) z' (show p - n - 1 < n by omega)
    rw [show n + 1 + (p - n - 1) = p by omega, show p - n - 1 + 1 = p - n by omega, sp _ hm] at hd
    rw [hd]
    set u := G.e ((⇑G.f)^[n - 1 - (p - n) % n] z) with hu
    show minimalPeriod G.f (G.e ((⇑G.f⁻¹)^[2] u)) = d
    have := h2 u
    rw [inv_iter G.f rfl (h2 u), hat_back (i := n - 1 - (p - n) % n) (d := minimalPeriod G.f u) hp hc
      (hw.imp id (fun h => by rw [Nat.mod_eq_of_lt (by omega)]; omega)) (by omega) rfl (by omega), h1]
  rw [show Nat.ble p (2 * n) = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact hpn2, Bool.cond_false] at h1 h3
  simp only at h1 h3
  obtain ⟨i, t, hi, ht, rfl⟩ : ∃ i t, i < n ∧ t < 3 ∧ p = 2 * n + 1 + 3 * i + t :=
    ⟨(p - 1 - 2 * n) / 3, (p - 1 - 2 * n) % 3, by omega, by omega, by omega⟩
  rw [show (2 * n + 1 + 3 * i + t - 1 - 2 * n) / 3 = i by omega,
    show (2 * n + 1 + 3 * i + t - 1 - 2 * n) % 3 = t by omega] at h1 h3
  have hj : n - 1 - i < n := by omega
  rw [door_fan z' hi ht, sp i hi]
  set u := G.e ((⇑G.f)^[n - 1 - i] z) with hu
  have hper : ∀ e, look (1 + i) P = e → 0 < e → minimalPeriod G.f u = e := by
    intro e he h0'
    have := H' _ (look_mem he h0')
    simp only [mirP] at this
    rw [show Nat.beq (1 + i) 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, Bool.cond_false,
      Nat.ble_eq.mpr (by omega), Bool.cond_true, show 1 + i - 1 = i by omega, door_spoke z hj] at this
    exact this
  show minimalPeriod G.f (G.e ((⇑G.f⁻¹)^[3 + t] u)) = d
  cases hb : Nat.beq (look (1 + i) P) (t + 3 + 2) with
  | true =>
    rw [hb, Bool.cond_true] at h1
    rw [Nat.beq_eq] at hb
    have hu' := hper _ hb (by omega)
    rw [inv_iter G.f hu' (by omega), show t + 3 + 2 - (3 + t) = 2 by omega, ← h1, door_hat z (Nat.mod_lt _ hn)]
    have : ((n - 1 - i + n - 1) % n + 1) % n = n - 1 - i := by
      rw [Nat.mod_add_mod, show n - 1 - i + n - 1 + 1 = n - 1 - i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [this]
  | false =>
    rw [hb, Bool.cond_false] at h1 h3
    cases hb2 : (Nat.blt (t + 3 + 2) (look (1 + i) P) && Nat.ble (look (1 + i) P) (t + 3 + 5)) with
    | false => rw [hb2] at h3; exact absurd rfl h3
    | true =>
      rw [hb2, Bool.cond_true] at h1
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hb2
      have hu' := hper _ rfl (by omega)
      rw [inv_iter G.f hu' (by omega), ← h1, door_fan z hj (by omega),
        show 3 + (look (1 + i) P - (t + 3) - 3) = look (1 + i) P - (3 + t) by omega]

/-- **The mirror image of the letters of a reducible configuration never occurs either.** -/
theorem noFit_mir {C : Conf} (hv : C.valid = true) (hg : good C = true) (red : Reducible C) {n h : ℕ} {P : List (ℕ × ℕ)}
    (hd : (fnP C).dev n h = some P) (hP : okP n P = true) (hQ : okP n (mir n P) = true)
    (h0 : (mir n P).all (fun c => !Nat.beq c.1 0) = true) : NoFitR n (pat (mir n P)) := by
  have S := Conf.spec_of_valid C hv
  simp only [good, Bool.and_eq_true] at hg
  rw [fnP_eq S hg.1] at hg hd
  refine noFit_core hQ fun D _ _ G hG z hz H => ?_
  have hM := good_mirror hG
  have := Fintype.ofFinite D
  obtain ⟨o⟩ := dev_occ S (thin_ok S hg.2) hM ((per_inv G.f _).trans ((FCT.Map.per_iter _ _ _).trans hz)) hd
    (mir_holds hG.hp hG.hc (Or.inl hz) (fun x => le_trans (by norm_num)
      (face_ge5 hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc x)) hP h0 H)
  exact red D _ hM o
end FCT.Near
