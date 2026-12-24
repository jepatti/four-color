module

public import FCT.Rings
public import Mathlib.Data.Fin.VecNotation
public import FCT.Reduce
public import FCT.Configs.Faces
public import FCT.Cubic
public import FCT.Pinch
public import FCT.Leaves

@[expose] public section

/-!
# No face of size at most four in a minimal counterexample

A face of size `s ≤ 4` with its `s` nodes is an occurrence of `faceConf s` (digon, triangle, square),
except for the theta map (a digon whose two outer edges are one edge), which is split off.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function FCT.Dred FCT.Configs

universe u

section FC
variable {s j : ℕ}

theorem fc_nC (hj : j < 3 * s) : (faceConf s).nC j = if j % 3 = 2 then j - 2 else j + 1 :=
  get_map_range (fun j => if j % 3 = 2 then j - 2 else j + 1) hj

theorem fc_eC (hj : j < 3 * s) : (faceConf s).eC j = if j % 3 = 0 then 3 * ((j / 3 + 1) % s) + 1
    else if j % 3 = 1 then 3 * ((j / 3 + s - 1) % s) else j :=
  get_map_range (fun j => if j % 3 = 0 then 3 * ((j / 3 + 1) % s) + 1
    else if j % 3 = 1 then 3 * ((j / 3 + s - 1) % s) else j) hj

theorem fc_inner (hj : j < 3 * s) : (faceConf s).inner j = true ↔ j % 3 ≠ 2 := by
  simp only [Conf.inner, fc_eC hj, bne_iff_ne, ne_eq]
  generalize (j / 3 + 1) % s = A
  generalize (j / 3 + s - 1) % s = B
  split_ifs <;> omega

end FC

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D}

/-- The dart `a` steps around the node of `u` (`a < 3`). -/
def nd (G : Map D) (a : ℕ) (u : D) : D := if a = 0 then u else if a = 1 then G.n u else G.n (G.n u)

theorem nd0 (u : D) : G.nd 0 u = u := rfl
theorem nd1 (u : D) : G.nd 1 u = G.n u := rfl
theorem nd2 (u : D) : G.nd 2 u = G.n (G.n u) := rfl

theorem nd_eq (hc : G.Cubic) (hn : G.NoPinch) {a b : ℕ} {u v : D} (ha : a < 3) (hb : b < 3)
    (h : G.nd a u = G.nd b v) (hs : G.f.SameCycle u v) : a = b ∧ u = v := by
  have nn := nn_eq hc
  interval_cases a <;> interval_cases b <;> simp only [nd0, nd1, nd2] at h
  · exact ⟨rfl, h⟩
  · rw [h] at hs; exact absurd hs.symm (hn v)
  · rw [h, nn] at hs; exact absurd hs.symm (nopinch' hn v)
  · rw [← h] at hs; exact absurd hs (hn u)
  · exact ⟨rfl, G.n.injective h⟩
  · rw [G.n.injective h] at hs; exact absurd hs.symm (hn v)
  · rw [← h, nn] at hs; exact absurd hs (nopinch' hn u)
  · rw [← G.n.injective h] at hs; exact absurd hs (hn u)
  · exact ⟨rfl, G.n.injective (G.n.injective h)⟩

section Occ
variable (hp : G.Plain) (hc : G.Cubic) (hn : G.NoPinch) {s : ℕ} {y0 : D}
  (hper : (⇑G.f)^[s] y0 = y0)
  (hinj : ∀ i l, i < s → l < s → (⇑G.f)^[i] y0 = (⇑G.f)^[l] y0 → i = l)

/-- The dart map of the face occurrence. -/
def fφ (G : Map D) (y0 : D) (j : ℕ) : D := G.nd (j % 3) ((⇑G.f)^[j / 3] y0)

theorem fφ_eq (i a : ℕ) (ha : a < 3) : fφ G y0 (3 * i + a) = G.nd a ((⇑G.f)^[i] y0) := by
  simp only [fφ]; congr 2 <;> omega

theorem split3 (j : ℕ) : ∃ i a, a < 3 ∧ j = 3 * i + a :=
  ⟨j / 3, j % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 3).symm⟩

theorem sc_iter (i l : ℕ) : G.f.SameCycle ((⇑G.f)^[i] y0) ((⇑G.f)^[l] y0) :=
  (sameCycle_iter G.f i y0).symm.trans (sameCycle_iter G.f l y0)

include hper in
theorem per_mod (m : ℕ) : (⇑G.f)^[m % s] y0 = (⇑G.f)^[m] y0 :=
  (show IsPeriodicPt G.f s y0 from hper).iterate_mod_apply m

include hc hn hinj in
theorem fφ_inj (j : ℕ) (hj : j < 3 * s) (j' : ℕ) (hj' : j' < 3 * s) (h : fφ G y0 j = fφ G y0 j') :
    j = j' := by
  obtain ⟨i, a, ha, rfl⟩ := split3 j
  obtain ⟨l, b, hb, rfl⟩ := split3 j'
  rw [fφ_eq i a ha, fφ_eq l b hb] at h
  obtain ⟨rfl, h2⟩ := nd_eq hc hn ha hb h (sc_iter i l)
  have := hinj i l (by omega) (by omega) h2
  omega

include hc in
theorem fφ_n (j : ℕ) (hj : j < 3 * s) : G.n (fφ G y0 j) = fφ G y0 ((faceConf s).nC j) := by
  rw [fc_nC hj]
  obtain ⟨i, a, ha, rfl⟩ := split3 j
  interval_cases a
  · rw [ite_eq_right (by omega), fφ_eq i 0 (by omega), show 3 * i + 0 + 1 = 3 * i + 1 by omega,
      fφ_eq i 1 (by omega)]; simp [nd0, nd1]
  · rw [ite_eq_right (by omega), fφ_eq i 1 (by omega), show 3 * i + 1 + 1 = 3 * i + 2 by omega,
      fφ_eq i 2 (by omega)]; simp [nd1, nd2]
  · rw [ite_eq_left (by omega), fφ_eq i 2 (by omega), show 3 * i + 2 - 2 = 3 * i + 0 by omega,
      fφ_eq i 0 (by omega)]; simp [nd0, nd2, hc _]

include hp hper in
theorem fφ_e (j : ℕ) (hj : j < 3 * s) (hin : (faceConf s).inner j = true) :
    G.e (fφ G y0 j) = fφ G y0 ((faceConf s).eC j) := by
  have hs : 0 < s := by omega
  rw [fc_inner hj] at hin
  have fz : ∀ z, G.f z = G.n.symm (G.e z) := fun z => by rw [← f_e', (hp z).1]
  rw [fc_eC hj]
  obtain ⟨i, a, ha, rfl⟩ := split3 j
  interval_cases a
  · rw [ite_eq_left (by omega), show (3 * i + 0) / 3 = i by omega, fφ_eq i 0 (by omega),
      fφ_eq _ 1 (by omega), per_mod hper, iterate_succ_apply']
    simp [nd0, nd1, fz]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), show (3 * i + 1) / 3 = i by omega, fφ_eq i 1 (by omega),
      show 3 * ((i + s - 1) % s) = 3 * ((i + s - 1) % s) + 0 by rfl, fφ_eq _ 0 (by omega),
      per_mod hper]
    have hW : G.f ((⇑G.f)^[i + s - 1] y0) = (⇑G.f)^[i] y0 := by
      rw [← iterate_succ_apply' G.f, show (i + s - 1).succ = i + s by omega, iterate_add_apply,
        hper]
    simp only [nd0, nd1]
    rw [← hW, fz]; simp [(hp _).1]
  · omega

include hp hc hn in
theorem fφ_cut (i l : ℕ) (b : ℕ) (hb : b < 2) :
    G.e (G.nd 2 ((⇑G.f)^[i] y0)) ≠ G.nd b ((⇑G.f)^[l] y0) := by
  have fz : ∀ z, G.f z = G.n.symm (G.e z) := fun z => by rw [← f_e', (hp z).1]
  set Y := (⇑G.f)^[i] y0
  set Z := (⇑G.f)^[l] y0
  have hYZ : G.f.SameCycle Y Z := sc_iter i l
  intro h
  interval_cases b <;> simp only [nd0, nd1, nd2] at h
  · -- `e (n n Y) = Z`, so `f Z = n Y`
    have : G.f Z = G.n Y := by rw [← h, f_e']; simp
    exact hn Y (hYZ.trans (by rw [← this]; exact sc_f Z))
  · -- `e (n n Y) = n Z`, so `f (n n Y) = Z`
    have : G.f (G.n (G.n Y)) = Z := by rw [fz, h]; simp
    have h3 : G.f.SameCycle (G.n (G.n Y)) Z := by rw [← this]; exact sc_f _
    exact nopinch' hn Y (by rw [← nn_eq hc]; exact hYZ.trans h3.symm)

/-- The occurrence of `faceConf s` at a face of size `s` without chords between its cut darts. -/
def faceOcc (_hch : ∀ i l, i < s → l < s →
      G.e (G.n (G.n ((⇑G.f)^[i] y0))) ≠ G.n (G.n ((⇑G.f)^[l] y0))) :
    Occ (faceConf s) G where
  φ := fφ G y0
  inj := fun y hy y' hy' h => fφ_inj hc hn hinj y hy y' hy' h
  hn := fun y hy => fφ_n hc y hy
  he := fun y hy hin => fφ_e hp hper y hy hin

end Occ

/-- A chord between the cut darts at two nodes of a face makes the face turn there. -/
theorem chord_f (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable) {u v : D}
    (hs : G.f.SameCycle u v) (h : G.e (G.n (G.n u)) = G.n (G.n v)) : G.f u = v := by
  have fz : ∀ z, G.f z = G.n.symm (G.e z) := fun z => by rw [← f_e', (hp z).1]
  have fw : G.f (G.e (G.n v)) = v := by rw [f_e']; simp
  have h1 : G.f.SameCycle u (G.e (G.n v)) := by
    have : G.f.SameCycle (G.e (G.n v)) v := by
      have := sc_f (G := G) (G.e (G.n v)); rwa [fw] at this
    exact hs.trans this.symm
  have a1 : G.f (G.e u) = G.n (G.n u) := by rw [f_e', nn_eq hc]
  have a2 : G.f (G.n (G.n u)) = G.n v := by rw [fz, h]; simp
  have h2 : G.f.SameCycle (G.e u) (G.e (G.e (G.n v))) := by
    rw [(hp _).1]
    have b1 := sc_f (G := G) (G.e u); rw [a1] at b1
    have b2 := sc_f (G := G) (G.n (G.n u)); rw [a2] at b2
    exact b1.trans b2
  have := one_edge hp hP hb hmin hc hn hnc h1 h2
  rw [this, fw]

/-- Coloring by at most four representative faces. -/
theorem reps_col {P : D → Prop} (h : G.Invariant P) (hb : G.Bridgeless) (r : Fin 4 → D)
    (hcov : ∀ z, P z → ∃ c, G.f.SameCycle (r c) z) : (G.restrict h).FourColorable := by
  classical
  let κ : D → Fin 4 := fun z => if G.f.SameCycle (r 0) z then 0 else if G.f.SameCycle (r 1) z then 1
    else if G.f.SameCycle (r 2) z then 2 else 3
  have spec : ∀ z, P z → G.f.SameCycle (r (κ z)) z := by
    intro z hz
    obtain ⟨c, hcz⟩ := hcov z hz
    simp only [κ]
    split_ifs with h0 h1 h2
    · exact h0
    · exact h1
    · exact h2
    · have key : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide
      rcases key c with rfl | rfl | rfl | rfl
      · exact absurd hcz h0
      · exact absurd hcz h1
      · exact absurd hcz h2
      · exact hcz
  refine ⟨fun w => κ w.1, fun w => ⟨?_, ?_⟩⟩
  · show κ (G.f w.1) = κ w.1
    simp only [κ, Perm.sameCycle_apply_right]
  · show κ (G.e w.1) ≠ κ w.1
    intro he
    have s1 := spec _ ((h.e w.1).2 w.2)
    have s2 := spec _ w.2
    rw [he] at s1
    exact hb w.1 (s2.symm.trans s1)

/-- The theta case: a digon whose two cut darts form one edge. -/
theorem theta_col (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (_hn : G.NoPinch) {y0 : D} (hper : (⇑G.f)^[2] y0 = y0)
    {i l : ℕ} (hi : i < 2) (hl : l < 2)
    (h : G.e (G.n (G.n ((⇑G.f)^[i] y0))) = G.n (G.n ((⇑G.f)^[l] y0))) : G.FourColorable := by
  classical
  have S := Conf.spec_of_valid _ face2_valid
  have hil : i ≠ l := fun e => by subst e; exact (hp _).2 h
  have hcut : ∀ i' < 2, G.e (fφ G y0 (3 * i' + 2)) = fφ G y0 (3 * i + 2) ∨
      G.e (fφ G y0 (3 * i' + 2)) = fφ G y0 (3 * l + 2) := by
    intro i' hi'
    rw [fφ_eq _ 2 (by omega), fφ_eq _ 2 (by omega), fφ_eq _ 2 (by omega), nd2, nd2, nd2]
    rcases (show i' = i ∨ i' = l by omega) with rfl | rfl
    · exact Or.inr h
    · left; rw [← h, (hp _).1]
  set P : D → Prop := fun z => ∃ j < 6, fφ G y0 j = z with hPdef
  have ce : ∀ z, P z → P (G.e z) := by
    rintro z ⟨j, hj, rfl⟩
    by_cases hin : (faceConf 2).inner j = true
    · exact ⟨_, S.eC_lt j hj, (fφ_e hp hper j hj hin).symm⟩
    · have h2 : j % 3 = 2 := by
        by_contra h'; exact hin ((fc_inner (s := 2) hj).2 h')
      obtain ⟨i', a, ha, rfl⟩ := split3 j
      have : a = 2 := by omega
      subst this
      rcases hcut i' (by omega) with e | e
      · exact ⟨_, by omega, e.symm⟩
      · exact ⟨_, by omega, e.symm⟩
  have cn : ∀ z, P z → P (G.n z) := by
    rintro z ⟨j, hj, rfl⟩
    exact ⟨_, S.nC_lt j hj, (fφ_n hc j hj).symm⟩
  have fz : ∀ z, G.f z = G.n (G.n (G.e z)) := fun z => by rw [nn_eq hc, ← f_e', (hp z).1]
  have hI : G.Invariant P := by
    refine ⟨fun z => ⟨fun hz => ?_, ce z⟩, fun z => ⟨fun hz => ?_, cn z⟩,
      fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · have := ce _ hz; rwa [(hp z).1] at this
    · have := cn _ (cn _ hz); rwa [hc z] at this
    · have e1 : G.e z = G.n (G.f z) := by rw [fz, hc]
      have := ce _ (e1 ▸ cn _ hz); rwa [(hp z).1] at this
    · rw [fz]; exact cn _ (cn _ (ce _ hz))
  apply color_of_split hI
  · have hY : ∀ i, G.f (G.e ((⇑G.f)^[i] y0)) = G.n (G.n ((⇑G.f)^[i] y0)) := fun i => by
      rw [f_e', nn_eq hc]
    have e0 := fφ_e hp hper (s := 2) 0 (by omega) (by decide)
    have e3 := fφ_e hp hper (s := 2) 3 (by omega) (by decide)
    refine reps_col hI hb ![y0, G.e y0, G.e (G.f y0), y0] ?_
    rintro z ⟨j, hj, rfl⟩
    interval_cases j
    · exact ⟨0, Perm.SameCycle.refl _ _⟩
    · refine ⟨2, ?_⟩
      have : G.e (fφ G y0 3) = fφ G y0 1 := by rw [e3]; rfl
      rw [← this]; exact Perm.SameCycle.refl _ _
    · refine ⟨1, ?_⟩
      have := sc_f (G := G) (G.e y0); rw [show G.f (G.e y0) = G.n (G.n y0) from hY 0] at this
      exact this
    · exact ⟨0, sameCycle_iter G.f 1 y0⟩
    · refine ⟨1, ?_⟩
      have : G.e (fφ G y0 0) = fφ G y0 4 := by rw [e0]; rfl
      rw [← this]; exact Perm.SameCycle.refl _ _
    · refine ⟨2, ?_⟩
      have := sc_f (G := G) (G.e (G.f y0)); rw [show G.f (G.e (G.f y0)) = G.n (G.n (G.f y0)) from hY 1] at this
      exact this
  · have hpl := restrict_planar hI hP
    have hor := (G.orbits_split hI).2.2
    have h2f := two_faces (restrict_bridgeless hI hb) ⟨y0, ⟨0, by omega, rfl⟩⟩
    exact hmin _ _ hpl.2 (plain_restrict hp hI.compl) (restrict_bridgeless hI.compl hb) (by omega)

/-- **No face of size at most four** in a face-minimal counterexample. -/
theorem face_ge5 (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable) (y0 : D) :
    5 ≤ minimalPeriod G.f y0 := by
  have h0 := periodic_pos G.f y0
  have hper : (⇑G.f)^[minimalPeriod G.f y0] y0 = y0 := iterate_minimalPeriod
  have hinj : ∀ i l, i < minimalPeriod G.f y0 → l < minimalPeriod G.f y0 →
      (⇑G.f)^[i] y0 = (⇑G.f)^[l] y0 → i = l :=
    fun i l hi hl h => (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hl).1 h
  by_contra hlt
  push Not at hlt
  generalize minimalPeriod G.f y0 = s at h0 hper hinj hlt
  have turn : ∀ i l, i < s → l < s →
      G.e (G.n (G.n ((⇑G.f)^[i] y0))) = G.n (G.n ((⇑G.f)^[l] y0)) →
      (⇑G.f)^[(i + 2) % s] y0 = (⇑G.f)^[i] y0 := by
    intro i l hi hl h
    have h1 := chord_f hp hP hb hmin hc hn hnc (sc_iter i l) h
    have h' : G.e (G.n (G.n ((⇑G.f)^[l] y0))) = G.n (G.n ((⇑G.f)^[i] y0)) := by
      rw [← h, (hp _).1]
    have h2 := chord_f hp hP hb hmin hc hn hnc (sc_iter l i) h'
    rw [per_mod hper, show i + 2 = (i + 1) + 1 by rfl, iterate_succ_apply', iterate_succ_apply',
      h1, h2]
  interval_cases s
  · have hf : G.f y0 = y0 := hper
    have hey : G.e y0 = G.n y0 := by
      have := f_e' (G := G) (G.e y0); rw [(hp _).1, hf] at this
      exact (Equiv.symm_apply_eq _).1 this.symm
    have a1 : G.f (G.e (G.n (G.n y0))) = G.e y0 := by rw [f_e', hey]; simp
    have a2 : G.f (G.e y0) = G.n (G.n y0) := by rw [f_e', nn_eq hc]
    have b1 := sc_f (G := G) (G.e (G.n (G.n y0))); rw [a1] at b1
    have b2 := sc_f (G := G) (G.e y0); rw [a2] at b2
    exact hb _ (b1.trans b2).symm
  · by_cases hch : ∃ i l, i < 2 ∧ l < 2 ∧
        G.e (G.n (G.n ((⇑G.f)^[i] y0))) = G.n (G.n ((⇑G.f)^[l] y0))
    · obtain ⟨i, l, hi, hl, h⟩ := hch
      exact hnc (theta_col hp hP hb hmin hc hn hper hi hl h)
    · have hch' : ∀ i l, i < 2 → l < 2 →
          G.e (G.n (G.n ((⇑G.f)^[i] y0))) ≠ G.n (G.n ((⇑G.f)^[l] y0)) :=
        fun i l hi hl h => hch ⟨i, l, hi, hl, h⟩
      exact hnc (reduce G (faceConf 2) face2_valid
        (dredX_of_dred _ (Conf.spec_of_valid _ face2_valid).k_le FCT.Leaves.face2)
        hP hp hb hmin (faceOcc hp hc hn hper hinj hch'))
  · have hch' : ∀ i l, i < 3 → l < 3 →
        G.e (G.n (G.n ((⇑G.f)^[i] y0))) ≠ G.n (G.n ((⇑G.f)^[l] y0)) := by
      intro i l hi hl h
      have := hinj _ _ (Nat.mod_lt _ (by omega)) hi (turn i l hi hl h)
      omega
    exact hnc (reduce G (faceConf 3) face3_valid
      (dredX_of_dred _ (Conf.spec_of_valid _ face3_valid).k_le FCT.Leaves.face3)
      hP hp hb hmin (faceOcc hp hc hn hper hinj hch'))
  · have hch' : ∀ i l, i < 4 → l < 4 →
        G.e (G.n (G.n ((⇑G.f)^[i] y0))) ≠ G.n (G.n ((⇑G.f)^[l] y0)) := by
      intro i l hi hl h
      have := hinj _ _ (Nat.mod_lt _ (by omega)) hi (turn i l hi hl h)
      omega
    exact hnc (reduce G (faceConf 4) face4_valid
      (dredX_of_dred _ (Conf.spec_of_valid _ face4_valid).k_le FCT.Leaves.face4)
      hP hp hb hmin (faceOcc hp hc hn hper hinj hch'))

end FCT.Map
