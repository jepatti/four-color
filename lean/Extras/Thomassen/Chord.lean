import Thomassen.Piece

/-!
# Case 1b: a chord from `W = face (n ρ)` to an outer face `Z = face u`, `Z ∉ {A, Y}`

Split the root node between the corners `n ρ` (in `W`) and `u` (in `Z`) by a new edge `p q`
(`splitNode`).  In the split map `G`, `W` and `Z` share two edges (`w` and the new one), so the
2-ring machinery applies: both pieces contract the new edge and keep `w` (`Pc.classN_piece`).
The near piece is rooted at `ρ`, the far one at `w` (faces `W | Z`); `Dec.chord` glues them.
-/

set_option linter.unusedSectionVars false

namespace FCT.Thom

open Equiv Function FCT FCT.Map Zoo.Thomassen Relation

variable {E : Type} [Fintype E] [DecidableEq E] {H : Map E} {ρ : E} {u : E}

section Split
variable (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ) {w : E} (hw : Wd H ρ w)
  (hu : H.n.SameCycle ρ u) (hwu : H.f.SameCycle (H.e w) u) (hZA : ¬ H.f.SameCycle ρ u)
  (hZY : ¬ H.f.SameCycle (H.n (H.n ρ)) u)
include hN h3 hw hu hwu hZA hZY

theorem ch_hfab : ¬ H.f.SameCycle (H.n ρ) u := fun h =>
  e_not_W hN hw (hwu.trans h.symm).symm

theorem ch_hab : H.n ρ ≠ u := fun h => ch_hfab hN h3 hw hu hwu hZA hZY (by rw [h])

theorem ch_hn : H.n.SameCycle (H.n ρ) u := (sc_n_self ρ).symm.trans hu

/-- The split map. -/
abbrev Gs (H : Map E) (ρ u : E) : Map (E ⊕ Bool) := splitNode H (H.n ρ) u

theorem gs_plain : (Gs H ρ u).Plain := split_plain hN.plain
theorem gs_bridgeless : (Gs H ρ u).Bridgeless :=
  split_bridgeless (ch_hab hN h3 hw hu hwu hZA hZY) hN.bridgeless (ch_hfab hN h3 hw hu hwu hZA hZY)
theorem gs_planar : (Gs H ρ u).Planar :=
  split_planar (ch_hab hN h3 hw hu hwu hZA hZY) (ch_hn hN h3 hw hu hwu hZA hZY)
    (ch_hfab hN h3 hw hu hwu hZA hZY) hN.planar

end Split

theorem gs_e_inl (x : E) : (Gs H ρ u).e (.inl x) = .inl (H.e x) := rfl
theorem gs_e_p : (Gs H ρ u).e pD = qD := rfl
theorem gs_e_q : (Gs H ρ u).e qD = pD := rfl

/-- Darts of `G` to darts of `H`: the new darts sit in the faces of `u` and `n ρ`. -/
def rep (ρ u : E) : E ⊕ Bool → E
  | .inl x => x
  | .inr false => u
  | .inr true => H.n ρ

section Labels
variable (hab : H.n ρ ≠ u)
include hab

theorem sc_rep (z : E ⊕ Bool) : (Gs H ρ u).f.SameCycle z (.inl (rep (H := H) ρ u z)) := by
  rcases z with x | (_ | _)
  · exact Perm.SameCycle.refl _ _
  · exact ⟨1, by simp [rep, split_f_p hab]⟩
  · exact ⟨1, by simp [rep, split_f_q hab]⟩

theorem fG_iff (z z' : E ⊕ Bool) :
    (Gs H ρ u).f.SameCycle z z' ↔ H.f.SameCycle (rep (H := H) ρ u z) (rep (H := H) ρ u z') := by
  rw [← (split_detour (M := H) hab).sameCycle_iff]
  exact ⟨fun h => ((sc_rep hab z).symm.trans h).trans (sc_rep hab z'),
    fun h => ((sc_rep hab z).trans h).trans (sc_rep hab z').symm⟩

theorem gs_conn_inl {x y : E} (h : H.Conn x y) : (Gs H ρ u).Conn (.inl x) (.inl y) := by
  have hS : Equivalence (Gs H ρ u).Conn := EqvGen.is_equivalence _
  have L : ∀ s t : E ⊕ Bool, (Gs H ρ u).Link s t → (Gs H ρ u).Conn s t := fun s t h => EqvGen.rel _ _ h
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl | rfl
    · exact L _ _ (Or.inl rfl)
    · by_cases ha : x = H.n ρ
      · subst ha
        have h1 := L (.inl (H.n ρ)) pD (Or.inr (Or.inl (by rw [split_n_inl hab, ite_eq_left rfl])))
        have h2 := L pD qD (Or.inl rfl)
        have h3 := L qD (.inl (H.n (H.n ρ))) (Or.inr (Or.inl (split_n_q hab).symm))
        exact hS.trans h1 (hS.trans h2 h3)
      by_cases hb : x = u
      · subst hb
        have h1 := L (.inl x) qD (Or.inr (Or.inl (by rw [split_n_inl hab, ite_eq_right (Ne.symm hab),
          ite_eq_left rfl])))
        have h2 := L qD pD (Or.inl rfl)
        have h3 := L pD (.inl (H.n x)) (Or.inr (Or.inl (split_n_p hab).symm))
        exact hS.trans h1 (hS.trans h2 h3)
      · exact L _ _ (Or.inr (Or.inl (by rw [split_n_inl hab, ite_eq_right ha, ite_eq_right hb])))
    · by_cases ha : H.f x = H.n ρ
      · have h1 := L (.inl x) qD (Or.inr (Or.inr (by rw [split_f_inl hab, ite_eq_left ha])))
        have h2 := L qD (.inl (H.n ρ)) (Or.inr (Or.inr (split_f_q hab).symm))
        rw [ha]; exact hS.trans h1 h2
      by_cases hb : H.f x = u
      · have h1 := L (.inl x) pD (Or.inr (Or.inr (by rw [split_f_inl hab, ite_eq_right ha, ite_eq_left hb])))
        have h2 := L pD (.inl u) (Or.inr (Or.inr (split_f_p hab).symm))
        rw [hb]; exact hS.trans h1 h2
      · exact L _ _ (Or.inr (Or.inr (by rw [split_f_inl hab, ite_eq_right ha, ite_eq_right hb])))
  | refl => exact hS.refl _
  | symm _ _ _ ih => exact hS.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact hS.trans ih1 ih2

theorem gs_conn (hconn : ∀ z, H.Conn ρ z) (z : E ⊕ Bool) : (Gs H ρ u).Conn (.inl ρ) z := by
  have hS : Equivalence (Gs H ρ u).Conn := EqvGen.is_equivalence _
  rcases z with x | (_ | _)
  · exact gs_conn_inl hab (hconn x)
  · exact hS.trans (gs_conn_inl hab (hconn (H.n ρ)))
      (EqvGen.rel _ _ (Or.inr (Or.inl (by rw [split_n_inl hab, ite_eq_left rfl]))))
  · exact hS.trans (gs_conn_inl hab (hconn u))
      (EqvGen.rel _ _ (Or.inr (Or.inl (by rw [split_n_inl hab, ite_eq_right (Ne.symm hab), ite_eq_left rfl]))))

end Labels

theorem adjc_congr' {x x' y y' : E} (hx : H.f.SameCycle x x') (hy : H.f.SameCycle y y')
    (h : Adjc H x' y') : Adjc H x y := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, hx.trans h1, hy.trans h2⟩

section Labels2
variable {V0 : Type} [DecidableEq V0] {Adj0 : V0 → V0 → Prop} (hab : H.n ρ ≠ u)
include hab

theorem faceLab_G {φ : E → V0} (hF : FaceLab H φ) :
    FaceLab (Gs H ρ u) (fun z => φ (rep (H := H) ρ u z)) := by
  refine ⟨fun z => ?_, fun x y h => (fG_iff hab x y).2 (hF.inj _ _ h)⟩
  exact (faceLab_eq hF ((fG_iff hab z ((Gs H ρ u).f z)).1 ⟨1, by simp⟩)).symm

theorem adjOK_G {φ : E → V0} (hp : H.Plain) (hA : AdjOK Adj0 H φ)
    (hWZ : Adjc H (H.n ρ) u) : AdjOK Adj0 (Gs H ρ u) (fun z => φ (rep (H := H) ρ u z)) := by
  have hZW : Adjc H u (H.n ρ) := by
    obtain ⟨t, h1, h2⟩ := hWZ; exact ⟨H.e t, h2, by rw [(hp t).1]; exact h1⟩
  intro x y
  rw [hA]
  constructor
  · rintro ⟨z, h1, h2⟩
    exact ⟨.inl z, (fG_iff hab x (.inl z)).2 h1, (fG_iff hab y (.inl (H.e z))).2 h2⟩
  · rintro ⟨z, h1, h2⟩
    rcases z with z | (_ | _)
    · exact ⟨z, (fG_iff hab _ _).1 h1, (fG_iff hab _ _).1 h2⟩
    · have a1 := (fG_iff hab _ _).1 h1
      have a2 := (fG_iff hab _ _).1 h2
      simp only [rep, gs_e_p] at a1 a2
      exact adjc_congr' a1 a2 hZW
    · have a1 := (fG_iff hab _ _).1 h1
      have a2 := (fG_iff hab _ _).1 h2
      simp only [rep, gs_e_q] at a1 a2
      exact adjc_congr' a1 a2 hWZ

end Labels2

section Nodes
variable (hab : H.n ρ ≠ u) (hu : H.n.SameCycle ρ u) (hρu : ρ ≠ u) (hρa : ρ ≠ H.n ρ)
include hab hu hρu hρa

theorem gn_inl {x : E} (h1 : x ≠ H.n ρ) (h2 : x ≠ u) : (Gs H ρ u).n (.inl x) = .inl (H.n x) := by
  rw [split_n_inl hab, ite_eq_right h1, ite_eq_right h2]
theorem gn_a : (Gs H ρ u).n (.inl (H.n ρ)) = pD := by rw [split_n_inl hab, ite_eq_left rfl]
theorem gn_b : (Gs H ρ u).n (.inl u) = qD := by
  rw [split_n_inl hab, ite_eq_right (Ne.symm hab), ite_eq_left rfl]
theorem gn_p : (Gs H ρ u).n pD = .inl (H.n u) := split_n_p hab
theorem gn_q : (Gs H ρ u).n qD = .inl (H.n (H.n ρ)) := split_n_q hab

/-- The darts of `G` over the old root node. -/
def InfG (H : Map E) (ρ : E) (z : E ⊕ Bool) : Prop :=
  z = pD ∨ z = qD ∨ ∃ x, z = .inl x ∧ H.n.SameCycle ρ x

theorem infG_n {z : E ⊕ Bool} (hz : InfG H ρ z) : InfG H ρ ((Gs H ρ u).n z) := by
  rcases hz with rfl | rfl | ⟨x, rfl, hx⟩
  · rw [gn_p hab hu hρu hρa]; exact Or.inr (Or.inr ⟨_, rfl, hu.trans (sc_n_self u)⟩)
  · rw [gn_q hab hu hρu hρa]; exact Or.inr (Or.inr ⟨_, rfl, (sc_n_self ρ).trans (sc_n_self _)⟩)
  · by_cases h1 : x = H.n ρ
    · subst h1; rw [gn_a hab hu hρu hρa]; exact Or.inl rfl
    by_cases h2 : x = u
    · subst h2; rw [gn_b hab hu hρu hρa]; exact Or.inr (Or.inl rfl)
    rw [gn_inl hab hu hρu hρa h1 h2]; exact Or.inr (Or.inr ⟨_, rfl, hx.trans (sc_n_self x)⟩)

theorem infG_of_sc {z0 z : E ⊕ Bool} (h0 : InfG H ρ z0) (h : (Gs H ρ u).n.SameCycle z0 z) :
    InfG H ρ z := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction m with
  | zero => exact h0
  | succ m ih => rw [pow_succ', Perm.mul_apply]; exact infG_n hab hu hρu hρa ih

theorem sc_rho_p : (Gs H ρ u).n.SameCycle pD (.inl ρ) := by
  have h2 : (Gs H ρ u).n.SameCycle (.inl ρ) pD := ⟨2, by
    simp only [zpow_ofNat, sq, Perm.mul_apply]
    rw [gn_inl hab hu hρu hρa hρa hρu, gn_a hab hu hρu hρa]⟩
  exact h2.symm

theorem inf_split {x : E} (hx : H.n.SameCycle ρ x) :
    (Gs H ρ u).n.SameCycle pD (.inl x) ∨ (Gs H ρ u).n.SameCycle qD (.inl x) := by
  obtain ⟨m, rfl⟩ := hx.exists_nat_pow_eq
  clear hx
  induction m with
  | zero => exact Or.inl (sc_rho_p hab hu hρu hρa)
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply]
    set x := (H.n ^ m) ρ
    by_cases h1 : x = H.n ρ
    · right; rw [h1]; exact ⟨1, by simp [gn_q hab hu hρu hρa]⟩
    by_cases h2 : x = u
    · left; rw [h2]; exact ⟨1, by simp [gn_p hab hu hρu hρa]⟩
    have hs : (Gs H ρ u).n.SameCycle (.inl x) (.inl (H.n x)) :=
      ⟨1, by simp [gn_inl hab hu hρu hρa h1 h2]⟩
    exact ih.imp (·.trans hs) (·.trans hs)

/-- Off the old root node, `G` has the nodes of `H`. -/
theorem off_n {x : E} (hx : ¬ H.n.SameCycle ρ x) : (Gs H ρ u).n (.inl x) = .inl (H.n x) :=
  gn_inl hab hu hρu hρa (fun h => hx (h ▸ sc_n_self ρ)) (fun h => hx (h ▸ hu))

theorem off_sc {x : E} (hx : ¬ H.n.SameCycle ρ x) {z : E ⊕ Bool}
    (h : (Gs H ρ u).n.SameCycle (.inl x) z) : ∃ y, z = .inl y ∧ ¬ H.n.SameCycle ρ y := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction m with
  | zero => exact ⟨x, rfl, hx⟩
  | succ m ih =>
    obtain ⟨y, hy, hy'⟩ := ih
    rw [pow_succ', Perm.mul_apply, hy, off_n hab hu hρu hρa hy']
    exact ⟨_, rfl, fun h => hy' (h.trans (sc_n_self y).symm)⟩

theorem off_cubic (hc : ∀ z, ¬ H.n.SameCycle ρ z → H.n (H.n (H.n z)) = z) {x : E}
    (hx : ¬ H.n.SameCycle ρ x) :
    (Gs H ρ u).n ((Gs H ρ u).n ((Gs H ρ u).n (.inl x))) = .inl x := by
  have h1 : ¬ H.n.SameCycle ρ (H.n x) := fun h => hx (h.trans (sc_n_self x).symm)
  have h2 : ¬ H.n.SameCycle ρ (H.n (H.n x)) := fun h => h1 (h.trans (sc_n_self _).symm)
  rw [off_n hab hu hρu hρa hx, off_n hab hu hρu hρa h1, off_n hab hu hρu hρa h2, hc x hx]

theorem sc_inl_inf {x y : E} (h : (Gs H ρ u).n.SameCycle (.inl x) (.inl y))
    (hx : H.n.SameCycle ρ x) : H.n.SameCycle ρ y := by
  rcases infG_of_sc hab hu hρu hρa (Or.inr (Or.inr ⟨x, rfl, hx⟩)) h with h | h | ⟨y', h, hy⟩
  · cases h
  · cases h
  · cases h; exact hy

end Nodes

/-- The ring `(e w, e w')` has the other side. -/
theorem side_e_ring {D : Type} [Fintype D] [DecidableEq D] {G : Map D} (hp : G.Plain)
    (hb : G.Bridgeless) (hP : G.Planar) {w w' : D} (hW : G.f.SameCycle w w') (hww : w ≠ w')
    (hX2 : G.f.SameCycle (G.e w) (G.e w')) (hconn : ∀ z, G.Conn w z) (z : D) :
    Kr G (G.e w) (G.e w') z ↔ ¬ Kr G w w' z := by
  classical
  have hww' : G.e w ≠ G.e w' := fun h => hww (G.e.injective h)
  have hX2' : G.f.SameCycle (G.e (G.e w)) (G.e (G.e w')) := by
    rw [(hp w).1, (hp w').1]; exact hW
  have hXx := r2_hX hp hb hW hww hX2
  have hFx := r2_hF hp hb hW hww hX2
  have hRx := r2_hR hp hb hW hww hX2
  have hXy := r2_hX hp hb hX2 hww' hX2'
  have hin : ∀ v, G.InX (rx (G.e w) (G.e (G.e w'))) 2 v ↔ G.InX (rx w (G.e w')) 2 v := by
    intro v; rw [inX_r2 hp, inX_r2 hp, (hp w).1, (hp w').1]; tauto
  have ce : ∀ v, (cutF G (rx (G.e w) (G.e (G.e w'))) 2).e v = (cutF G (rx w (G.e w')) 2).e v := by
    intro v; rw [cutF_e hp hXy 2 le_rfl, cutF_e hp hXx 2 le_rfl]; simp only [hin]
  have cf : ∀ v, (cutF G (rx (G.e w) (G.e (G.e w'))) 2).f v = (cutF G (rx w (G.e w')) 2).f v := by
    intro v; rw [cutF_f hp hXy 2 le_rfl, cutF_f hp hXx 2 le_rfl]; simp only [hin]
  have hS : Equivalence (cutF G (rx w (G.e w')) 2).Conn := EqvGen.is_equivalence _
  have c1 : ∀ a b, (cutF G (rx (G.e w) (G.e (G.e w'))) 2).Conn a b ↔
      (cutF G (rx w (G.e w')) 2).Conn a b :=
    fun a b => ⟨conn_mono ce (by simp [cutF_n]) cf,
      conn_mono (fun v => (ce v).symm) (by simp [cutF_n]) (fun v => (cf v).symm)⟩
  unfold Kr ringSide
  rw [c1]
  simp only [rx0]
  constructor
  · intro h h'
    exact ring_separates hp le_rfl hXx hFx hRx hP (by simpa using hS.trans (hS.symm h') h)
  · intro h
    rcases two_sides hp hXx hFx hRx (by simpa using hconn) z with h1 | h1
    · exact absurd (by simpa using h1) h
    · simpa using h1

section ChordMain
variable (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ) {w : E} (hw : Wd H ρ w)
  (hu : H.n.SameCycle ρ u) (hwu : H.f.SameCycle (H.e w) u) (hZA : ¬ H.f.SameCycle ρ u)
  (hZY : ¬ H.f.SameCycle (H.n (H.n ρ)) u) (hconn : ∀ z, H.Conn ρ z)
include hN h3 hw hu hwu hZA hZY

theorem q_hρu : ρ ≠ u := fun h => hZA (by rw [← h])
theorem q_hρa : ρ ≠ H.n ρ := fun h => not_face_n hN.bridgeless ρ (by rw [← h])

theorem q_hWn : (Gs H ρ u).f.SameCycle pD (.inl (H.e w)) :=
  (fG_iff (ch_hab hN h3 hw hu hwu hZA hZY) _ _).2 hwu.symm
theorem q_hX2n : (Gs H ρ u).f.SameCycle ((Gs H ρ u).e pD) ((Gs H ρ u).e (.inl (H.e w))) := by
  refine (fG_iff (ch_hab hN h3 hw hu hwu hZA hZY) _ _).2 ?_
  simp only [gs_e_p, gs_e_inl, rep, (hN.plain w).1]; exact hw
theorem q_hww : (pD : E ⊕ Bool) ≠ .inl (H.e w) := by simp

include hconn in
theorem q_gconn : ∀ z, (Gs H ρ u).Conn pD z := fun z =>
  EqvGen.trans _ _ _ (EqvGen.symm _ _ (gs_conn (ch_hab hN h3 hw hu hwu hZA hZY) hconn pD))
    (gs_conn (ch_hab hN h3 hw hu hwu hZA hZY) hconn z)

end ChordMain

section Gen
variable (hab : H.n ρ ≠ u) (hu : H.n.SameCycle ρ u) (hρu : ρ ≠ u) (hρa : ρ ≠ H.n ρ)
include hab hu hρu hρa

theorem infG_cases {z : E ⊕ Bool} (hz : InfG H ρ z) :
    (Gs H ρ u).n.SameCycle pD z ∨ (Gs H ρ u).n.SameCycle qD z := by
  rcases hz with rfl | rfl | ⟨x, rfl, hx⟩
  · exact Or.inl (Perm.SameCycle.refl _ _)
  · exact Or.inr (Perm.SameCycle.refl _ _)
  · exact inf_split hab hu hρu hρa hx

theorem rep_inf {z : E ⊕ Bool} (hz : InfG H ρ z) : H.n.SameCycle ρ (rep (H := H) ρ u z) := by
  rcases hz with rfl | rfl | ⟨x, rfl, hx⟩
  · exact hu
  · exact sc_n_self ρ
  · exact hx

theorem un_gen (hun : ∀ z z', H.n.SameCycle ρ z → H.n.SameCycle ρ z' → H.f.SameCycle z z' → z = z')
    (K : E ⊕ Bool → Prop) (hK : ∀ a b, (Gs H ρ u).n.SameCycle a b → K a → K b)
    (hsep : ¬ (K pD ∧ K qD)) :
    ∀ z z', K z → K z' → InfG H ρ z → InfG H ρ z' → (Gs H ρ u).f.SameCycle z z' → z = z' := by
  intro z z' hKz hKz' hz hz' h
  have hr := hun _ _ (rep_inf hab hu hρu hρa hz) (rep_inf hab hu hρu hρa hz')
    ((fG_iff hab z z').1 h)
  have Hu : K (.inl u) → K pD → False := fun h1 h2 =>
    hsep ⟨h2, hK _ _ ⟨1, by simp [gn_b hab hu hρu hρa]⟩ h1⟩
  have Ha : K (.inl (H.n ρ)) → K qD → False := fun h1 h2 =>
    hsep ⟨hK _ _ ⟨1, by simp [gn_a hab hu hρu hρa]⟩ h1, h2⟩
  rcases hz with rfl | rfl | ⟨x, rfl, hx⟩ <;> rcases hz' with rfl | rfl | ⟨y, rfl, hy⟩ <;>
    simp only [rep] at hr
  · rfl
  · exact absurd hr.symm hab
  · rw [← hr] at hKz'; exact (Hu hKz' hKz).elim
  · exact absurd hr hab
  · rfl
  · rw [← hr] at hKz'; exact (Ha hKz' hKz).elim
  · rw [hr] at hKz; exact (Hu hKz hKz').elim
  · rw [hr] at hKz; exact (Ha hKz hKz').elim
  · rw [hr]

theorem cub_gen (hc : ∀ z, ¬ H.n.SameCycle ρ z → H.n (H.n (H.n z)) = z)
    (K : E ⊕ Bool → Prop) (r0 : E ⊕ Bool)
    (hfix : ∀ z, K z → InfG H ρ z → (Gs H ρ u).n.SameCycle r0 z) :
    ∀ z, K z → ¬ (Gs H ρ u).n.SameCycle r0 z →
      (Gs H ρ u).n ((Gs H ρ u).n ((Gs H ρ u).n z)) = z := by
  intro z hK hn
  rcases z with x | b
  · by_cases hx : H.n.SameCycle ρ x
    · exact (hn (hfix _ hK (Or.inr (Or.inr ⟨x, rfl, hx⟩)))).elim
    · exact off_cubic hab hu hρu hρa hc hx
  · rcases b with _ | _
    · exact (hn (hfix _ hK (Or.inl rfl))).elim
    · exact (hn (hfix _ hK (Or.inr (Or.inl rfl)))).elim

end Gen

theorem inl_of {z : E ⊕ Bool} (h1 : z ≠ pD) (h2 : z ≠ qD) : ∃ x, z = .inl x := by
  rcases z with x | (_ | _)
  · exact ⟨x, rfl⟩
  · exact (h1 rfl).elim
  · exact (h2 rfl).elim

section ChordFin
variable {V0 : Type} [DecidableEq V0] {Adj0 : V0 → V0 → Prop}

theorem chord_main {N : ℕ} (ih : IHyp Adj0 N) {φ : E → V0} (hcard : Fintype.card E ≤ N)
    (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ) {w : E} (hw : Wd H ρ w)
    (hu : H.n.SameCycle ρ u) (hwu : H.f.SameCycle (H.e w) u) (hZA : ¬ H.f.SameCycle ρ u)
    (hZY : ¬ H.f.SameCycle (H.n (H.n ρ)) u) (hconn : ∀ z, H.Conn ρ z)
    (hF : FaceLab H φ) (hA : AdjOK Adj0 H φ) : Goal Adj0 H ρ φ := by
  classical
  have hp := hN.plain
  have hab := ch_hab hN h3 hw hu hwu hZA hZY
  have hρu := q_hρu hN h3 hw hu hwu hZA hZY
  have hρa := q_hρa hN h3 hw hu hwu hZA hZY
  have gp := gs_plain hN h3 hw hu hwu hZA hZY
  have gb := gs_bridgeless hN h3 hw hu hwu hZA hZY
  have gP := gs_planar hN h3 hw hu hwu hZA hZY
  have hWn := q_hWn hN h3 hw hu hwu hZA hZY
  have hX2n := q_hX2n hN h3 hw hu hwu hZA hZY
  have hwwn := q_hww hN h3 hw hu hwu hZA hZY
  have gc := q_gconn hN h3 hw hu hwu hZA hZY hconn
  have hWf : (Gs H ρ u).f.SameCycle qD (.inl w) := by rw [fG_iff hab]; exact hw
  have hwwf : (qD : E ⊕ Bool) ≠ .inl w := by simp
  have hX2f : (Gs H ρ u).f.SameCycle ((Gs H ρ u).e qD) ((Gs H ρ u).e (.inl w)) := by
    rw [gs_e_q, gs_e_inl]; exact hWn
  have gcq : ∀ z, (Gs H ρ u).Conn qD z := fun z =>
    EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inl rfl)) (gc z)
  -- elementary inequalities
  have hρew : ρ ≠ H.e w := fun h => hZA (by rw [h]; exact hwu)
  have hρw : ρ ≠ w := fun h => hρa (hN.unpinched _ _ (Perm.SameCycle.refl _ _) (sc_n_self ρ)
    (by have := hw; unfold Wd at this; rw [← h] at this; exact this.symm))
  have hn2ew : H.n (H.n ρ) ≠ H.e w := fun h => hZY (by rw [h]; exact hwu)
  have hn2w : H.n (H.n ρ) ≠ w := fun h => by
    have e1 : H.n ρ = H.n (H.n ρ) := hN.unpinched _ _ (sc_n_self ρ)
      ((sc_n_self ρ).trans (sc_n_self _)) (by have := hw; unfold Wd at this; rw [← h] at this; exact this)
    exact hρa (H.n.injective e1)
  -- sides
  have Kp : Kr (Gs H ρ u) pD (.inl (H.e w)) pD := Pc.c_x0 gp gb gP hWn hwwn hX2n
  have nKq : ¬ Kr (Gs H ρ u) pD (.inl (H.e w)) qD := Pc.c_ex0 gp gb gP hWn hwwn hX2n
  have Kfq : Kr (Gs H ρ u) qD (.inl w) qD := Pc.c_x0 gp gb gP hWf hwwf hX2f
  have nKfp : ¬ Kr (Gs H ρ u) qD (.inl w) pD := Pc.c_ex0 gp gb gP hWf hwwf hX2f
  have nscn : ∀ a b, (Gs H ρ u).n.SameCycle a b → Kr (Gs H ρ u) pD (.inl (H.e w)) a →
      Kr (Gs H ρ u) pD (.inl (H.e w)) b := fun a b h =>
    (Pc.c_nsc gp gb gP hWn hwwn hX2n h).1
  have nscf : ∀ a b, (Gs H ρ u).n.SameCycle a b → Kr (Gs H ρ u) qD (.inl w) a →
      Kr (Gs H ρ u) qD (.inl w) b := fun a b h =>
    (Pc.c_nsc gp gb gP hWf hwwf hX2f h).1
  have Krf : ∀ z, Kr (Gs H ρ u) qD (.inl w) z ↔ ¬ Kr (Gs H ρ u) pD (.inl (H.e w)) z := by
    intro z
    have := side_e_ring gp gb gP hWn hwwn hX2n gc z
    rwa [gs_e_p, gs_e_inl, (hp w).1] at this
  have srp := sc_rho_p hab hu hρu hρa
  have Kρ : Kr (Gs H ρ u) pD (.inl (H.e w)) (.inl ρ) := nscn _ _ srp Kp
  have infρ : InfG H ρ (.inl ρ) := Or.inr (Or.inr ⟨ρ, rfl, Perm.SameCycle.refl _ _⟩)
  have notIcN : ∀ {x}, KN (Gs H ρ u) pD (.inl (H.e w)) x →
      ¬ (Gs H ρ u).Inner (Kc (Kr (Gs H ρ u) pD (.inl (H.e w)))) x := fun hx h => by
    rcases hx.1 with h1 | h1
    · exact h.1 h1
    · exact h.2 h1
  have notIcF : ∀ {x}, KN (Gs H ρ u) qD (.inl w) x →
      ¬ (Gs H ρ u).Inner (Kc (Kr (Gs H ρ u) qD (.inl w))) x := fun hx h => by
    rcases hx.1 with h1 | h1
    · exact h.1 h1
    · exact h.2 h1
  -- near piece
  let rN : {z // KN (Gs H ρ u) pD (.inl (H.e w)) z} :=
    ⟨.inl ρ, Pc.kn_of_K gp gb gP hWn hwwn hX2n Kρ (by simp)⟩
  have hsgN : sgN pD (.inl (H.e w)) rN = .inl ρ :=
    Pc.sgN_of_ne gp gb gP hWn hwwn hX2n (z := rN) (show (Sum.inl ρ : E ⊕ Bool) ≠ .inl (H.e w) by simpa using hρew)
  have cN : ClassN (HN (Gs H ρ u) pD (.inl (H.e w))) rN := by
    refine Pc.classN_piece gp gb gP hWn hwwn hX2n gc rN ?_ ?_
    · intro z hK hn
      rw [hsgN] at hn
      refine cub_gen hab hu hρu hρa hN.cubic _ (.inl ρ) (fun z hK hz => ?_) z hK hn
      rcases infG_cases hab hu hρu hρa hz with h | h
      · exact srp.symm.trans h
      · exact (nKq (nscn _ _ h.symm hK)).elim
    · intro z z' hK hK' h1 h2 hf
      rw [hsgN] at h1 h2
      exact un_gen hab hu hρu hρa hN.unpinched _ nscn (fun h => nKq h.2) z z' hK hK'
        (infG_of_sc hab hu hρu hρa infρ h1) (infG_of_sc hab hu hρu hρa infρ h2) hf
  -- far piece
  let rF : {z // KN (Gs H ρ u) qD (.inl w) z} := ⟨.inl w, Pc.kn_w' gp gb gP hWf hwwf hX2f⟩
  have hsgF : sgN qD (.inl w) rF = qD := ite_eq_left rfl
  have cF : ClassN (HN (Gs H ρ u) qD (.inl w)) rF := by
    refine Pc.classN_piece gp gb gP hWf hwwf hX2f gcq rF ?_ ?_
    · intro z hK hn
      rw [hsgF] at hn
      refine cub_gen hab hu hρu hρa hN.cubic _ qD (fun z hK hz => ?_) z hK hn
      rcases infG_cases hab hu hρu hρa hz with h | h
      · exact (nKfp (nscf _ _ h.symm hK)).elim
      · exact h
    · intro z z' hK hK' h1 h2 hf
      rw [hsgF] at h1 h2
      exact un_gen hab hu hρu hρa hN.unpinched _ nscf (fun h => nKfp h.1) z z' hK hK'
        (infG_of_sc hab hu hρu hρa (Or.inr (Or.inl rfl)) h1)
        (infG_of_sc hab hu hρu hρa (Or.inr (Or.inl rfl)) h2) hf
  -- sizes
  have cardN : Fintype.card {z // KN (Gs H ρ u) pD (.inl (H.e w)) z} < N := by
    refine lt_of_lt_of_le (Fintype.card_lt_of_injective_not_surjective
      (fun z => rep (H := H) ρ u z.1) ?_ ?_) hcard
    · intro a b h
      obtain ⟨x, hx⟩ := inl_of a.2.2.1 a.2.2.2
      obtain ⟨y, hy⟩ := inl_of b.2.2.1 b.2.2.2
      apply Subtype.ext
      simp only [hx, hy, rep] at h ⊢; rw [h]
    · intro hs
      obtain ⟨a, ha⟩ := hs (H.n (H.n ρ))
      obtain ⟨x, hx⟩ := inl_of a.2.2.1 a.2.2.2
      simp only [hx, rep] at ha
      have hK := a.2.1
      rw [hx, ha] at hK
      have n1 : ¬ Kr (Gs H ρ u) pD (.inl (H.e w)) (.inl (H.n (H.n ρ))) := fun h =>
        nKq (nscn _ _ (Perm.SameCycle.symm (⟨1, by simp [gn_q hab hu hρu hρa]⟩ : (Gs H ρ u).n.SameCycle qD _)) h)
      have hz : ¬ ((.inl (H.n (H.n ρ)) : E ⊕ Bool) = pD ∨ (.inl (H.n (H.n ρ)) : E ⊕ Bool) =
          (Gs H ρ u).e pD ∨ (.inl (H.n (H.n ρ)) : E ⊕ Bool) = .inl (H.e w) ∨
          (.inl (H.n (H.n ρ)) : E ⊕ Bool) = (Gs H ρ u).e (.inl (H.e w))) := by
        rw [gs_e_p, gs_e_inl, (hp w).1]
        rintro (h | h | h | h)
        · cases h
        · cases h
        · exact hn2ew (Sum.inl.inj h)
        · exact hn2w (Sum.inl.inj h)
      rcases hK with h | h
      · exact n1 h
      · exact n1 ((Pc.c_e gp gb gP hWn hwwn hX2n hz).1 h)
  have cardF : Fintype.card {z // KN (Gs H ρ u) qD (.inl w) z} < N := by
    refine lt_of_lt_of_le (Fintype.card_lt_of_injective_not_surjective
      (fun z => rep (H := H) ρ u z.1) ?_ ?_) hcard
    · intro a b h
      obtain ⟨x, hx⟩ := inl_of a.2.2.2 a.2.2.1
      obtain ⟨y, hy⟩ := inl_of b.2.2.2 b.2.2.1
      apply Subtype.ext
      simp only [hx, hy, rep] at h ⊢; rw [h]
    · intro hs
      obtain ⟨a, ha⟩ := hs ρ
      obtain ⟨x, hx⟩ := inl_of a.2.2.2 a.2.2.1
      simp only [hx, rep] at ha
      have hK := a.2.1
      rw [hx, ha] at hK
      have n1 : ¬ Kr (Gs H ρ u) qD (.inl w) (.inl ρ) := fun h => nKfp (nscf _ _ srp.symm h)
      have hz : ¬ ((.inl ρ : E ⊕ Bool) = qD ∨ (.inl ρ : E ⊕ Bool) =
          (Gs H ρ u).e qD ∨ (.inl ρ : E ⊕ Bool) = .inl w ∨
          (.inl ρ : E ⊕ Bool) = (Gs H ρ u).e (.inl w)) := by
        rw [gs_e_q, gs_e_inl]
        rintro (h | h | h | h)
        · cases h
        · cases h
        · exact hρw (Sum.inl.inj h)
        · exact hρew (Sum.inl.inj h)
      rcases hK with h | h
      · exact n1 h
      · exact n1 ((Pc.c_e gp gb gP hWf hwwf hX2f hz).1 h)
  -- labels
  have hFG := faceLab_G hab hF
  have hAG := adjOK_G hab hp hA (u := u) ⟨w, hw, hwu.symm⟩
  have hfc : ∀ {x y}, H.f.SameCycle x y → φ x = φ y := fun h => faceLab_eq hF h
  have hfG : ∀ {x y}, (Gs H ρ u).f.SameCycle x y →
      φ (rep (H := H) ρ u x) = φ (rep (H := H) ρ u y) := fun h => faceLab_eq hFG h
  have lp : φ u = φ (H.e w) := (hfc hwu).symm
  have lq : φ (H.n ρ) = φ w := hfc hw
  have gN := ih (HN (Gs H ρ u) pD (.inl (H.e w))) rN (fun z => φ (rep (H := H) ρ u z.1)) cardN cN
    (faceLab_shrink hFG) (Pc.adjOK_P gp gb gP hWn hwwn hX2n gc hAG)
  have gF := ih (HN (Gs H ρ u) qD (.inl w)) rF (fun z => φ (rep (H := H) ρ u z.1)) cardF cF
    (faceLab_shrink hFG) (Pc.adjOK_P gp gb gP hWf hwwf hX2f gcq hAG)
  unfold Goal at gN gF ⊢
  have eN : (fun z : {z // KN (Gs H ρ u) pD (.inl (H.e w)) z} => φ (rep (H := H) ρ u z.1))
      ((HN (Gs H ρ u) pD (.inl (H.e w))).e rN) = φ (H.e ρ) := by
    simp only [shrink_e_val gp (Pc.kn_eclosed gp gb gP hWn hwwn hX2n)]; rfl
  have eF : (fun z : {z // KN (Gs H ρ u) qD (.inl w) z} => φ (rep (H := H) ρ u z.1))
      ((HN (Gs H ρ u) qD (.inl w)).e rF) = φ (H.e w) := by
    simp only [shrink_e_val gp (Pc.kn_eclosed gp gb gP hWf hwwf hX2f)]; rfl
  rw [eN] at gN; rw [eF] at gF
  have kef : KN (Gs H ρ u) qD (.inl w) (.inl (H.e w)) :=
    (Pc.kn_eclosed gp gb gP hWf hwwf hX2f _).2 (Pc.kn_w' gp gb gP hWf hwwf hX2f)
  have Kw : Kr (Gs H ρ u) pD (.inl (H.e w)) (.inl w) := by
    have := Pc.c_x1 gp gb gP hWn hwwn hX2n; rwa [gs_e_inl, (hp w).1] at this
  have knw : KN (Gs H ρ u) pD (.inl (H.e w)) (.inl w) :=
    Pc.kn_of_K gp gb gP hWn hwwn hX2n Kw (by simp)
  have hS : Finset.univ.image φ =
      Finset.univ.image (fun z : {z // KN (Gs H ρ u) pD (.inl (H.e w)) z} =>
        φ (rep (H := H) ρ u z.1)) ∪
      Finset.univ.image (fun z : {z // KN (Gs H ρ u) qD (.inl w) z} =>
        φ (rep (H := H) ρ u z.1)) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hK : Kr (Gs H ρ u) pD (.inl (H.e w)) (.inl x)
      · exact Or.inl ⟨⟨_, Pc.kn_of_K gp gb gP hWn hwwn hX2n hK (by simp)⟩, rfl⟩
      · exact Or.inr ⟨⟨_, Pc.kn_of_K gp gb gP hWf hwwf hX2f ((Krf _).2 hK) (by simp)⟩, rfl⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩) <;> exact ⟨_, rfl⟩
  have memL : ∀ v, v ∈ φ ρ :: φ (H.e ρ) :: outer H ρ φ → ∃ x, H.n.SameCycle ρ x ∧ φ x = v := by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨ρ, Perm.SameCycle.refl _ _, rfl⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, sc_ninv_self ρ, (hfc (face_e (H := H) ρ)).symm⟩
    · exact mem_outer.1 hv
  have scN := Pc.scN_iff gp gb gP hWn hwwn hX2n gc
  have scF := Pc.scN_iff gp gb gP hWf hwwf hX2f gcq
  rw [hS]
  refine Dec.chord _ _ (φ ρ) (φ (H.e ρ)) (φ w) (φ (H.e w)) (outer H ρ φ) _ _ gN gF
    ((hA w (H.e w)).2 ⟨w, Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩)
    (Finset.mem_image.2 ⟨⟨_, knw⟩, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.2 ⟨⟨_, Pc.kn_w' gp gb gP hWn hwwn hX2n⟩, Finset.mem_univ _, rfl⟩)
    ?_ ?_ ?_ ?_ ?_ ?_
  · -- hint
    intro z hz1 hz2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz1
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hz2
    rcases Pc.face_class gp gb gP hWn hwwn hX2n a.1 with h | h | h | h
    · exact Or.inr ((hfG h).symm.trans lp)
    · exact Or.inl ((hfG h).symm.trans lq)
    · have hi := h b.1 (hFG.inj _ _ hb).symm
      rcases b.2.1 with h1 | h1
      · exact ((Krf _).1 h1 hi.1).elim
      · exact ((Krf _).1 h1 hi.2).elim
    · exact absurd (h a.1 (Perm.SameCycle.refl _ _)) (notIcN a.2)
  · -- hno
    intro x hx y hy hxy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨t, h1, h2⟩ := (hAG _ _).1 hxy
    rcases Pc.face_class gp gb gP hWn hwwn hX2n a.1 with h | h | h | h
    · exact Or.inl (Finset.mem_image.2 ⟨⟨_, kef⟩, Finset.mem_univ _, lp.symm.trans (hfG h)⟩)
    · exact Or.inl (Finset.mem_image.2 ⟨rF, Finset.mem_univ _, lq.symm.trans (hfG h)⟩)
    · have ht := h t h1
      have hne : (Gs H ρ u).e t ≠ pD := fun he => by
        have : t = qD := by
          have := congrArg (Gs H ρ u).e he; rwa [(gp t).1, gs_e_p] at this
        rw [this] at ht; exact nKq ht.1
      exact Or.inr (Finset.mem_image.2 ⟨⟨_, Pc.kn_of_K gp gb gP hWn hwwn hX2n ht.2 hne⟩,
        Finset.mem_univ _, (hfG h2).symm⟩)
    · exact absurd (h a.1 (Perm.SameCycle.refl _ _)) (notIcN a.2)
  · -- hC1
    intro z hz _ _
    obtain ⟨c, hc, rfl⟩ := mem_outer.1 hz
    rw [scN, hsgN] at hc
    exact mem_outer.2 ⟨_, rep_inf hab hu hρu hρa (infG_of_sc hab hu hρu hρa infρ hc),
      (hfG (Pc.sgN_face gp gb gP hWn hwwn hX2n c)).symm⟩
  · -- hC2
    intro z hz h1 h2
    obtain ⟨c, hc, rfl⟩ := mem_outer.1 hz
    rw [scF, hsgF] at hc
    have Kc := Pc.sgN_K gp gb gP hWf hwwf hX2f c
    have lab := hfG (Pc.sgN_face gp gb gP hWf hwwf hX2f c)
    rcases infG_of_sc hab hu hρu hρa (Or.inr (Or.inl rfl)) hc with hs | hs | ⟨x, hs, hx⟩
    · rw [hs] at Kc; exact (nKfp Kc).elim
    · exact (h1 (lab.trans (by rw [hs]; exact lq))).elim
    · have lx : φ (rep (H := H) ρ u c.1) = φ x := by rw [lab, hs]; rfl
      rw [hs] at Kc
      refine ⟨mem_outer.2 ⟨x, hx, lx.symm⟩, fun he => ?_, fun he => ?_⟩
      · have hxρ : x = ρ := hN.unpinched _ _ hx (Perm.SameCycle.refl _ _)
          (hF.inj _ _ (lx.symm.trans he))
        rw [hxρ] at Kc; exact (Krf _).1 Kc Kρ
      · have he' : φ x = φ (H.n.symm ρ) := lx.symm.trans (he.trans (hfc (face_e ρ)))
        have hx' : x = H.n.symm ρ := hN.unpinched _ _ hx (sc_ninv_self ρ) (hF.inj _ _ he')
        by_cases hxu : x = u
        · exact h2 (lx.trans (by rw [hxu]; exact lp))
        have hxa : x ≠ H.n ρ := fun h => h3 (by
          have := congrArg H.n (hx'.symm.trans h); simpa using this.symm)
        have : (Gs H ρ u).n.SameCycle (.inl x) (.inl ρ) :=
          ⟨1, by simp only [zpow_one]; rw [gn_inl hab hu hρu hρa hxa hxu, hx']; simp⟩
        exact (Krf _).1 (nscf _ _ this Kc) Kρ
  · -- hI1
    intro z hz hn hm
    apply hn
    obtain ⟨x, hx, rfl⟩ := memL z hm
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hz
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_outer.2 ?_))
    have viaK : ∀ y, Kr (Gs H ρ u) pD (.inl (H.e w)) (.inl y) →
        (Gs H ρ u).n.SameCycle pD (.inl y) → φ y = φ x →
        ∃ c, (HN (Gs H ρ u) pD (.inl (H.e w))).n.SameCycle rN c ∧
          φ (rep (H := H) ρ u c.1) = φ x := by
      intro y Ky hy hφ
      refine ⟨⟨_, Pc.kn_of_K gp gb gP hWn hwwn hX2n Ky (by simp)⟩, ?_, hφ⟩
      rw [scN, hsgN, Pc.sgN_of_ne gp gb gP hWn hwwn hX2n (Pc.K_ne_w' gp gb gP hWn hwwn hX2n Ky)]
      exact srp.symm.trans hy
    rcases inf_split hab hu hρu hρa hx with hpx | hqx
    · exact viaK x (nscn _ _ hpx Kp) hpx rfl
    have nKx : ¬ Kr (Gs H ρ u) pD (.inl (H.e w)) (.inl x) := fun h => nKq (nscn _ _ hqx.symm h)
    rcases Pc.face_class gp gb gP hWn hwwn hX2n a.1 with h | h | h | h
    · refine ⟨⟨_, Pc.kn_w' gp gb gP hWn hwwn hX2n⟩, ?_, lp.symm.trans ((hfG h).trans ha)⟩
      rw [scN, hsgN]; convert srp.symm using 1
      exact ite_eq_left rfl
    · have hpa : (Gs H ρ u).n.SameCycle pD (.inl (H.n ρ)) :=
        Perm.SameCycle.symm ⟨1, by simp [gn_a hab hu hρu hρa]⟩
      exact viaK _ (nscn _ _ hpa Kp) hpa ((hfG h).trans ha)
    · exact (nKx (h _ (hFG.inj a.1 (.inl x) ha)).1).elim
    · exact absurd (h a.1 (Perm.SameCycle.refl _ _)) (notIcN a.2)
  · -- hI2
    intro z hz hn hm
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hz
    obtain ⟨x, hx, hφ⟩ := memL _ hm
    rcases Pc.face_class gp gb gP hWf hwwf hX2f b.1 with h | h | h | h
    · exact hn (by rw [← hb]; exact List.mem_cons.2 (Or.inl ((hfG h).symm.trans lq)))
    · exact hn (by
        rw [← hb]
        exact List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl ((hfG h).symm.trans lp))))
    · have Kx := (h _ (hFG.inj b.1 (.inl x) (hb.trans hφ.symm))).1
      rcases inf_split hab hu hρu hρa hx with hpx | hqx
      · exact nKfp (nscf _ _ hpx.symm Kx)
      · refine hn (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_outer.2
          ⟨⟨_, Pc.kn_of_K gp gb gP hWf hwwf hX2f Kx (by simp)⟩, ?_, hφ⟩)))
        rw [scF, hsgF, Pc.sgN_of_ne gp gb gP hWf hwwf hX2f (Pc.K_ne_w' gp gb gP hWf hwwf hX2f Kx)]
        exact hqx
    · exact absurd (h b.1 (Perm.SameCycle.refl _ _)) (notIcF b.2)

end ChordFin

theorem chord_step {V0 : Type} [DecidableEq V0] {Adj0 : V0 → V0 → Prop} {N : ℕ}
    (ih : IHyp Adj0 N) {φ : E → V0} (hcard : Fintype.card E ≤ N) (hN : ClassN H ρ)
    (h3 : H.n (H.n ρ) ≠ ρ) (hC : ¬ NoChord H ρ) (hconn : ∀ z, H.Conn ρ z)
    (hF : FaceLab H φ) (hA : AdjOK Adj0 H φ) : Goal Adj0 H ρ φ := by
  classical
  unfold NoChord at hC
  push Not at hC
  obtain ⟨w, u, hw, hu, hwu, hZA, hZY⟩ := hC
  exact chord_main (u := u) ih hcard hN h3 hw hu hwu hZA hZY hconn hF hA

end FCT.Thom
