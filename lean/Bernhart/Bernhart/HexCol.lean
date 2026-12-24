module

public import Bernhart.HexJoin

@[expose] public section

/-! # The contraction of a wheel of hexagons with an odd hub, continued -/

namespace Bernhart
open FCT.Dred (Conf RingSet get)
open FCT FCT.Map FCT.Dred.Conf Wheels Wheels.Wheel Fam

/-- the hub with `n` hexagons -/
def hexes (n : ℕ) : Wheel := ofSizes (List.replicate n 6)

section
variable {n : ℕ}

theorem hexes_ok (h3 : 3 ≤ n) : (hexes n).Ok := ok_ofSizes (by simpa using h3) (by simp)
theorem hexes_n : (hexes n).n = n := by simp [hexes, ofSizes]
theorem hexes_r : (hexes n).r = 2 * n := by simp [hexes, ofSizes, edges, Nat.mul_comm]
theorem hexes_st {i : ℕ} (hi : i ≤ n) : (hexes n).st i = 2 * i := by
  simp [hexes, ofSizes, edges, List.take_replicate, Nat.min_eq_left hi, Nat.mul_comm]
theorem hexes_ow (h3 : 3 ≤ n) {q : ℕ} (hq : q < 2 * n) : (hexes n).ow q = q / 2 := by
  obtain ⟨a, b, c⟩ := (hexes_ok h3).ow q (by rw [hexes_r]; exact hq)
  rw [hexes_n] at a
  rw [hexes_st (by omega)] at b c; omega

theorem hexes_sc (i : ℕ) : (hexes n).sc i = if i + 1 = n then 0 else i + 1 := by unfold Wheel.sc; rw [hexes_n]
theorem hexes_wr (q : ℕ) : (hexes n).wr q = if q = 2 * n then 0 else q := by unfold Wheel.wr; rw [hexes_r]

/-- the contraction: the legs `leg`, each joined to ring places that it touches at an end -/
def hexMerge (h3 : 3 ≤ n) (leg : ℕ → Prop) (M : ℕ → ℕ → Prop) (hM : ∀ i q, M i q → leg i ∧ (q = 2 * i ∨ q = 2 * i + 2 ∨ q = 0 ∧ i + 1 = n))
    (hl : ∀ i < n, leg i → ¬ leg (if i + 1 = n then 0 else i + 1)) : Merge (hexes n) where
  leg := leg
  M := M
  legs i hi h1 h2 := by rw [hexes_n] at hi; rw [hexes_sc] at h2; exact hl i hi h1 h2
  corner i hi h1 h2 := by rw [hexes_n] at hi; rw [hexes_sc] at h1 h2; exact hl i hi (hM _ _ h1).1 (hM _ _ h2).1
  side q hq h1 h2 := by
    rw [hexes_r] at hq
    rw [hexes_ow h3 hq] at h1 h2
    have h1 := (hM _ _ h1).2
    rw [hexes_wr] at h2
    split_ifs at h2 with e
    · have h2 := (hM _ _ h2).2; omega
    · have h2 := (hM _ _ h2).2; omega
  pent i hi _ _ _ _ e := by
    have := sc_lt (hexes_ok h3) hi
    rw [hexes_n] at this
    rw [hexes_st (by omega), hexes_st (by omega)] at e; omega

/-- `n-1` neighbors of the hub have one leg in each pair -/
def gA (h5 : 5 ≤ n) : Merge (hexes n) := hexMerge (by omega) (fun i => i % 2 = 0 ∧ i + 1 < n) (fun i q => (i % 2 = 0 ∧ i + 1 < n) ∧ (q = 2 * i ∨ q = 2 * i + 2))
  (fun i q h => ⟨h.1, by omega⟩) (fun i _ h h' => by split_ifs at h' <;> omega)

/-- two legs `p` and `j`; `p` is joined to the last place `2 n - 2` and `j` to the place `f` -/
def gB (h5 : 5 ≤ n) {p j : ℕ} (f : ℕ) (hp : p + 1 = n ∨ p + 2 = n) (hj : j + 2 < n) (h0 : p + 1 = n → j ≠ 0) (h1 : p + 2 = n → j + 3 ≠ n) : Merge (hexes n) :=
  hexMerge (by omega) (fun i => i = p ∨ i = j) (fun i q => i = p ∧ q = 2 * n - 2 ∨ i = j ∧ q = f ∧ (f = 2 * j ∨ f = 2 * j + 2))
    (fun i q h => by omega) (fun i _ h h' => by split_ifs at h' <;> omega)

/-- the faces that `gA` joins to the hub -/
def Cl (n f : ℕ) : Prop := ∃ j, j % 2 = 0 ∧ j + 1 < n ∧ (f = 2 * n + n ∨ f = 2 * n + j ∨ f = 2 * j ∨ f = 2 * j + 2)

variable (h5 : 5 ≤ n) (ho : n % 2 = 1) {D : Type} [DecidableEq D] [Finite D] {G : Map D} (hG : Good G)

include h5 in
theorem cl_of {d : Dart} (hd : (hexes n).In d) (hx : (gA h5).X d) : Cl n ((hexes n).F d) := by
  have ok := hexes_ok (n := n) (by omega)
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> (first | rw [hexes_n] at h1 | rw [hexes_r] at h1) <;> interval_cases s <;>
    simp only [Merge.X, gA, hexMerge] at hx <;> simp only [Wheel.F, hexes_n, hexes_r]
  · exact ⟨0, by omega⟩
  · exact ⟨i, by omega⟩
  · exact ⟨_, hx.1.1, hx.1.2, by omega⟩
  · have hs := sc_lt ok (by rw [hexes_n]; exact h1); rw [hexes_n] at hs
    rw [hexes_st (by omega)] at hx
    rw [wr_st ok (by rw [hexes_n]; exact h1), hexes_st (by omega)]
    exact ⟨i, by omega⟩
  · exact ⟨_, hx.1.1, hx.1.2, by omega⟩
  · exact ⟨_, hx.1.1, hx.1.2, by omega⟩

include h5 ho hG in
/-- **The coloring of the map.** -/
theorem hex_col (o : Occ (hexes n).conf G) : ∃ c : D → Fin 4, (∀ y, c (G.f y) = c y) ∧
    (∀ z, (¬ ∃ y, ((gA h5).Xn y ∨ y = (hexes n).num (.h (n - 2) 2) ∨ y = (hexes n).num (.c (n - 2) 1)) ∧ o.φ y = z) → c (G.e z) ≠ c z) ∧
    (∀ y, (gA h5).Xn y → c (o.φ ((hexes n).conf.eC y)) = c (o.φ y)) ∧
    c (o.φ ((hexes n).num (.h (n - 2) 0))) = c (o.φ ((hexes n).num (.c (n - 2) 2))) := by
  classical
  have ok := hexes_ok (n := n) (by omega)
  have hC := conn ok
  have S := (hexes n).conf.spec_of_valid (valid ok)
  have hr3 := r3 ok
  have hp := hG.hp
  have hsc : (hexes n).sc (n - 2) = n - 1 := by rw [hexes_sc]; split_ifs <;> omega
  -- the darts at the extra edge
  have i0 : (hexes n).In (.h (n - 2) 0) := ⟨by rw [hexes_n]; omega, by omega⟩
  have i2 : (hexes n).In (.h (n - 2) 2) := ⟨by rw [hexes_n]; omega, by omega⟩
  have j1 : (hexes n).In (.c (n - 2) 1) := ⟨by rw [hexes_n]; omega, by omega⟩
  have j2 : (hexes n).In (.c (n - 2) 2) := ⟨by rw [hexes_n]; omega, by omega⟩
  set φ : Dart → D := fun d => o.φ ((hexes n).num d) with hφ
  have φn : ∀ {d}, (hexes n).In d → G.n (φ d) = φ (nxt d) := fun h => by
    have := o.hn _ (num_lt h); rwa [num_nxt h] at this
  have φe : ∀ {d}, (hexes n).In d → (hexes n).E d ≠ d → G.e (φ d) = φ ((hexes n).E d) := fun h h' => by
    have := o.he _ (num_lt h) ((inner_iff ok h).2 h'); rwa [eC_eq h] at this
  have φi : ∀ {d d'}, (hexes n).In d → (hexes n).In d' → φ d = φ d' → d = d' := fun h h' e => num_inj h h' (o.inj _ (num_lt h) _ (num_lt h') e)
  have φF : ∀ {d d'}, (hexes n).In d → (hexes n).In d' → G.f.SameCycle (φ d) (φ d') → (hexes n).F d = (hexes n).F d' := by
    intro d d' h h' e
    by_contra hne
    rcases sep ok (num_lt h) (num_lt h') (by rwa [face_eq h, face_eq h']) with k | k
    · have := sep_sound hG S hC o k e; rw [face_eq h, face_eq h'] at this; exact hne this
    · have := sep_sound hG S hC o k e.symm; rw [face_eq h, face_eq h'] at this; exact hne this.symm
  have φS : ∀ {d d'}, (hexes n).In d → (hexes n).In d' → (hexes n).F d = (hexes n).F d' → G.f.SameCycle (φ d) (φ d') := fun h h' e =>
    same hG S hC o (num_lt h) (num_lt h') (by rw [face_eq h, face_eq h', e])
  have e0 : G.e (φ (.h (n - 2) 2)) = φ (.c (n - 2) 1) := φe i2 (by simp [E])
  have n0 : G.n (φ (.h (n - 2) 2)) = φ (.h (n - 2) 0) := φn i2
  have n1 : G.n (G.e (φ (.h (n - 2) 2))) = φ (.c (n - 2) 2) := by rw [e0]; exact φn j1
  have Fj : (hexes n).F (.c (n - 2) 2) = 2 * n - 2 := by
    show (hexes n).wr _ = _
    rw [hexes_st (by omega), hexes_wr, ite_eq_right (by omega)]; omega
  have Fi : (hexes n).F (.h (n - 2) 0) = 2 * n + n := by show (hexes n).r + (hexes n).n = _; rw [hexes_n, hexes_r]
  -- a contracted edge read as a dart of the wheel
  have rd : ∀ {g : Merge (hexes n)} {d : D}, (∃ y, g.Xn y ∧ o.φ y = d) → ∃ x, (hexes n).In x ∧ g.X x ∧ φ x = d := by
    rintro g _ ⟨_, ⟨x, h1, h2, rfl⟩, rfl⟩; exact ⟨x, h1, h2, rfl⟩
  have orb : ∀ {x d}, (hexes n).In x → G.n.SameCycle (φ x) d → d = φ x ∨ d = φ (nxt x) ∨ d = φ (nxt (nxt x)) := by
    intro x d hx h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    rcases n_cases hG.hc i (φ x) with h | h | h <;> rw [hi] at h
    · exact .inl h
    · exact .inr (.inl (h.trans (φn hx)))
    · exact .inr (.inr (by rw [h, ← nn_eq hG.hc, φn hx, φn (in_nxt hx)]))
  have Fow : ∀ {q}, q < 2 * n → (hexes n).ow q = q / 2 := hexes_ow (by omega)
  -- no contracted edge lies at the last place
  have noF : ∀ x, (hexes n).In x → (gA h5).X x → (hexes n).F x ≠ 2 * n - 2 := by
    intro d hd hx
    rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> (first | rw [hexes_n] at h1 | rw [hexes_r] at h1) <;> interval_cases s <;>
      simp only [Merge.X, gA, hexMerge] at hx <;> simp only [Wheel.F, hexes_n, hexes_r]
    · omega
    · omega
    · omega
    · rw [wr_st ok (by rw [hexes_n]; exact h1)]
      have hs := sc_lt ok (by rw [hexes_n]; exact h1); rw [hexes_n] at hs
      rw [hexes_st (by omega)] at hx ⊢; omega
    · omega
    · rw [Fow h1] at hx; omega
  obtain ⟨L, hL, hd⟩ := darts_list hG S o (csparse ok (gA h5))
  obtain ⟨c, c1, c2, c3, c4⟩ := join_col hG (d := φ (.h (n - 2) 2)) (sparse_of hG S hC o (csparse ok (gA h5))) hL hd
    (by rw [n0, n1]; intro h; have := φF i0 j2 h; rw [Fi, Fj] at this; omega)
    (by
      intro y hy
      obtain ⟨x, hx, hx', rfl⟩ := rd hy
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases orb i2 h with h | h | h
        · obtain rfl := φi hx i2 h; exact hx'
        · obtain rfl := φi hx (in_nxt i2) h
          simp only [nxt, Fam.Piece.nS] at hx'; norm_num [Merge.X, gA, hexMerge, hsc] at hx'; omega
        · obtain rfl := φi hx (in_nxt (in_nxt i2)) h
          simp only [nxt, Fam.Piece.nS] at hx'; norm_num [Merge.X, gA, hexMerge] at hx'; omega
      · rw [e0] at h
        rcases orb j1 h with h | h | h
        · obtain rfl := φi hx j1 h; exact hx'
        · obtain rfl := φi hx (in_nxt j1) h
          simp only [nxt, Fam.Piece.nS] at hx'; norm_num [Merge.X, gA, hexMerge] at hx'; omega
        · obtain rfl := φi hx (in_nxt (in_nxt j1)) h
          simp only [nxt, Fam.Piece.nS] at hx'; norm_num [Merge.X, gA, hexMerge, hsc] at hx'; omega)
    (by
      intro y hy h
      obtain ⟨x, hx, hx', rfl⟩ := rd hy
      rw [n1] at h
      exact noF x hx hx' ((φF hx j2 h).trans Fj))
    (by
      intro z hz _ _ h1 h2
      rw [n1] at h1; rw [n0] at h2
      -- `z` lies on a face that is joined to the hub
      have key : ∀ {u w}, MRel G (fun d => ∃ y, (gA h5).Xn y ∧ o.φ y = d) u w → G.f.SameCycle u w ∨
          ((∃ x, (hexes n).In x ∧ Cl n ((hexes n).F x) ∧ G.f.SameCycle u (φ x)) ∧ ∃ x, (hexes n).In x ∧ Cl n ((hexes n).F x) ∧ G.f.SameCycle w (φ x)) := by
        intro u w h
        induction h with
        | rel u w h =>
          rcases h with h | ⟨h, rfl⟩
          · exact .inl h
          · obtain ⟨x, hx, hx', rfl⟩ := rd h
            have hE : (hexes n).E x ≠ x := fun e => by obtain ⟨q, rfl⟩ := (E_eq ok hx).1 e; exact hx'
            exact .inr ⟨⟨x, hx, cl_of h5 hx hx', .refl _ _⟩, _, in_E ok hx, cl_of h5 (in_E ok hx) (X_E ok _ hx hx'), by rw [φe hx hE]⟩
        | refl => exact .inl (.refl _ _)
        | symm u w _ ih => exact ih.imp (·.symm) (·.symm)
        | trans u v w _ _ i1 i2 =>
          rcases i1 with i1 | ⟨a, x, b, c, e⟩ <;> rcases i2 with i2 | ⟨⟨x', b', c', e'⟩, a'⟩
          · exact .inl (i1.trans i2)
          · exact .inr ⟨⟨x', b', c', i1.trans e'⟩, a'⟩
          · exact .inr ⟨a, x, b, c, i2.symm.trans e⟩
          · exact .inr ⟨a, a'⟩
      obtain ⟨x, hx, ⟨j, j0, j1', hF⟩, hs⟩ : ∃ x, (hexes n).In x ∧ Cl n ((hexes n).F x) ∧ G.f.SameCycle z (φ x) := by
        rcases key h2 with h | ⟨h, -⟩
        · exact ⟨_, i0, ⟨0, by rw [Fi]; omega⟩, h⟩
        · exact h
      -- a contraction with two legs that joins this face to the last place
      obtain ⟨p, hpp, h0, h1'⟩ : ∃ p, (p + 1 = n ∨ p + 2 = n) ∧ (p + 1 = n → j ≠ 0) ∧ (p + 2 = n → j + 3 ≠ n) := by
        by_cases h : j = 0
        · exact ⟨n - 2, by omega⟩
        · exact ⟨n - 1, by omega⟩
      have hj : j + 2 < n := by omega
      set g := gB h5 ((hexes n).F x) hpp hj h0 h1' with hgdef
      obtain ⟨L', hL', hd'⟩ := darts_list hG S o (csparse ok g)
      have pn : p < n := by omega
      have mem : ∀ {d}, (hexes n).In d → g.X d → ∃ y, g.Xn y ∧ o.φ y = φ d := fun h h' => ⟨_, ⟨_, h, h', rfl⟩, rfl⟩
      have legp : g.X (.h p 1) := .inl rfl
      have legj : g.X (.h j 1) := .inr rfl
      have ip : (hexes n).In (.h p 1) := ⟨by rw [hexes_n]; exact pn, by omega⟩
      have ij : (hexes n).In (.h j 1) := ⟨by rw [hexes_n]; omega, by omega⟩
      obtain ⟨c, k1, k2, k3⟩ := contract_col hG (sparse_of hG S hC o (csparse ok g)) (L := L') (by
        rintro rfl; simpa using (hL' _).1 (mem ip legp)) hL' hd'
      have csc : ∀ {u w}, G.f.SameCycle u w → c u = c w := fun h =>
        sameCycle_rec _ (R := fun u w => c u = c w) ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ (fun z => (k1 z).symm) h
      -- the color of a dart depends on its face only
      have cF : ∀ {d d'}, (hexes n).In d → (hexes n).In d' → (hexes n).F d = (hexes n).F d' → c (φ d) = c (φ d') := fun h h' e => csc (φS h h' e)
      have cE : ∀ {d}, (hexes n).In d → g.X d → c (φ ((hexes n).E d)) = c (φ d) := fun {d} h h' => by
        have hE : (hexes n).E d ≠ d := fun e => by obtain ⟨q, rfl⟩ := (E_eq ok h).1 e; exact h'
        rw [← φe h hE]; exact k3 _ (mem h h')
      have hub : ∀ i < n, c (φ ((hexes n).E (.h i 1))) = c (φ (.h (n - 2) 0)) := fun i hi =>
        cF (in_E ok (d := .h i 1) ⟨by rw [hexes_n]; exact hi, by omega⟩) i0 rfl
      -- the leg `i` and the ring place `q` that it is joined to
      have ring : ∀ i < n, ∀ q, (q = 2 * i ∨ q = 2 * i + 2) → q < 2 * n → g.leg i → g.M i q → ∃ d, (hexes n).In d ∧ (hexes n).F d = q ∧
          c (φ d) = c (φ (.h (n - 2) 0)) := by
        intro i hi q hq hq' hl hm
        have ii : (hexes n).In (.h i 1) := ⟨by rw [hexes_n]; exact hi, by omega⟩
        have ci : c (φ (.h i 1)) = c (φ (.h (n - 2) 0)) := by rw [← hub i hi]; exact (cE ii hl).symm
        rcases hq with hq | hq
        · have iq : (hexes n).In (.p q 1) := ⟨by rw [hexes_r]; exact hq', by omega⟩
          have ho : (hexes n).ow q = i := by rw [Fow hq']; omega
          refine ⟨_, iq, rfl, ?_⟩
          rw [← ci, ← cE iq (show g.M ((hexes n).ow q) q by rw [ho]; exact hm)]
          exact cF (in_E ok iq) ii (by rw [F_E_p1 ok (by rw [hexes_r]; exact hq'), ho]; rfl)
        · have ic : (hexes n).In (.c i 2) := ⟨by rw [hexes_n]; exact hi, by omega⟩
          have hs' : (hexes n).st ((hexes n).sc i) = q := by
            rw [hexes_sc, ite_eq_right (by omega), hexes_st (by omega)]; omega
          have hF' : (hexes n).F (.c i 2) = q := by show (hexes n).wr _ = _; rw [wr_st ok (by rw [hexes_n]; exact hi), hs']
          refine ⟨_, ic, hF', ?_⟩
          rw [← ci, ← cE ic (show g.M i ((hexes n).st ((hexes n).sc i)) by rw [hs']; exact hm)]
          refine cF (in_E ok ic) ii ?_
          show (hexes n).r + (hexes n).ow _ = (hexes n).r + i
          rw [hexes_st (by omega), Fow (by omega)]; omega
      have last : c (φ (.c (n - 2) 2)) = c (φ (.h (n - 2) 0)) := by
        obtain ⟨d, a, b, e⟩ := ring p pn (2 * n - 2) (by omega) (by omega) (.inl rfl) (.inl ⟨rfl, rfl⟩)
        rw [← e]; exact cF j2 a (Fj.trans b.symm)
      have first : c (φ x) = c (φ (.h (n - 2) 0)) := by
        rcases hF with h | h | h
        · exact cF hx i0 (h.trans Fi.symm)
        · rw [← hub j (by omega), cE ij legj]
          exact cF hx ij (h.trans (by show _ = (hexes n).r + j; rw [hexes_r]))
        · obtain ⟨d, a, b, e⟩ := ring j (by omega) ((hexes n).F x) (by omega) (by omega) (.inr rfl) (.inr ⟨rfl, rfl, by omega⟩)
          rw [← e]; exact cF hx a b.symm
      have hzX : ¬ ∃ y, g.Xn y ∧ o.φ y = z := by
        intro hzx
        obtain ⟨y, hy, hy', rfl⟩ := rd hzx
        have hE : (hexes n).E y ≠ y := fun e => by obtain ⟨q, rfl⟩ := (E_eq ok hy).1 e; exact hy'
        have a1 := φF hy hx hs
        rw [φe hy hE] at h1
        have a2 := (φF (in_E ok hy) j2 h1).trans Fj
        -- `y` leads from the leg `p` to the last place
        have : (hexes n).F y = 2 * n + p := by
          have hy2 := X_E ok g hy hy'
          have : ∀ e, (hexes n).In e → g.X e → (hexes n).F e = 2 * n - 2 → (hexes n).F ((hexes n).E e) = 2 * n + p := by
            intro d hd hx hF2
            rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> (first | rw [hexes_n] at h1 | rw [hexes_r] at h1) <;> interval_cases s <;>
              simp only [Merge.X] at hx <;> simp only [Wheel.F, hexes_n, hexes_r] at hF2
            · omega
            · omega
            · omega
            · rw [wr_st ok (by rw [hexes_n]; exact h1)] at hF2
              show (hexes n).r + (hexes n).ow _ = _
              rw [hF2] at hx
              have : i = p := by
                rcases hx with hx | hx
                · exact hx.1
                · have := hx.2; omega
              rw [hexes_r, hexes_st (by omega), Fow (by omega)]; omega
            · omega
            · rw [F_E_p1 ok (by rw [hexes_r]; exact h1), hexes_r, Fow h1]
              rw [Fow h1, hF2] at hx
              rcases hx with hx | hx
              · omega
              · have := hx.2; omega
          have := this _ (in_E ok hy) hy2 a2
          rwa [E_E ok hy] at this
        rw [← a1, this] at hF; omega
      exact k2 z hzX (by rw [csc h1, last, ← first, csc hs]))
  refine ⟨c, c1, fun z hz => c2 z (fun ⟨y, h, h'⟩ => hz ⟨y, .inl h, h'⟩) ?_ ?_, fun y hy => ?_, ?_⟩
  · rintro rfl; exact hz ⟨_, .inr (.inl rfl), rfl⟩
  · rw [e0]; rintro rfl; exact hz ⟨_, .inr (.inr rfl), rfl⟩
  · obtain ⟨h1, h2⟩ := (csparse ok (gA h5)).inner _ hy
    rw [← o.he _ h1 h2]; exact c3 _ ⟨y, hy, rfl⟩
  · rw [n0, n1] at c4; exact c4

end
end Bernhart
