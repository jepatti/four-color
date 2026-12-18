import FourColorGeometry.Franklin.FrLegal
import FourColorGeometry.Franklin.FrG0Sound
import FourColorGeometry.Fan.FaceColor

/-! # Extendable frame words of Franklin's wheel are ring traces, every hub degree `m + 5`

`ExtFr` reads the ring in frame order (rotated by 2): `s0 t s1` = rings `2, 3, 4`, then `u` =
rings `5 .. 2m+7, 0, 1`.  Inner colors: `z` = six `K0`, the run `G i` = six `K(m+2-i)`,
`fa, fb` = fives `K(m+3), K(m+4)`, `h` = hub. -/

namespace FourColor

open _root_.List Hypermap Sym.FrLink

theorem sixRun_idx {h z c : Color} {u : List Color} (hr : SixRun h z c u) :
    ∃ (G : ℕ → Color) (k : ℕ), u.length = 2 * k + 3 ∧ G 0 = c ∧
      (∀ i < k, u.getD (2 * i) 0 ≠ G i ∧ u.getD (2 * i + 1) 0 ≠ G i ∧ G (i + 1) ≠ h ∧
        G (i + 1) ≠ G i ∧ u.getD (2 * i + 1) 0 ≠ G (i + 1)) ∧
      u.getD (2 * k) 0 ≠ G k ∧ u.getD (2 * k + 1) 0 ≠ G k ∧ z ≠ G k ∧ u.getD (2 * k + 1) 0 ≠ z ∧
      u.getD (2 * k + 2) 0 ≠ z := by
  induction hr with
  | @fin c a r b h1 h2 h3 h4 h5 =>
    exact ⟨fun _ => c, 0, rfl, rfl, fun i hi => absurd hi (by omega), h1, h2, h3, h4, h5⟩
  | @cons c a r y u h1 h2 h3 h4 h5 _ ih =>
    obtain ⟨G, k, hl, h0, hst, f1, f2, f3, f4, f5⟩ := ih
    refine ⟨fun i => if i = 0 then c else G (i - 1), k + 1, by simp [hl]; omega, by simp, ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · simp only [if_true, show (0 + 1 = 0) = False by simp, if_false, Nat.add_sub_cancel, h0]
        exact ⟨h1, h2, h3, h4, h5⟩
      · have := hst i (by omega)
        simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
        rw [show 2 * (i + 1) = 2 * i + 2 by omega, show 2 * i + 2 + 1 = 2 * i + 1 + 2 by omega]
        simpa using this
    · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 1 + 2 by omega,
        show 2 * k + 2 + 2 = 2 * k + 2 + 2 by rfl]
      simpa using ⟨f1, f2, f3, f4, f5⟩

/-- The color of position `x`. -/
def frG (m : ℕ) (φ G : ℕ → Color) (h z fa fb : Color) (x : ℕ) : Color :=
  if x < 2 * m + 8 then φ x else if x = 2 * m + 8 then z else if x ≤ 3 * m + 10 then G (3 * m + 10 - x)
  else if x = 3 * m + 11 then fa else if x = 3 * m + 12 then fb else h

variable (m : ℕ) (φ G : ℕ → Color) (h z fa fb : Color) in
/-- The inner-edge conditions, by position. -/
structure FrExt : Prop where
  hw : φ (2 * m + 8) = φ 0
  hp : ∀ i < 2 * m + 8, φ i ≠ φ (i + 1)
  hfb : h ≠ fb
  hz : h ≠ z
  fbz : fb ≠ z
  s0fb : φ 2 ≠ fb
  s0z : φ 2 ≠ z
  tfb : φ 3 ≠ fb
  fah : fa ≠ h
  fafb : fa ≠ fb
  tfa : φ 3 ≠ fa
  s1fa : φ 4 ≠ fa
  ch : G 0 ≠ h
  cfa : G 0 ≠ fa
  s1c : φ 4 ≠ G 0
  run : ∀ i < m + 1, φ (2 * i + 5) ≠ G i ∧ φ (2 * i + 6) ≠ G i ∧ G (i + 1) ≠ h ∧
    G (i + 1) ≠ G i ∧ φ (2 * i + 6) ≠ G (i + 1)
  l1 : φ (2 * m + 7) ≠ G (m + 1)
  l2 : φ 0 ≠ G (m + 1)
  l3 : z ≠ G (m + 1)
  l4 : φ 0 ≠ z
  l5 : φ 1 ≠ z

section Proper
variable {m : ℕ} {φ G : ℕ → Color} {h z fa fb : Color}

theorem frG_r {x : ℕ} (hx : x < 2 * m + 8) : frG m φ G h z fa fb x = φ x := by
  unfold frG; rw [if_pos hx]

theorem FrExt.gh (E : FrExt m φ G h z fa fb) {i : ℕ} (hi : i ≤ m + 1) : G i ≠ h := by
  rcases i with _ | i
  · exact E.ch
  · exact (E.run i (by omega)).2.2.1

/-- Every edge `FL u v` gets two distinct colors. -/
theorem fr_fl_proper (E : FrExt m φ G h z fa fb) {u v : ℕ} (hl : FL m u v) :
    frG m φ G h z fa fb u ≠ frG m φ G h z fa fb v := by
  have ring : ∀ a b, a < 2 * m + 8 → b < 2 * m + 8 → (b + 1 = a ∨ a + 1 = b ∨ (a = 0 ∧ b = 2 * m + 7) ∨
      (b = 0 ∧ a = 2 * m + 7)) → frG m φ G h z fa fb a ≠ frG m φ G h z fa fb b := by
    intro a b ha hb hab
    rw [frG_r ha, frG_r hb]
    rcases hab with hab | hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · subst hab; exact Ne.symm (E.hp b (by omega))
    · subst hab; exact E.hp a (by omega)
    · intro e; exact E.hp (2 * m + 7) (by omega) (by rw [← e, show 2 * m + 7 + 1 = 2 * m + 8 by omega, E.hw])
    · intro e; exact E.hp (2 * m + 7) (by omega) (by rw [e, show 2 * m + 7 + 1 = 2 * m + 8 by omega, E.hw])
  have gG : ∀ x, 2 * m + 9 ≤ x → x ≤ 3 * m + 10 → frG m φ G h z fa fb x = G (3 * m + 10 - x) := by
    intro x h1 h2; unfold frG; rw [if_neg (by omega), if_neg (by omega), if_pos h2]
  have gz : frG m φ G h z fa fb (2 * m + 8) = z := by unfold frG; rw [if_neg (by omega), if_pos rfl]
  have ga : frG m φ G h z fa fb (3 * m + 11) = fa := by
    unfold frG; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have gb : frG m φ G h z fa fb (3 * m + 12) = fb := by
    unfold frG; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have gh : frG m φ G h z fa fb (3 * m + 13) = h := by
    unfold frG; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have gr : ∀ x, x < 2 * m + 8 → frG m φ G h z fa fb x = φ x := fun x hx => frG_r hx
  unfold FL at hl
  simp only [frHeadE, kn, mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at hl
  rcases hl with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩) | (⟨h1, h2, h3, h4 | h4 | h4⟩ | ⟨h1, h2, h3, h4 | h4⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨h1, h2, h4 | h4⟩ | ⟨rfl, rfl⟩
  -- head
  · exact ring 1 0 (by omega) (by omega) (by omega)
  · rw [gr 1 (by omega), show 2 * m + 8 + 0 = 2 * m + 8 by omega, gz]; exact E.l5
  · exact ring 1 2 (by omega) (by omega) (by omega)
  · exact ring _ _ (by omega) (by omega) (by omega)
  · rw [gr _ (by omega), gG _ (by omega) (by omega), show 3 * m + 10 - (2 * m + 8 + 1) = m + 1 by omega]
    exact E.l1
  · exact ring _ _ (by omega) (by omega) (by omega)
  · rw [gr 0 (by omega), gG _ (by omega) (by omega), show 3 * m + 10 - (2 * m + 8 + 1) = m + 1 by omega]
    exact E.l2
  · rw [gr 0 (by omega), show 2 * m + 8 + 0 = 2 * m + 8 by omega, gz]; exact E.l4
  -- blocks
  · exact ring _ _ (by omega) (by omega) (by omega)
  · exact ring _ _ (by omega) (by omega) (by omega)
  · rw [gr u (by omega), gG v (by omega) (by omega)]
    have := (E.run ((u - 5) / 2) (by omega)).1
    rw [show 2 * ((u - 5) / 2) + 5 = u by omega, show (u - 5) / 2 = 3 * m + 10 - v by omega] at this
    exact this
  · rw [gr u (by omega), gG v (by omega) (by omega)]
    have := (E.run ((u - 6) / 2) (by omega)).2.1
    rw [show 2 * ((u - 6) / 2) + 6 = u by omega, show (u - 6) / 2 = 3 * m + 10 - v by omega] at this
    exact this
  · rw [gr u (by omega), gG v (by omega) (by omega)]
    have := (E.run ((u - 6) / 2) (by omega)).2.2.2.2
    rw [show 2 * ((u - 6) / 2) + 6 = u by omega, show (u - 6) / 2 + 1 = 3 * m + 10 - v by omega] at this
    exact this
  -- tail
  · exact ring 4 3 (by omega) (by omega) (by omega)
  · rw [gr 4 (by omega), show 2 * m + 8 + (m + 3) = 3 * m + 11 by omega, ga]; exact E.s1fa
  · rw [gr 4 (by omega), gG _ (by omega) (by omega), show 3 * m + 10 - (2 * m + 8 + (m + 2)) = 0 by omega]
    exact E.s1c
  · exact ring 3 2 (by omega) (by omega) (by omega)
  · rw [gr 3 (by omega), show 2 * m + 8 + (m + 4) = 3 * m + 12 by omega, gb]; exact E.tfb
  · rw [gr 3 (by omega), show 2 * m + 8 + (m + 3) = 3 * m + 11 by omega, ga]; exact E.tfa
  · rw [gr 2 (by omega), show 2 * m + 8 + 0 = 2 * m + 8 by omega, gz]; exact E.s0z
  · rw [gr 2 (by omega), show 2 * m + 8 + (m + 4) = 3 * m + 12 by omega, gb]; exact E.s0fb
  · rw [show 2 * m + 8 + (m + 4) = 3 * m + 12 by omega, gb, show 2 * m + 8 + 0 = 2 * m + 8 by omega, gz]
    exact E.fbz
  · rw [show 2 * m + 8 + (m + 4) = 3 * m + 12 by omega, gb, show 2 * m + 8 + (m + 5) = 3 * m + 13 by omega, gh]
    exact Ne.symm E.hfb
  · rw [show 2 * m + 8 + (m + 4) = 3 * m + 12 by omega, gb, show 2 * m + 8 + (m + 3) = 3 * m + 11 by omega, ga]
    exact Ne.symm E.fafb
  -- the Y chain
  · subst h4
    rw [show 2 * m + 8 + (m + 5) = 3 * m + 13 by omega, gh]
    rcases (by omega : u ≤ 3 * m + 10 ∨ u = 3 * m + 11) with hu | rfl
    · rw [gG u (by omega) hu]; exact E.gh (by omega)
    · rw [ga]; exact E.fah
  · rcases (by omega : u = 2 * m + 9 ∨ (2 * m + 10 ≤ u ∧ u ≤ 3 * m + 10) ∨ u = 3 * m + 11) with rfl | hu | rfl
    · rw [gG _ (by omega) (by omega), show v = 2 * m + 8 by omega, gz,
        show 3 * m + 10 - (2 * m + 9) = m + 1 by omega]
      exact Ne.symm E.l3
    · rw [gG u (by omega) (by omega), gG v (by omega) (by omega)]
      have := (E.run (3 * m + 10 - u) (by omega)).2.2.2.1
      rw [show 3 * m + 10 - u + 1 = 3 * m + 10 - v by omega] at this
      exact Ne.symm this
    · rw [ga, gG v (by omega) (by omega), show 3 * m + 10 - v = 0 by omega]
      exact Ne.symm E.cfa
  · rw [show 2 * m + 8 + (m + 5) = 3 * m + 13 by omega, gh, show 2 * m + 8 + 0 = 2 * m + 8 by omega, gz]
    exact E.hz

end Proper

theorem fr_adj_proper {m : ℕ} {φ G : ℕ → Color} {h z fa fb : Color}
    (E : FrExt m φ G h z fa fb) {x y : ℕ} (hxy : AdjF m x y) :
    frG m φ G h z fa fb x ≠ frG m φ G h z fa fb y := by
  rcases adjF_iff.mp hxy with hl | hl
  · exact fr_fl_proper E hl
  · exact Ne.symm (fr_fl_proper E hl)

theorem rot2_getD (m : ℕ) (φ : ℕ → Color) (i : ℕ) (hi : i < 2 * m + 8) :
    (((range (2 * m + 8)).map φ).rotate 2).getD i 0 = φ ((i + 2) % (2 * m + 8)) := by
  rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by simpa using hi), getElem_rotate]; simp

theorem frExt_of_extFr (m : ℕ) {φ : ℕ → Color} (hw : φ (2 * m + 8) = φ 0)
    (hp : ∀ i < 2 * m + 8, φ i ≠ φ (i + 1))
    (he : ExtFr (((range (2 * m + 8)).map φ).rotate 2)) :
    ∃ (G : ℕ → Color) (h z fa fb : Color), FrExt m φ G h z fa fb := by
  obtain ⟨h, fb, z, fa, c, s0, t, s1, u, hwd, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hr⟩ := he
  obtain ⟨G, k, hl, hG0, hst, f1, f2, f3, f4, f5⟩ := sixRun_idx hr
  have hlen : u.length = 2 * m + 5 := by
    have := congrArg length hwd; simp at this; omega
  obtain rfl : k = m + 1 := by omega
  have key : ∀ i, i < 2 * m + 8 → φ ((i + 2) % (2 * m + 8)) = (s0 :: t :: s1 :: u).getD i 0 := by
    intro i hi; rw [← rot2_getD m φ i hi, hwd]
  have e0 : φ 2 = s0 := by have := key 0 (by omega); rwa [Nat.mod_eq_of_lt (by omega)] at this
  have e1 : φ 3 = t := by have := key 1 (by omega); rwa [Nat.mod_eq_of_lt (by omega)] at this
  have e2 : φ 4 = s1 := by have := key 2 (by omega); rwa [Nat.mod_eq_of_lt (by omega)] at this
  have eu : ∀ j, j ≤ 2 * m + 2 → φ (j + 5) = u.getD j 0 := by
    intro j hj
    have := key (j + 3) (by omega)
    rwa [Nat.mod_eq_of_lt (by omega), show j + 3 = (j + 2) + 1 by omega, getD_cons_succ,
      show j + 2 = (j + 1) + 1 by omega, getD_cons_succ, getD_cons_succ] at this
  have eA : φ 0 = u.getD (2 * m + 3) 0 := by
    have := key (2 * m + 6) (by omega)
    rwa [show (2 * m + 6 + 2) % (2 * m + 8) = 0 by simp, show 2 * m + 6 = (2 * m + 3) + 1 + 1 + 1 by omega,
      getD_cons_succ, getD_cons_succ, getD_cons_succ] at this
  have eB : φ 1 = u.getD (2 * m + 4) 0 := by
    have := key (2 * m + 7) (by omega)
    rwa [show (2 * m + 7 + 2) % (2 * m + 8) = 1 by
        rw [show 2 * m + 7 + 2 = 1 + (2 * m + 8) by omega, Nat.add_mod_right]; rfl,
      show 2 * m + 7 = (2 * m + 4) + 1 + 1 + 1 by omega, getD_cons_succ, getD_cons_succ, getD_cons_succ] at this
  refine ⟨G, h, z, fa, fb, ⟨hw, hp, a1, a2, a3, by rw [e0]; exact a4, by rw [e0]; exact a5, by rw [e1]; exact a6,
    a7, a8, by rw [e1]; exact a9, by rw [e2]; exact a10, by rw [hG0]; exact a11, by rw [hG0]; exact a12,
    by rw [e2, hG0]; exact a13, ?_, ?_, ?_, f3, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨b1, b2, b3, b4, b5⟩ := hst i hi
    refine ⟨?_, ?_, b3, b4, ?_⟩
    · rw [show 2 * i + 5 = 2 * i + 5 from rfl, eu (2 * i) (by omega)]; exact b1
    · rw [show 2 * i + 6 = (2 * i + 1) + 5 by omega, eu (2 * i + 1) (by omega)]; exact b2
    · rw [show 2 * i + 6 = (2 * i + 1) + 5 by omega, eu (2 * i + 1) (by omega)]; exact b5
  · rw [show 2 * m + 7 = (2 * m + 2) + 5 by omega, eu _ le_rfl, show 2 * m + 2 = 2 * (m + 1) by omega]; exact f1
  · rw [eA, show 2 * m + 3 = 2 * (m + 1) + 1 by omega]; exact f2
  · rw [eA, show 2 * m + 3 = 2 * (m + 1) + 1 by omega]; exact f4
  · rw [eB, show 2 * m + 4 = 2 * (m + 1) + 2 by omega]; exact f5

/-- **Ring words of Franklin's wheel whose frame-order rotation (by 2) extends into the inner faces
(`ExtFr`) are ring traces of `cpmap (frN m)`**, ring read in `cpring` order. -/
theorem fr_ext_ringTrace (m : ℕ) {φ : ℕ → Color} (hw : φ (2 * m + 8) = φ 0)
    (hp : ∀ i < 2 * m + 8, φ i ≠ φ (i + 1))
    (he : ExtFr (((range (2 * m + 8)).map φ).rotate 2)) :
    (cpmap (frN m)).map.RingTrace (cpmap (frN m)).cpring (trace ((range (2 * m + 8)).map φ)) := by
  have hcfg : ConfigProg (frN m) := frN_isConfig m
  obtain ⟨G, h, z, fa, fb, E⟩ := frExt_of_extFr m hw hp he
  have hN : cprsize (frN m) + cpksize (frN m) = 3 * m + 14 := by
    rw [cprsize_frN, cpksize_frN]; omega
  obtain ⟨k, hk, hkL⟩ := coloring_of_names hcfg (frG m φ G h z fa fb) (by
    intro x y hx hy hxy
    rw [hN] at hx hy
    rw [adjRow_fr, getD_map_range, if_pos hy] at hxy
    exact Ne.symm (fr_adj_proper E (by simpa [AdjF] using hxy)))
  refine ⟨k, hk, ?_⟩
  have hR : (cpmap (frN m)).cpring.length = 2 * m + 8 := by
    rw [size_ring_cpmap, cprsize_frN]
  have hLl := length_L hcfg
  have hmap : (cpmap (frN m)).cpring.map k = (range (2 * m + 8)).map φ := by
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    simp only [length_map, length_range] at h2
    have hi : i < ((cpmap (frN m)).cpring ++ cpker (frN m)).length := by
      rw [hLl, hN]; omega
    have e := hkL i hi
    rw [List.getElem_append_left (by rw [hR]; omega)] at e
    rw [e]
    exact frG_r h2
  rw [hmap]

end FourColor
