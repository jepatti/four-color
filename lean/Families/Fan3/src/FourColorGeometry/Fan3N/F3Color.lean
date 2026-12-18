import FourColorGeometry.Fan3N.F3Legal
import FourColorGeometry.Fan.FaceColor
import FourColorGeometry.Sym.G0FanSound

/-! # Extendable frame words of the n − 3 fan are ring traces, every hub degree `m + 6`

`ExtF` reads the ring in frame order, i.e. rotated by 6: the run letters `u` are rings
`6 .. m + 5`, then `y` = ring `m + 6`, `h_a, h_b, h_c` = rings `0, 1, 2`, `p0, p1, p2` = rings
`3, 4, 5`.  Inner colors: hub `h` at `m + 7`; the run fives `F s` at `m + 11 + s` (`s < m`) and
`F m` (the end five) at `m + 8`; `f0`, `f1` at `m + 9`, `m + 10`. -/

namespace FourColor

open _root_.List Hypermap

theorem fiveRun_idxF {h f f' : Color} {u : List Color} (hr : Sym.FanLink.FiveRun h f u f') :
    ∃ F : ℕ → Color, F 0 = f ∧ F u.length = f' ∧ ∀ i (hi : i < u.length),
      u[i] ≠ F i ∧ F (i + 1) ≠ h ∧ F (i + 1) ≠ F i ∧ F (i + 1) ≠ u[i] := by
  induction hr with
  | nil f => exact ⟨fun _ => f, rfl, rfl, fun i hi => absurd hi (by simp)⟩
  | @cons f f2 f' c u hc hf2h hf2f hf2c _ ih =>
    obtain ⟨F, h0, hl, hF⟩ := ih
    refine ⟨fun i => if i = 0 then f else F (i - 1), by simp, by simp [hl], ?_⟩
    intro i hi
    cases i with
    | zero => simp only [getElem_cons_zero]; refine ⟨hc, ?_, ?_, ?_⟩ <;> simp [*]
    | succ i =>
      simp only [length_cons] at hi
      have := hF i (by omega)
      simpa using this

/-- The color of position `x`. -/
def f3G (m : ℕ) (φ F : ℕ → Color) (h f0 f1 : Color) (x : ℕ) : Color :=
  if x < m + 7 then φ x else if x = m + 7 then h else if x = m + 8 then F m
  else if x = m + 9 then f0 else if x = m + 10 then f1 else F (x - (m + 11))

section Proper
variable {m : ℕ} {φ F : ℕ → Color} {h f0 f1 : Color}

theorem f3G_r {x : ℕ} (hx : x < m + 7) : f3G m φ F h f0 f1 x = φ x := by
  unfold f3G; split_ifs <;> first | rfl | omega
theorem f3G_h : f3G m φ F h f0 f1 (m + 7) = h := by
  unfold f3G; split_ifs <;> first | rfl | omega
theorem f3G_E : f3G m φ F h f0 f1 (m + 8) = F m := by
  unfold f3G; split_ifs <;> first | rfl | omega
theorem f3G_f0 : f3G m φ F h f0 f1 (m + 9) = f0 := by
  unfold f3G; split_ifs <;> first | rfl | omega
theorem f3G_f1 : f3G m φ F h f0 f1 (m + 10) = f1 := by
  unfold f3G; split_ifs <;> first | rfl | omega
theorem f3G_F {x s : ℕ} (h1 : m + 11 ≤ x) (h2 : x = m + 11 + s) : f3G m φ F h f0 f1 x = F s := by
  unfold f3G; split_ifs <;> first | (congr 1; omega) | omega

variable (m φ F h f0 f1) in
/-- The inner-edge conditions of `ExtF`, by position. -/
structure F3Ext : Prop where
  hw : φ (m + 7) = φ 0
  hp : ∀ i < m + 7, φ i ≠ φ (i + 1)
  f2h : F 0 ≠ h
  run : ∀ i < m, φ (i + 6) ≠ F i ∧ F (i + 1) ≠ h ∧ F (i + 1) ≠ F i ∧ F (i + 1) ≠ φ (i + 6)
  y : φ (m + 6) ≠ F m
  haF : φ 0 ≠ F m
  hah : φ 0 ≠ h
  hbh : φ 1 ≠ h
  hch : φ 2 ≠ h
  f0h : f0 ≠ h
  f0c : f0 ≠ φ 2
  p0 : φ 3 ≠ f0
  p1 : φ 4 ≠ f0
  f1h : f1 ≠ h
  f1f0 : f1 ≠ f0
  f1f2 : f1 ≠ F 0
  f1p1 : f1 ≠ φ 4
  p2f1 : φ 5 ≠ f1
  p2f2 : φ 5 ≠ F 0

theorem F3Ext.ring (E : F3Ext m φ F h f0 f1) {u v : ℕ} (hu : u < m + 7) (hv : v < m + 7)
    (huv : v + 1 = u ∨ (u = 0 ∧ v = m + 6)) : φ u ≠ φ v := by
  rcases huv with huv | ⟨rfl, rfl⟩
  · subst huv; exact Ne.symm (E.hp v (by omega))
  · intro hh; exact E.hp (m + 6) (by omega) (by rw [← hh, ← E.hw])

theorem F3Ext.fh (E : F3Ext m φ F h f0 f1) {s : ℕ} (hs : s ≤ m) : F s ≠ h := by
  rcases s with _ | s
  · exact E.f2h
  · exact (E.run s (by omega)).2.1

/-- Every edge `FEP3 u v` gets two distinct colors. -/
theorem f3_fep_proper (hm : 1 ≤ m) (E : F3Ext m φ F h f0 f1) {u v : ℕ} (hl : FEP3 m u v) :
    f3G m φ F h f0 f1 u ≠ f3G m φ F h f0 f1 v := by
  have gh := @f3G_h m φ F h f0 f1
  have gE := @f3G_E m φ F h f0 f1
  have g0 := @f3G_f0 m φ F h f0 f1
  have g1 := @f3G_f1 m φ F h f0 f1
  have gF : ∀ x s, m + 11 ≤ x → x = m + 11 + s → f3G m φ F h f0 f1 x = F s :=
    fun x s h1 h2 => f3G_F h1 h2
  have gr : ∀ x, x < m + 7 → f3G m φ F h f0 f1 x = φ x := fun x hx => f3G_r hx
  unfold FEP3 at hl
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨h1, h2, h3 | h3 | h3⟩ | ⟨rfl, rfl | rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [gr 1 (by omega), gr 0 (by omega)]; exact E.ring (by omega) (by omega) (Or.inl rfl)
  · rw [gr 1 (by omega), gh]; exact E.hbh
  · rw [gr 1 (by omega), gr 2 (by omega)]; exact Ne.symm (E.ring (by omega) (by omega) (Or.inl rfl))
  · rw [gr (m + 6) (by omega), gr (m + 5) (by omega)]; exact E.ring (by omega) (by omega) (Or.inl rfl)
  · rw [gr (m + 6) (by omega), gE]; exact E.y
  · rw [gr (m + 6) (by omega), gr 0 (by omega)]
    exact Ne.symm (E.ring (by omega) (by omega) (Or.inr ⟨rfl, rfl⟩))
  · rw [gr 0 (by omega), gE]; exact E.haF
  · rw [gr 0 (by omega), gh]; exact E.hah
  · rw [gr 3 (by omega), gr 2 (by omega)]; exact E.ring (by omega) (by omega) (Or.inl rfl)
  · rw [gr 3 (by omega), g0]; exact E.p0
  · rw [gr 3 (by omega), gr 4 (by omega)]; exact Ne.symm (E.ring (by omega) (by omega) (Or.inl rfl))
  · rw [gr 2 (by omega), gh]; exact E.hch
  · rw [gr 2 (by omega), g0]; exact Ne.symm E.f0c
  · -- ring u, five at u + m + 5
    rw [gr u (by omega)]
    subst h3
    rcases (by omega : u = 4 ∨ u = 5 ∨ 6 ≤ u) with rfl | rfl | h6
    · rw [show 4 + m + 5 = m + 9 by omega, g0]; exact E.p1
    · rw [show 5 + m + 5 = m + 10 by omega, g1]; exact E.p2f1
    · rw [gF _ (u - 6) (by omega) (by omega)]
      have := (E.run (u - 6) (by omega)).1
      rwa [show u - 6 + 6 = u by omega] at this
  · rw [gr u (by omega)]
    subst h3
    rcases (by omega : u = 4 ∨ 5 ≤ u) with rfl | h5
    · rw [show 4 + m + 6 = m + 10 by omega, g1]; exact Ne.symm E.f1p1
    · rcases (by omega : u = 5 ∨ 6 ≤ u) with rfl | h6
      · rw [gF _ 0 (by omega) (by omega)]; exact E.p2f2
      · rw [gF _ (u - 5) (by omega) (by omega)]
        have := (E.run (u - 6) (by omega)).2.2.2
        rw [show u - 6 + 6 = u by omega, show u - 6 + 1 = u - 5 by omega] at this
        exact Ne.symm this
  · subst h3; rw [gr u (by omega), gr (u + 1) (by omega)]
    exact Ne.symm (E.ring (by omega) (by omega) (Or.inl rfl))
  · rw [gr (m + 5) (by omega), gF _ (m - 1) (by omega) (by omega)]
    have := (E.run (m - 1) (by omega)).1
    rwa [show m - 1 + 6 = m + 5 by omega] at this
  · rw [gr (m + 5) (by omega), gE]
    have := (E.run (m - 1) (by omega)).2.2.2
    rw [show m - 1 + 6 = m + 5 by omega, show m - 1 + 1 = m by omega] at this
    exact Ne.symm this
  · rw [gh]
    rcases (by omega : u = m + 9 ∨ u = m + 10 ∨ m + 11 ≤ u) with rfl | rfl | h3
    · rw [g0]; exact E.f0h
    · rw [g1]; exact E.f1h
    · rw [gF u (u - (m + 11)) h3 (by omega)]; exact E.fh (by omega)
  · rcases (by omega : u = m + 9 ∨ u = m + 10 ∨ m + 11 ≤ u) with rfl | rfl | h3
    · rw [g0, g1]; exact Ne.symm E.f1f0
    · rw [g1, gF _ 0 (by omega) (by omega)]; exact E.f1f2
    · rw [gF u (u - (m + 11)) h3 (by omega), gF (u + 1) (u - (m + 11) + 1) (by omega) (by omega)]
      exact Ne.symm (E.run (u - (m + 11)) (by omega)).2.2.1
  · rw [gF _ (m - 1) (by omega) (by omega), gE]
    have := (E.run (m - 1) (by omega)).2.2.1
    rw [show m - 1 + 1 = m by omega] at this
    exact Ne.symm this
  · rw [gh, gE]; exact Ne.symm (E.fh le_rfl)

end Proper

theorem f3_adj_proper {m : ℕ} (hm : 1 ≤ m) {φ F : ℕ → Color} {h f0 f1 : Color}
    (E : F3Ext m φ F h f0 f1) {x y : ℕ} (hxy : Adj3 m x y) :
    f3G m φ F h f0 f1 x ≠ f3G m φ F h f0 f1 y := by
  rcases adj3_iff_fep.mp hxy with hl | hl
  · exact f3_fep_proper hm E hl
  · exact Ne.symm (f3_fep_proper hm E hl)

/-! ### From the `ExtF` model (frame order) to position conditions -/

theorem rot6_get (m : ℕ) (φ : ℕ → Color) (i : ℕ) (hi : i < m + 7) :
    (((range (m + 7)).map φ).rotate 6)[i]'(by simpa using hi) = φ ((i + 6) % (m + 7)) := by
  rw [getElem_rotate]; simp

theorem f3Ext_of_extF (m : ℕ) {φ : ℕ → Color} (hw : φ (m + 7) = φ 0)
    (hp : ∀ i < m + 7, φ i ≠ φ (i + 1))
    (he : Sym.FanLink.ExtF (((range (m + 7)).map φ).rotate 6)) :
    ∃ (F : ℕ → Color) (h f0 f1 : Color), F3Ext m φ F h f0 f1 := by
  obtain ⟨h, f0, f1, f2, fk, y, ha, hb, hc, p0, p1, p2, u, hwd, a1, hr, a2, a3, a4, a5, a6, a7,
    a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := he
  obtain ⟨F, hF0, hFl, hF⟩ := fiveRun_idxF hr
  have hu : u.length = m := by
    have := congrArg length hwd; simp at this; omega
  have key : ∀ i (hi : i < m + 7), φ ((i + 6) % (m + 7)) =
      (u ++ y :: [ha, hb, hc, p0, p1, p2])[i]'(by simp; omega) := by
    intro i hi
    rw [← rot6_get m φ i hi]
    exact getElem_of_eq hwd _
  have eu : ∀ i (hi : i < m), φ (i + 6) = u[i]'(by omega) := by
    intro i hi
    have := key i (by omega)
    rw [Nat.mod_eq_of_lt (by omega), getElem_append_left] at this
    exact this
  have et : ∀ t (ht : t < 7), φ ((m + t + 6) % (m + 7)) = (y :: [ha, hb, hc, p0, p1, p2])[t] := by
    intro t ht
    rw [key (m + t) (by omega), getElem_append_right (by omega)]
    congr 1; omega
  have e0 : φ (m + 6) = y := by
    have := et 0 (by omega); rwa [Nat.mod_eq_of_lt (by omega)] at this
  have ex : ∀ t (ht : t < 6), φ t = ([ha, hb, hc, p0, p1, p2])[t] := by
    intro t ht
    have := et (t + 1) (by omega)
    rw [show m + (t + 1) + 6 = t + (m + 7) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      at this
    rw [this]; rfl
  have e1 : φ 0 = ha := ex 0 (by omega)
  have e2 : φ 1 = hb := ex 1 (by omega)
  have e3 : φ 2 = hc := ex 2 (by omega)
  have e4 : φ 3 = p0 := ex 3 (by omega)
  have e5 : φ 4 = p1 := ex 4 (by omega)
  have e6 : φ 5 = p2 := ex 5 (by omega)
  have hFk : F m = fk := hu ▸ hFl
  refine ⟨F, h, f0, f1, ⟨hw, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩⟩ <;>
    (try simp only [e0, e1, e2, e3, e4, e5, e6, hF0, hFk]) <;> (try assumption) <;>
    (try exact Ne.symm (by assumption))
  intro i hi
  have := hF i (by omega)
  rw [eu i hi]
  exact this

/-- **Ring words of the n − 3 fan whose frame-order rotation (by 6) extends into the inner
faces (`ExtF`) are ring traces of `cpmap (fan3N (m + 6))`**, ring read in `cpring` order. -/
theorem f3_ext_ringTrace (m : ℕ) (hm : 1 ≤ m) {φ : ℕ → Color} (hw : φ (m + 7) = φ 0)
    (hp : ∀ i < m + 7, φ i ≠ φ (i + 1))
    (he : Sym.FanLink.ExtF (((range (m + 7)).map φ).rotate 6)) :
    (cpmap (fan3N (m + 6))).map.RingTrace (cpmap (fan3N (m + 6))).cpring
      (trace ((range (m + 7)).map φ)) := by
  have hcfg : ConfigProg (fan3N (m + 6)) := fan3N_isConfig (m + 6) (by omega)
  obtain ⟨F, h, f0, f1, E⟩ := f3Ext_of_extF m hw hp he
  have hN : cprsize (fan3N (m + 6)) + cpksize (fan3N (m + 6)) = 2 * m + 11 := by
    rw [cprsize_fan3, cpksize_fan3]; omega
  obtain ⟨k, hk, hkL⟩ := coloring_of_names hcfg (f3G m φ F h f0 f1) (by
    intro x y hx hy hxy
    rw [adjRow_fan3, getD_map_range, if_pos (by omega)] at hxy
    exact Ne.symm (f3_adj_proper hm E (by simpa [Adj3] using hxy)))
  refine ⟨k, hk, ?_⟩
  have hR : (cpmap (fan3N (m + 6))).cpring.length = m + 7 := by
    rw [size_ring_cpmap, cprsize_fan3]
  have hLl := length_L hcfg
  have hmap : (cpmap (fan3N (m + 6))).cpring.map k = (range (m + 7)).map φ := by
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    simp only [length_map, length_range] at h2
    have hi : i < ((cpmap (fan3N (m + 6))).cpring ++ cpker (fan3N (m + 6))).length := by
      rw [hLl, hN]; omega
    have e := hkL i hi
    rw [List.getElem_append_left (by rw [hR]; omega)] at e
    rw [e]
    exact f3G_r h2
  rw [hmap]

end FourColor

