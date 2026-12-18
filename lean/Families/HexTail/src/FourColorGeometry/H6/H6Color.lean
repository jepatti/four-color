import FourColorGeometry.H6.H6Nbr
import FourColorGeometry.Fan.FaceColor
import FourColorGeometry.Sym.G0H6Sound

/-! # Extendable frame words of H6 are ring traces of `cpmap (h6Prog (j + 2))`

Lean positions (hub degree `j + 9`, `R = j + 11`): ring `0 .. j + 10`; run fives `k_s = R + s`
(`s ≤ j + 1`); `c1 = 2j + 13`; hub `2j + 14`; `c3 = 2j + 15`; `q0 .. q3 = 2j + 16 .. 2j + 19`.
The `Ext6` model reads the ring in frame order, i.e. rotated by 10:  the run letters `u` are rings
`10 .. j + 10, 0`, then `y` = ring 1 and `p0 .. p7` = rings `2 .. 9`.  Inner colors:
`F i` at position `2j + 13 - i` (so `F 0 = c1`, `F (j + 2) = k_0`), `h` hub, `e` at `c3`,
`b, a, d, c` at `q0, q1, q2, q3`. -/

namespace FourColor

open _root_.List Hypermap

theorem fiveRun_idx6 {h f f' : Color} {u : List Color} (hr : Sym.H6Link.FiveRun h f u f') :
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

/-- The color of Lean position `x`. -/
def h6G (j : ℕ) (φ F : ℕ → Color) (h a b c d e : Color) (x : ℕ) : Color :=
  if x < j + 11 then φ x else if x ≤ 2 * j + 13 then F (2 * j + 13 - x)
  else if x = 2 * j + 14 then h else if x = 2 * j + 15 then e else if x = 2 * j + 16 then b
  else if x = 2 * j + 17 then a else if x = 2 * j + 18 then d else c

section Proper
variable {j : ℕ} {φ F : ℕ → Color} {h a b c d e : Color}

theorem h6G_r {x : ℕ} (hx : x < j + 11) : h6G j φ F h a b c d e x = φ x := by
  unfold h6G; split_ifs <;> first | rfl | omega
theorem h6G_F {x m : ℕ} (h1 : j + 11 ≤ x) (h2 : x + m = 2 * j + 13) :
    h6G j φ F h a b c d e x = F m := by
  unfold h6G; split_ifs <;> first | (congr 1; omega) | omega
theorem h6G_h : h6G j φ F h a b c d e (2 * j + 14) = h := by
  unfold h6G; split_ifs <;> first | rfl | omega
theorem h6G_e : h6G j φ F h a b c d e (2 * j + 15) = e := by
  unfold h6G; split_ifs <;> first | rfl | omega
theorem h6G_b : h6G j φ F h a b c d e (2 * j + 16) = b := by
  unfold h6G; split_ifs <;> first | rfl | omega
theorem h6G_a : h6G j φ F h a b c d e (2 * j + 17) = a := by
  unfold h6G; split_ifs <;> first | rfl | omega
theorem h6G_d : h6G j φ F h a b c d e (2 * j + 18) = d := by
  unfold h6G; split_ifs <;> first | rfl | omega
theorem h6G_c : h6G j φ F h a b c d e (2 * j + 19) = c := by
  unfold h6G; split_ifs <;> first | rfl | omega

variable (j φ F h a b c d e) in
/-- The inner-edge conditions of `Ext6`, by Lean position. -/
structure H6Ext : Prop where
  hw : φ (j + 11) = φ 0
  hp : ∀ i < j + 11, φ i ≠ φ (i + 1)
  f0h : F 0 ≠ h
  run : ∀ i < j + 2, φ ((i + 10) % (j + 11)) ≠ F i ∧ F (i + 1) ≠ h ∧ F (i + 1) ≠ F i ∧
    F (i + 1) ≠ φ ((i + 10) % (j + 11))
  y : φ 1 ≠ F (j + 2)
  p0f : φ 2 ≠ F (j + 2)
  p0h : φ 2 ≠ h
  p1h : φ 3 ≠ h
  p2h : φ 4 ≠ h
  bh : b ≠ h
  p2b : φ 4 ≠ b
  p3b : φ 5 ≠ b
  p4b : φ 6 ≠ b
  cb : c ≠ b
  p4c : φ 6 ≠ c
  p5c : φ 7 ≠ c
  p6c : φ 8 ≠ c
  dc : d ≠ c
  p6d : φ 8 ≠ d
  p7d : φ 9 ≠ d
  p7f : φ 9 ≠ F 0
  ed : e ≠ d
  eh : e ≠ h
  ef : e ≠ F 0
  p7e : φ 9 ≠ e
  ah : a ≠ h
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ae : a ≠ e

theorem H6Ext.runR (E : H6Ext j φ F h a b c d e) {i : ℕ} (hi : i < j + 1) :
    φ (i + 10) ≠ F i ∧ F (i + 1) ≠ h ∧ F (i + 1) ≠ F i ∧ F (i + 1) ≠ φ (i + 10) := by
  have := E.run i (by omega)
  rwa [Nat.mod_eq_of_lt (by omega)] at this

theorem H6Ext.run0 (E : H6Ext j φ F h a b c d e) :
    φ 0 ≠ F (j + 1) ∧ F (j + 2) ≠ h ∧ F (j + 2) ≠ F (j + 1) ∧ F (j + 2) ≠ φ 0 := by
  have := E.run (j + 1) (by omega)
  rwa [show j + 1 + 10 = j + 11 by omega, Nat.mod_self] at this

theorem H6Ext.fh (E : H6Ext j φ F h a b c d e) {m : ℕ} (hm : m ≤ j + 2) : F m ≠ h := by
  rcases m with _ | m
  · exact E.f0h
  · exact (E.run m (by omega)).2.1

theorem H6Ext.ff (E : H6Ext j φ F h a b c d e) {m : ℕ} (hm : m < j + 2) : F (m + 1) ≠ F m :=
  (E.run m hm).2.2.1

theorem H6Ext.ring (E : H6Ext j φ F h a b c d e) {u v : ℕ} (hu : u < j + 11) (hv : v < j + 11)
    (huv : v + 1 = u ∨ (u = 0 ∧ v = j + 10)) : φ u ≠ φ v := by
  rcases huv with huv | ⟨rfl, rfl⟩
  · subst huv; exact Ne.symm (E.hp v (by omega))
  · intro hh; exact E.hp (j + 10) (by omega) (by rw [← hh, ← E.hw])

/-- Every linear edge `FEL6 u v` gets two distinct colors. -/
theorem h6_fel_proper (E : H6Ext j φ F h a b c d e) {u v : ℕ} (hl : FEL6 j u v) :
    h6G j φ F h a b c d e u ≠ h6G j φ F h a b c d e v := by
  have gh := @h6G_h j φ F h a b c d e
  have ge := @h6G_e j φ F h a b c d e
  have gb := @h6G_b j φ F h a b c d e
  have ga := @h6G_a j φ F h a b c d e
  have gd := @h6G_d j φ F h a b c d e
  have gc := @h6G_c j φ F h a b c d e
  have gF : ∀ x m, j + 11 ≤ x → x + m = 2 * j + 13 → h6G j φ F h a b c d e x = F m :=
    fun x m h1 h2 => h6G_F h1 h2
  have gr : ∀ x, x < j + 11 → h6G j φ F h a b c d e x = φ x := fun x hx => h6G_r hx
  unfold FEL6 at hl
  rcases hl with hl | ⟨h1, h2, h3⟩ | hl | (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | hl | hl
  · simp only [mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [gr 1 (by omega), gr 0 (by omega)]; exact E.ring (by omega) (by omega) (Or.inl rfl)
    · rw [gr 1 (by omega), gF (j + 11) (j + 2) le_rfl (by omega)]; exact E.y
    · rw [gr 1 (by omega), gr 2 (by omega)]; exact Ne.symm (E.ring (by omega) (by omega) (Or.inl rfl))
    · rw [gr 0 (by omega), gr (j + 10) (by omega)]
      exact E.ring (by omega) (by omega) (Or.inr ⟨rfl, rfl⟩)
    · rw [gr 0 (by omega), gF (j + 12) (j + 1) (by omega) (by omega)]; exact E.run0.1
    · rw [gr 0 (by omega), gF (j + 11) (j + 2) le_rfl (by omega)]; exact Ne.symm E.run0.2.2.2
  · rw [gr u (by omega)]
    rcases h3 with h3 | h3 | h3
    · rw [gr v (by omega)]; exact E.ring (by omega) (by omega) (Or.inl h3)
    · rw [gF v (u - 10) (by omega) (by omega)]
      have := (E.runR (i := u - 10) (by omega)).1
      rwa [show u - 10 + 10 = u by omega] at this
    · rw [gF v (u - 10 + 1) (by omega) (by omega)]
      have := (E.runR (i := u - 10) (by omega)).2.2.2
      rw [show u - 10 + 10 = u by omega] at this
      exact Ne.symm this
  · simp only [h6MidE, mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [gr 10 (by omega), gr 9 (by omega)]; exact E.ring (by omega) (by omega) (Or.inl rfl)
    · rw [gr 10 (by omega), gF (2 * j + 13) 0 (by omega) (by omega)]
      simpa using (E.runR (i := 0) (by omega)).1
    · rw [gr 10 (by omega), gF (2 * j + 12) 1 (by omega) (by omega)]
      simpa using Ne.symm (E.runR (i := 0) (by omega)).2.2.2
    · rw [gF (2 * j + 12) 1 (by omega) (by omega), gF (2 * j + 13) 0 (by omega) (by omega)]
      exact E.ff (m := 0) (by omega)
    · rw [gF (2 * j + 12) 1 (by omega) (by omega), gh]; exact E.fh (by omega)
    · rw [gF (2 * j + 12) 1 (by omega) (by omega), gF (2 * j + 11) 2 (by omega) (by omega)]
      exact Ne.symm (E.ff (m := 1) (by omega))
    · rw [gF (2 * j + 13) 0 (by omega) (by omega), gr 9 (by omega)]; exact Ne.symm E.p7f
    · rw [gF (2 * j + 13) 0 (by omega) (by omega), ge]; exact Ne.symm E.ef
    · rw [gF (2 * j + 13) 0 (by omega) (by omega), gh]; exact E.f0h
  · subst h3; rw [gF u (2 * j + 13 - u) h1 (by omega), gh]; exact E.fh (by omega)
  · subst h1 h2
    rw [gF (j + 11) (j + 2) le_rfl (by omega), gr 2 (by omega)]; exact Ne.symm E.p0f
  · rw [gF u (2 * j + 13 - u) (by omega) (by omega), gF v (2 * j + 13 - u + 1) (by omega) (by omega)]
    exact Ne.symm (E.ff (by omega))
  · simp only [mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [gr 2 (by omega), gh]; exact E.p0h
    · rw [gr 2 (by omega), gr 3 (by omega)]; exact Ne.symm (E.ring (by omega) (by omega) (Or.inl rfl))
    · rw [gr 3 (by omega), gh]; exact E.p1h
    · rw [gr 3 (by omega), gr 4 (by omega)]; exact Ne.symm (E.ring (by omega) (by omega) (Or.inl rfl))
  · have r : ∀ x, 4 ≤ x → x ≤ 9 → h6G j φ F h a b c d e x = φ x := fun x h1 h2 => gr x (by omega)
    have r4 := r 4 (by omega) (by omega); have r5 := r 5 (by omega) (by omega)
    have r6 := r 6 (by omega) (by omega); have r7 := r 7 (by omega) (by omega)
    have r8 := r 8 (by omega) (by omega); have r9 := r 9 (by omega) (by omega)
    have pr : ∀ x, 4 ≤ x → x ≤ 8 → φ x ≠ φ (x + 1) := fun x h1 h2 => E.hp x (by omega)
    simp only [h6TailE, mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [r4, r5, r6, r7, r8, r9, gh, ge, gb, ga, gd, gc]
    · exact E.p2h
    · exact E.p2b
    · exact pr 4 (by omega) (by omega)
    · exact Ne.symm E.eh
    · exact Ne.symm E.ah
    · exact Ne.symm E.bh
    · exact Ne.symm E.p7e
    · exact E.ed
    · exact Ne.symm E.ae
    · exact E.ad
    · exact E.ac
    · exact E.ab
    · exact E.p3b
    · exact pr 5 (by omega) (by omega)
    · exact Ne.symm E.cb
    · exact Ne.symm E.p4b
    · exact E.p4c
    · exact pr 6 (by omega) (by omega)
    · exact E.p5c
    · exact pr 7 (by omega) (by omega)
    · exact Ne.symm E.dc
    · exact Ne.symm E.p6c
    · exact Ne.symm E.p7d
    · exact Ne.symm E.p6d
    · exact Ne.symm (pr 8 (by omega) (by omega))

end Proper


theorem h6_adj_proper {j : ℕ} {φ F : ℕ → Color} {h a b c d e : Color} (E : H6Ext j φ F h a b c d e)
    {x y : ℕ} (hxy : Adj6 j x y) : h6G j φ F h a b c d e x ≠ h6G j φ F h a b c d e y := by
  rcases adj6_lin.mp hxy with hl | hl
  · exact h6_fel_proper E hl
  · exact Ne.symm (h6_fel_proper E hl)

/-! ### From the `Ext6` model (frame order) to position conditions -/

theorem rot10_get (j : ℕ) (φ : ℕ → Color) (i : ℕ) (hi : i < j + 11) :
    (((range (j + 11)).map φ).rotate 10)[i]'(by simpa using hi) = φ ((i + 10) % (j + 11)) := by
  rw [getElem_rotate]; simp

theorem h6Ext_of_ext6 (j : ℕ) {φ : ℕ → Color} (hw : φ (j + 11) = φ 0)
    (hp : ∀ i < j + 11, φ i ≠ φ (i + 1))
    (he : Sym.H6Link.Ext6 (((range (j + 11)).map φ).rotate 10)) :
    ∃ (F : ℕ → Color) (h a b c d e : Color), H6Ext j φ F h a b c d e := by
  obtain ⟨h, a, b, c, d, e, f0, fk, y, p0, p1, p2, p3, p4, p5, p6, p7, u, hwd, a1, hr, a2, a3, a4,
    a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    a25, a26, a27⟩ := he
  obtain ⟨F, hF0, hFl, hF⟩ := fiveRun_idx6 hr
  have hu : u.length = j + 2 := by
    have := congrArg length hwd; simp at this; omega
  have key : ∀ i (hi : i < j + 11), φ ((i + 10) % (j + 11)) =
      (u ++ y :: [p0, p1, p2, p3, p4, p5, p6, p7])[i]'(by simp; omega) := by
    intro i hi
    rw [← rot10_get j φ i hi]
    exact getElem_of_eq hwd _
  have eu : ∀ i (hi : i < j + 2), φ ((i + 10) % (j + 11)) = u[i]'(by omega) := by
    intro i hi
    rw [key i (by omega), getElem_append_left]
  have et : ∀ m (hm : m < 9), φ (m + 1) = (y :: [p0, p1, p2, p3, p4, p5, p6, p7])[m] := by
    intro m hm
    have := key (j + 2 + m) (by omega)
    rw [show j + 2 + m + 10 = (m + 1) + (j + 11) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at this
    rw [this, getElem_append_right (by omega)]
    congr 1; omega
  have e1 : φ 1 = y := et 0 (by omega)
  have e2 : φ 2 = p0 := et 1 (by omega)
  have e3 : φ 3 = p1 := et 2 (by omega)
  have e4 : φ 4 = p2 := et 3 (by omega)
  have e5 : φ 5 = p3 := et 4 (by omega)
  have e6 : φ 6 = p4 := et 5 (by omega)
  have e7 : φ 7 = p5 := et 6 (by omega)
  have e8 : φ 8 = p6 := et 7 (by omega)
  have e9 : φ 9 = p7 := et 8 (by omega)
  have hFk : F (j + 2) = fk := hu ▸ hFl
  refine ⟨F, h, a, b, c, d, e, ⟨hw, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (try simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, hF0, hFk]) <;> (try assumption)
  intro i hi
  have := hF i (by omega)
  rw [eu i hi]
  exact this

/-! ### Extendable frame words are ring traces of `cpmap (h6Prog (j + 2))` -/

/-- **Ring words of H6 whose frame-order rotation (by 10) extends into the inner vertices (`Ext6`)
are ring traces of the configuration map `cpmap (h6Prog (j + 2))`**, hub degree `j + 9`, ring read in
`cpring` order. -/
theorem h6_ext_ringTrace (j : ℕ) {φ : ℕ → Color} (hw : φ (j + 11) = φ 0)
    (hp : ∀ i < j + 11, φ i ≠ φ (i + 1))
    (he : Sym.H6Link.Ext6 (((range (j + 11)).map φ).rotate 10)) :
    (cpmap (h6Prog (j + 2))).map.RingTrace (cpmap (h6Prog (j + 2))).cpring
      (trace ((range (j + 11)).map φ)) := by
  have hcfg : ConfigProg (h6Prog (j + 2)) := h6Prog_isConfig (j + 2)
  obtain ⟨F, h, a, b, c, d, e, E⟩ := h6Ext_of_ext6 j hw hp he
  have hN : cprsize (h6Prog (j + 2)) + cpksize (h6Prog (j + 2)) = 2 * j + 20 := by
    rw [cprsize_h6, cpksize_h6]; omega
  obtain ⟨k, hk, hkL⟩ := coloring_of_names hcfg (h6G j φ F h a b c d e) (by
    intro x y hx hy hxy
    rw [adjRow_h6, getD_map_range, if_pos (by omega)] at hxy
    exact Ne.symm (h6_adj_proper E (by simpa [Adj6] using hxy)))
  refine ⟨k, hk, ?_⟩
  have hR : (cpmap (h6Prog (j + 2))).cpring.length = j + 11 := by
    rw [size_ring_cpmap, cprsize_h6]
  have hLl := length_L hcfg
  have hmap : (cpmap (h6Prog (j + 2))).cpring.map k = (range (j + 11)).map φ := by
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    simp only [length_map, length_range] at h2
    have hi : i < ((cpmap (h6Prog (j + 2))).cpring ++ cpker (h6Prog (j + 2))).length := by
      rw [hLl, hN]; omega
    have e := hkL i hi
    rw [List.getElem_append_left (by rw [hR]; omega)] at e
    rw [e]
    exact h6G_r h2
  rw [hmap]

end FourColor

