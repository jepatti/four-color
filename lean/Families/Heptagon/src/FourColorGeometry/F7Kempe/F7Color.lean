import FourColorGeometry.F7Kempe.F7Rows
import F7Link.G0Sound

/-! # Extendable ring words of F7 are ring traces of `cpmap (f7Prog j)`

Positions (`R = j + 11`): ring `0 .. R - 1` = the `Ext` word `p₀ p₁ u q t₀ … t₅`; kernel `f₁ = R`,
`f₂ = R + 1`, hub `R + 2`, `f_i = R + i` (`3 ≤ i ≤ j + 3`), `g = 2j + 15`, `v1 = 2j + 16`, `S = 2j + 17`,
`v4 = 2j + 18`.  The run fives `f_{i+1}` are `F i` (`F` indexed from the `FiveRun`). -/

namespace FourColor

open _root_.List Hypermap

/-! ### The run of fives, indexed -/

theorem fiveRun_idx {h f f' : Color} {u : List Color} (hr : Sym.F7Link.FiveRun h f u f') :
    ∃ F : ℕ → Color, F 0 = f ∧ F u.length = f' ∧ ∀ i (hi : i < u.length),
      u[i] ≠ F i ∧ F (i + 1) ≠ h ∧ F (i + 1) ≠ F i ∧ F (i + 1) ≠ u[i] := by
  induction hr with
  | nil f => exact ⟨fun _ => f, rfl, rfl, fun i hi => absurd hi (by simp)⟩
  | @cons f f2 f' c u hc hf2h hf2f hf2c _ ih =>
    obtain ⟨F, h0, hl, hF⟩ := ih
    refine ⟨fun i => if i = 0 then f else F (i - 1), by simp, by simp [hl], ?_⟩
    intro i hi
    cases i with
    | zero => simp only [if_pos rfl, getElem_cons_zero]; refine ⟨hc, ?_, ?_, ?_⟩ <;> simp [h0, *]
    | succ i =>
      simp only [length_cons] at hi
      have := hF i (by omega)
      simpa using this

/-! ### The face coloring -/

/-- The color of position `x`, from ring colors `φ`, fives `F`, hub `hc`, and `g v1 S v4`. -/
def f7G (j : ℕ) (φ F : ℕ → Color) (hc gc v1 s v4 : Color) (x : ℕ) : Color :=
  if x < j + 11 then φ x else if x = j + 11 then F 0 else if x = j + 12 then F 1
  else if x = j + 13 then hc else if x ≤ 2 * j + 14 then F (x - (j + 12))
  else if x = 2 * j + 15 then gc else if x = 2 * j + 16 then v1 else if x = 2 * j + 17 then s else v4

section Proper
variable (j : ℕ) (φ F : ℕ → Color) (hc gc v1 s v4 : Color)

theorem f7G_r {x : ℕ} (hx : x < j + 11) : f7G j φ F hc gc v1 s v4 x = φ x := by
  unfold f7G; split_ifs <;> first | rfl | omega
theorem f7G_f1 : f7G j φ F hc gc v1 s v4 (j + 11) = F 0 := by
  unfold f7G; split_ifs <;> first | rfl | omega
theorem f7G_f2 : f7G j φ F hc gc v1 s v4 (j + 12) = F 1 := by
  unfold f7G; split_ifs <;> first | rfl | omega
theorem f7G_h : f7G j φ F hc gc v1 s v4 (j + 13) = hc := by
  unfold f7G; split_ifs <;> first | rfl | omega
theorem f7G_F {x : ℕ} (h1 : j + 14 ≤ x) (h2 : x ≤ 2 * j + 14) :
    f7G j φ F hc gc v1 s v4 x = F (x - (j + 12)) := by
  unfold f7G; split_ifs <;> first | rfl | omega
theorem f7G_g : f7G j φ F hc gc v1 s v4 (2 * j + 15) = gc := by
  unfold f7G; split_ifs <;> first | rfl | omega
theorem f7G_v1 : f7G j φ F hc gc v1 s v4 (2 * j + 16) = v1 := by
  unfold f7G; split_ifs <;> first | rfl | omega
theorem f7G_s : f7G j φ F hc gc v1 s v4 (2 * j + 17) = s := by
  unfold f7G; split_ifs <;> first | rfl | omega
theorem f7G_v4 : f7G j φ F hc gc v1 s v4 (2 * j + 18) = v4 := by
  unfold f7G; split_ifs <;> first | rfl | omega

/-- The inner-edge conditions of `Ext`, by position. -/
structure F7Ext : Prop where
  hw : φ (j + 11) = φ 0
  hp : ∀ i < j + 11, φ i ≠ φ (i + 1)
  h0 : hc ≠ φ 0
  f0 : F 0 ≠ φ 0
  f0h : F 0 ≠ hc
  p1 : φ 1 ≠ F 0
  run : ∀ i < j + 2, φ (i + 2) ≠ F i ∧ F (i + 1) ≠ hc ∧ F (i + 1) ≠ F i ∧ F (i + 1) ≠ φ (i + 2)
  q : φ (j + 4) ≠ F (j + 2)
  g1 : gc ≠ hc
  g2 : gc ≠ F (j + 2)
  g3 : gc ≠ φ (j + 4)
  v11 : v1 ≠ gc
  v12 : v1 ≠ φ (j + 4)
  s1 : s ≠ hc
  s2 : s ≠ gc
  s3 : s ≠ v1
  t0 : φ (j + 5) ≠ v1
  v41 : v4 ≠ v1
  v42 : v4 ≠ s
  v43 : v4 ≠ φ (j + 5)
  t1 : φ (j + 6) ≠ v4
  t2 : φ (j + 7) ≠ s
  t2' : φ (j + 7) ≠ v4
  t3 : φ (j + 8) ≠ s
  t4 : φ (j + 9) ≠ hc
  t4' : φ (j + 9) ≠ s
  t5 : φ (j + 10) ≠ hc

variable {j φ F hc gc v1 s v4}

theorem blkE_tail_proper (E : F7Ext j φ F hc gc v1 s v4) {a c d : ℕ}
    (ha : f7G j φ F hc gc v1 s v4 a = F (j + 1)) (hcj : c = j + 3) (hd : d = 2 * j + 14) :
    ∀ e ∈ blkE (j + 13) a c d 0, f7G j φ F hc gc v1 s v4 e.1 ≠ f7G j φ F hc gc v1 s v4 e.2 := by
  subst hcj hd
  have r : ∀ m, m ≤ 7 → f7G j φ F hc gc v1 s v4 (j + 3 + m) = φ (j + 3 + m) :=
    fun m hm => f7G_r _ _ _ _ _ _ _ _ (by omega)
  have r0 := r 0 (by omega); have r1 := r 1 (by omega); have r2 := r 2 (by omega)
  have r3 := r 3 (by omega); have r4 := r 4 (by omega); have r5 := r 5 (by omega)
  have r6 := r 6 (by omega); have r7 := r 7 (by omega)
  simp only [add_zero] at r0
  have z0 : f7G j φ F hc gc v1 s v4 0 = φ 0 := f7G_r _ _ _ _ _ _ _ _ (by omega)
  have hh := f7G_h j φ F hc gc v1 s v4
  have d0 : f7G j φ F hc gc v1 s v4 (2 * j + 14) = F (j + 2) := by
    rw [f7G_F _ _ _ _ _ _ _ _ (by omega) le_rfl]; congr 1; omega
  have d1 := f7G_g j φ F hc gc v1 s v4
  have d2 := f7G_v1 j φ F hc gc v1 s v4
  have d3 := f7G_s j φ F hc gc v1 s v4
  have d4 := f7G_v4 j φ F hc gc v1 s v4
  rw [show 2 * j + 15 = 2 * j + 14 + 1 by omega] at d1
  rw [show 2 * j + 16 = 2 * j + 14 + 2 by omega] at d2
  rw [show 2 * j + 17 = 2 * j + 14 + 3 by omega] at d3
  rw [show 2 * j + 18 = 2 * j + 14 + 4 by omega] at d4
  have hw' : φ (j + 3 + 7 + 1) = φ 0 := E.hw
  have pr : ∀ m, m < 7 → φ (j + 3 + m) ≠ φ (j + 3 + m + 1) := fun m hm => E.hp _ (by omega)
  have run1 := E.run (j + 1) (by omega)
  have run0 := E.run j (by omega)
  intro e he
  simp only [blkE, mem_cons, not_mem_nil, or_false] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
    simp only [r0, r1, r2, r3, r4, r5, r6, r7, z0, hh, d0, d1, d2, d3, d4, ha]
  · exact run1.1
  · exact Ne.symm run1.2.2.2
  · exact pr 0 (by omega)
  · exact run0.2.1
  · exact Ne.symm run1.2.2.1
  · intro h; exact E.hp (j + 3 + 7) (by omega) (by rw [hw', h])
  · exact Ne.symm E.h0
  · exact run1.2.1
  · exact Ne.symm E.g2
  · exact Ne.symm E.q
  · exact Ne.symm E.g3
  · exact Ne.symm E.v12
  · exact pr 1 (by omega)
  · exact E.g1
  · exact Ne.symm E.s2
  · exact Ne.symm E.v11
  · exact Ne.symm E.s3
  · exact Ne.symm E.v41
  · exact Ne.symm E.t0
  · exact Ne.symm E.v43
  · exact pr 2 (by omega)
  · exact E.t1
  · exact pr 3 (by omega)
  · exact E.v42
  · exact Ne.symm E.t2'
  · exact E.t2
  · exact pr 4 (by omega)
  · exact E.t3
  · exact pr 5 (by omega)
  · exact E.s1
  · exact Ne.symm E.t4'
  · exact Ne.symm E.t5
  · exact Ne.symm E.t4
  · exact Ne.symm (pr 6 (by omega))

theorem blkE_proper (E : F7Ext j φ F hc gc v1 s v4) : ∀ i t a, t + i = j →
    f7G j φ F hc gc v1 s v4 a = F (t + 1) →
    ∀ e ∈ blkE (j + 13) a (3 + t) (j + 14 + t) i,
      f7G j φ F hc gc v1 s v4 e.1 ≠ f7G j φ F hc gc v1 s v4 e.2 := by
  intro i
  induction i with
  | zero =>
    intro t a ht ha
    obtain rfl : t = j := by omega
    exact blkE_tail_proper E ha (by omega) (by omega)
  | succ i ih =>
    intro t a ht ha e he
    simp only [blkE, mem_cons] at he
    have run1 := E.run (t + 1) (by omega)
    have r0 : f7G j φ F hc gc v1 s v4 (3 + t) = φ (3 + t) := f7G_r _ _ _ _ _ _ _ _ (by omega)
    have r1 : f7G j φ F hc gc v1 s v4 (3 + t + 1) = φ (3 + t + 1) := f7G_r _ _ _ _ _ _ _ _ (by omega)
    have dd : f7G j φ F hc gc v1 s v4 (j + 14 + t) = F (t + 1 + 1) := by
      rw [f7G_F _ _ _ _ _ _ _ _ (by omega) (by omega)]; congr 1; omega
    have hh := f7G_h j φ F hc gc v1 s v4
    rcases he with h | h | h | h | h | he
    · subst h; simp only [r0, ha]; convert run1.1 using 2; omega
    · subst h; simp only [r0, dd]; convert Ne.symm run1.2.2.2 using 2; omega
    · subst h; simp only [r0, r1]; exact E.hp _ (by omega)
    · subst h; simp only [ha, hh]; exact (E.run t (by omega)).2.1
    · subst h; simp only [ha, dd]; exact Ne.symm run1.2.2.1
    · have := ih (t + 1) (j + 14 + t) (by omega) dd
      rw [show 3 + (t + 1) = 3 + t + 1 by omega, show j + 14 + (t + 1) = j + 14 + t + 1 by omega] at this
      exact this e he

theorem f7E_proper (E : F7Ext j φ F hc gc v1 s v4) :
    ∀ e ∈ f7EM j, f7G j φ F hc gc v1 s v4 e.1 ≠ f7G j φ F hc gc v1 s v4 e.2 := by
  intro e he
  simp only [f7EM, f7HeadE, mem_append, mem_cons, not_mem_nil, or_false] at he
  have g0 : f7G j φ F hc gc v1 s v4 0 = φ 0 := f7G_r _ _ _ _ _ _ _ _ (by omega)
  have g1 : f7G j φ F hc gc v1 s v4 1 = φ 1 := f7G_r _ _ _ _ _ _ _ _ (by omega)
  have g2 : f7G j φ F hc gc v1 s v4 2 = φ 2 := f7G_r _ _ _ _ _ _ _ _ (by omega)
  have g3 : f7G j φ F hc gc v1 s v4 3 = φ 3 := f7G_r _ _ _ _ _ _ _ _ (by omega)
  have gf1 := f7G_f1 j φ F hc gc v1 s v4
  have gf2 := f7G_f2 j φ F hc gc v1 s v4
  have gh := f7G_h j φ F hc gc v1 s v4
  have run0 := E.run 0 (by omega)
  rcases he with (h|h|h|h|h|h|h|h|h) | he
  all_goals try (subst h; simp only [g0, g1, g2, g3, gf1, gf2, gh])
  · exact Ne.symm (E.hp 0 (by omega))
  · exact E.p1
  · exact E.hp 1 (by omega)
  · exact run0.1
  · exact Ne.symm run0.2.2.2
  · exact E.hp 2 (by omega)
  · exact E.f0
  · exact E.f0h
  · exact Ne.symm run0.2.2.1
  · have := blkE_proper E j 0 (j + 12) (by omega) gf2
    simpa using this e he

end Proper

/-! ### From the `Ext` model to position conditions -/

theorem f7Ext_of_ext (j : ℕ) {φ : ℕ → Color} (hw : φ (j + 11) = φ 0)
    (hp : ∀ i < j + 11, φ i ≠ φ (i + 1)) (he : Sym.F7Link.Ext ((range (j + 11)).map φ)) :
    ∃ (F : ℕ → Color) (hc gc v1 s v4 : Color), F7Ext j φ F hc gc v1 s v4 := by
  obtain ⟨p0, p1, q, t0, t1, t2, t3, t4, t5, hc, f1, fk, gc, v1, s, v4, u, hwd, a1, a2, a3, a4, hr,
    a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩ := he
  obtain ⟨F, hF0, hFl, hF⟩ := fiveRun_idx hr
  have hu : u.length = j + 2 := by
    have := congrArg length hwd; simp at this; omega
  have key : ∀ i (hi : i < j + 11), φ i =
      (p0 :: p1 :: u ++ q :: [t0, t1, t2, t3, t4, t5])[i]'(by rw [← hwd]; simpa using hi) := by
    intro i hi
    have := getElem_of_eq hwd (i := i) (by simpa using hi)
    simpa using this
  have e0 : φ 0 = p0 := by simpa using key 0 (by omega)
  have e1 : φ 1 = p1 := by simpa using key 1 (by omega)
  have eu : ∀ i (hi : i < j + 2), φ (i + 2) = u[i]'(by omega) := by
    intro i hi
    rw [key (i + 2) (by omega), getElem_append_left (by simp; omega)]
    simp
  have et : ∀ m (hm : m < 7), φ (j + 4 + m) = (q :: [t0, t1, t2, t3, t4, t5])[m] := by
    intro m hm
    rw [key (j + 4 + m) (by omega), getElem_append_right (by simp; omega)]
    congr 1; simp [hu]
  have eq : φ (j + 4) = q := et 0 (by omega)
  have e5 : φ (j + 5) = t0 := et 1 (by omega)
  have e6 : φ (j + 6) = t1 := et 2 (by omega)
  have e7 : φ (j + 7) = t2 := et 3 (by omega)
  have e8 : φ (j + 8) = t3 := et 4 (by omega)
  have e9 : φ (j + 9) = t4 := et 5 (by omega)
  have e10 : φ (j + 10) = t5 := et 6 (by omega)
  have hFk : F (j + 2) = fk := hu ▸ hFl
  refine ⟨F, hc, gc, v1, s, v4, ⟨hw, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (try simp only [e0, e1, eq, e5, e6, e7, e8, e9, e10, hF0, hFk]) <;> (try assumption)
  intro i hi
  have := hF i (by omega)
  rw [eu i hi]
  exact this

/-! ### Extendable ring words are ring traces of `cpmap (f7Prog j)` -/

/-- **Ring words of F7 that extend into the inner vertices (`Ext`) are ring traces of the
configuration map `cpmap (f7Prog j)`**, hub degree `j + 8`, ring read in `cpring` order. -/
theorem f7_ext_ringTrace (j : ℕ) {φ : ℕ → Color} (hw : φ (j + 11) = φ 0)
    (hp : ∀ i < j + 11, φ i ≠ φ (i + 1)) (he : Sym.F7Link.Ext ((range (j + 11)).map φ)) :
    (cpmap (f7Prog j)).map.RingTrace (cpmap (f7Prog j)).cpring (trace ((range (j + 11)).map φ)) := by
  have hcfg : ConfigProg (f7Prog j) := f7Prog_isConfig j
  obtain ⟨F, hc, gc, v1, s, v4, E⟩ := f7Ext_of_ext j hw hp he
  have hP := f7E_proper E
  have hN : cprsize (f7Prog j) + cpksize (f7Prog j) = 2 * j + 19 := by
    rw [cprsize_f7M, cpksize_f7M]; omega
  obtain ⟨k, hk, hkL⟩ := coloring_of_names hcfg (f7G j φ F hc gc v1 s v4) (by
    intro a b ha hb hab
    obtain ⟨e, he, h⟩ := f7_rowbit (by omega) hab
    have := hP e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at this; exact Ne.symm this
    · rw [h1, h2] at this; exact this)
  refine ⟨k, hk, ?_⟩
  have hR : (cpmap (f7Prog j)).cpring.length = j + 11 := by
    rw [size_ring_cpmap, cprsize_f7M]
  have hLl := length_L hcfg
  have hmap : (cpmap (f7Prog j)).cpring.map k = (range (j + 11)).map φ := by
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    simp only [length_map, length_range] at h2
    have hi : i < ((cpmap (f7Prog j)).cpring ++ cpker (f7Prog j)).length := by
      rw [hLl, hN]; omega
    have e := hkL i hi
    rw [List.getElem_append_left (by rw [hR]; omega)] at e
    rw [e]
    exact f7G_r _ _ _ _ _ _ _ _ h2
  rw [hmap]

end FourColor

